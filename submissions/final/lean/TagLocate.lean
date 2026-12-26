import TagScan

namespace Packed674.Machine.PolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def occurs (c : Digest) (π : Proof) (L : Log) (j : Fin L.length) : Prop :=
  ∀ (k : Nat), k < L.length → (pass (crTape c π L) (pos π L k) 4 ↔ k = j.val)

theorem occurs_of_unique (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (len : L[j.val].1.size = 2144) (tag : carries (crTape c π L) L[j.val].2)
    (nd : (L.map Prod.snd).Nodup) : occurs c π L j := by
  intro k hk
  rw [check_log c π L hk (hq _ (List.getElem_mem hk)) ht]
  constructor
  · rintro ⟨_,hit⟩
    have eq := carries_unique _ hit tag
    have h := List.nodup_iff_injective_get.mp nd
    let i : Fin (L.map Prod.snd).length := ⟨k,by simpa using hk⟩
    let a : Fin (L.map Prod.snd).length := ⟨j.val,by simp⟩
    exact congrArg Fin.val (h (a₁ := i) (a₂ := a) (by simpa [i,a] using eq))
  · rintro rfl
    exact ⟨len,tag⟩

theorem prefix_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size + 1))
    (j : Fin L.length) (ho : occurs c π L j) (k : Nat) (hk : k ≤ L.length) :
    let t := iterL (semXIR (crTape c π L) step) 207 k s
    rd t.M 209 = toWord (pos π L k) ∧
    (j.val < k → rd t.M 221 = toWord (pos π L j.val + 5)) := by
  let I := crTape c π L
  induction k with
  | zero => simpa [iterL,pos,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I step) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I step_static.1 h) k s hs
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < L.length := hk
    obtain ⟨hc',yes,no⟩ := step_sem c π L hlt (hq _ (List.getElem_mem hlt)) ht t hi hc
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by decide)]
    refine ⟨hc',fun hj => ?_⟩
    by_cases eq : k = j.val
    · exact (yes ((ho k hlt).mpr eq)).trans (by rw [eq])
    · exact (no (mt (ho k hlt).mp eq)).trans (hr (by omega))

def enter (u : St) : St := ⟨entryT 207 206 u.M,u.o⟩

private theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl

attribute [local irreducible] step DomainLog.start
set_option maxHeartbeats 400000 in
theorem scan_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hp : π.size < 2^64) (s : St) (hs : Inv s.M) (j : Fin L.length) (ho : occurs c π L j) :
    let t := semXIR (crTape c π L) scan s
    Inv t.M ∧ rd t.M 221 = toWord (pos π L j.val + 5) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let v := semXIR I DomainLog.start s
  let w := enter v
  have hv : Inv v.M := inv_sem I DomainLog.start_static.1 hs
  have hw : Inv w.M := inv_of_frame hv (size_entryT 207 206 v.M) (fun i hi => entryT_frame (c := 207) (n := 206) v.M (by omega))
  have hc : rd w.M 209 = toWord (posL π.size + 1) :=
    (entryT_frame (n := 206) v.M (by decide : 207 ≠ 209)).trans (DomainLog.start_sem c π L s hs hp ht).1
  have n := (DomainLog.count_sem c π L s hs hp ht).1
  dsimp only
  refine ⟨inv_sem I scan_static.1 hs,?_⟩
  rw [scan,run_loop I s DomainLog.start step L.length n]
  refine ⟨(prefix_sem c π L hq ht w hw hc j ho L.length le_rfl).2 j.isLt,?_⟩
  intro z hz
  have low : z ≠ 207 := by unfold regs at hz; omega
  have e := iterL_frame (f := semXIR I step) (by decide : 4 ≤ 207) low (fun _ h => inv_sem I step_static.1 h)
    (fun x _ => hframe I step x step_static.2.1 z hz) L.length w hw
  exact e.trans ((entryT_frame (n := 206) v.M low.symm).trans
    (hframe I DomainLog.start s DomainLog.start_static.2.1 z hz))

end Packed674.Machine.PolyLog
