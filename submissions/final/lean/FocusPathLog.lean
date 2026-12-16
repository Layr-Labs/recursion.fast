import FocusInteractive
namespace Lvm6.FocusWire.Frozen
open RecursionFast Weighted.Tree HashBits Lvm Lvm.FS Lvm6.CompactB Lvm.Bip.FocusTail
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem sampled_frozen {C B D : Log} {t : ℕ} (ht : t < 3)
    {roots pin : Pins} (hl : (C ++ B ++ D).length ≤ logCap)
    (safe : ¬failed (pathLabel roots) pin (C ++ B ++ D))
    {a : Prefix} (hp : a.position < 2^(26-t))
    (s : Sample (C ++ B) D t a.position)
    (clean : a.position ∉ snapshot (C ++ B) t)
    (commit : ∀ e ∈ C ++ B ++ D, e.2 = a.current → e ∈ C) (ann : a.current = roots (C ++ B ++ D.take 1) t)
    (ha : PrefixOk (C ++ B ++ D) t (26-t) 256 (26-t) a) :
    tapeRow C t (26-t) a.position a.current = some (leafInputMchg t a.position a.row).data.toList := by
  have lt : charge (C ++ B ++ D) < 1 :=
    lt_of_not_ge (fun h => safe (.inr (.inr (.inr (.inr h)))))
  have ok := (sound_parts (ws:=widths) ((history_len _).trans hl) lt).2
  simp only [snapshot,ite_eq_left ht] at clean
  obtain ⟨la,ls,e,he,ea⟩ := ha
  obtain ⟨f,hf,addr,ans⟩ := root_seen ht hp (Nat.add_zero _) (by omega) ea
  have old : f ∈ history C := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    have m := List.mem_filter.mp hz
    exact List.mem_reverse.mpr (List.mem_map.mpr ⟨z,List.mem_filter.mpr
      ⟨commit z m.1 (asWord_inj ans),m.2⟩,rfl⟩)
  have known : ∃ g ∈ history (C ++ B), g.address = ⟨t,0,0⟩ ∧ g.answer = asWord a.current :=
    ⟨f,by rw [history_append];exact List.mem_append_right _ old,addr,ans⟩
  have chain := climb_at_draw ht hp hl safe s ok clean (Nat.add_zero _) ann known ea
  have cp : ClimbLog ((C ++ B) ++ []) t (26-t) (26-t) 0 a.position e.2
      a.siblingsRev.reverse a.current := by simpa using chain
  obtain ⟨key,vis⟩ := frozen_key ht hp
    (by simpa using prefix_strong ok : strong widths (history ((C ++ B) ++ [])))
    (by simpa using clean) (Nat.add_zero _) known cp
  rw [ann] at key
  have leaf : (project (leafInputMchg t a.position a.row,e.2)).address = ⟨t,26-t,a.position⟩ := by
    simp only [project,leafInputMchg,ByteArray.data_append,Array.toList_append]
    exact parse_header a.row.data.toList ht (by omega) hp true
  have re : relevant (leafInputMchg t a.position a.row) := by
    simp [relevant,leafInputMchg,la,show ∀ i j, (header i (26-i) j true).size = 5 from fun _ _ => rfl]
  have mem := sampled_entry ht s hl safe ok (Nat.add_zero _) hp (found_mem he) re
    (by simpa using leaf) key vis
  have found := find_old (fun h => safe (.inr (.inl h))) he mem
  exact frozen_tape ht (prefix_strong ok) hp clean ⟨f,old,addr,ans⟩ ⟨la,ls,e,found,chain⟩
#print axioms sampled_frozen
end Lvm6.FocusWire.Frozen
namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open Lvm6.Params17BS
open Lvm6.Whir (Snap SnapOK AnsOK AReach ASpec drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

open Lvm6.FocusWire Lvm6.FocusWire.Frozen
open Lvm6 (powOKT powOK6T powOK6T_iff)

open FocusTail
open scoped Classical
noncomputable def rootsAt (S : Scheme) (modeX : S.Stmt → BipMode) : Pins :=
  fun P i => if h : ∃ I, IsNodeMchg S modeX P (P.length-1) I then
    ((h.choose.caps[i]?).bind (·.cap[0]?)).getD default else default

theorem rootsAt_eq {S : Scheme} {modeX : S.Stmt → BipMode} {L : Log}
    {gj i : ℕ} {Ik : MchgNI S} {ci : CapI} {top : Digest}
    (fb : ¬FullBad L) (node : IsNodeMchg S modeX L gj Ik)
    (hc : Ik.caps[i]? = some ci) (cap : ci.cap[0]? = some top) :
    rootsAt S modeX (L.take (gj+1)) i = top := by
  obtain ⟨e,he,_⟩ := isNodeMchg_size node
  have lt := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨suf,hs⟩ := List.take_prefix (gj+1) L
  have len : (L.take (gj+1)).length = gj+1 := by rw [List.length_take]; omega
  have n := (isNodeMchg_append S modeX (show gj < (L.take (gj+1)).length by omega) Ik
    (L₂ := suf)).mp (by rw [hs]; exact node)
  have hfb : ¬ FullBad (L.take (gj+1)) := not_fullBad_of_append (hs ▸ fb)
  have hex : ∃ I, IsNodeMchg S modeX (L.take (gj+1)) gj I := ⟨Ik,n⟩
  unfold rootsAt
  simp only [len,Nat.add_sub_cancel]
  rw [dite_eq_left hex,isNodeMchg_unique hfb hex.choose_spec n,hc]
  simp [cap]

theorem climb_log {L : Log} {t ht pos n level : ℕ} {cur top : Digest} {body rest : Bytes}
    (h : (climbMchg t ht level n cur (pos / 2^level) body).runLog L = some (some (top,rest))) :
    ∃ xs, xs.length = n ∧ ClimbLog L t ht n level pos cur xs top := by
  induction n generalizing level cur body with
  | zero =>
    simp [climbMchg,OProg.runLog] at h
    exact ⟨[],rfl,h.1⟩
  | succ n ih =>
    rw [climbMchg] at h
    split at h
    · simp [OProg.runLog] at h
    simp only [OProg.runLog] at h
    cases he : L.find? _ with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he,Option.bind_some] at h
      have hdiv : (pos / 2 ^ level) / 2 = pos / 2 ^ (level + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hshr : pos >>> (level + 1) = (pos / 2 ^ level) / 2 := by
        rw [Nat.shiftRight_eq_div_pow, hdiv]
      have hbit : (if pos.testBit level then 1 else 0) = (pos / 2 ^ level) % 2 := by
        cases hb : pos.testBit level
        · exact ((testBit_eq_div_mod pos level).mp hb).symm
        · have hne : (pos / 2 ^ level) % 2 ≠ 0 := fun h0 => by
            have := (testBit_eq_div_mod pos level).mpr h0; rw [hb] at this; cases this
          have hlt2 : (pos / 2 ^ level) % 2 < 2 := Nat.mod_lt _ (by decide)
          simp only [↓reduceIte]
          omega
      rw [hdiv] at h
      obtain ⟨xs,hx,cl⟩ := ih h
      refine ⟨dg body :: xs,by simp [hx],e,?_,cl⟩
      rw [branchInputMchg_eq,hshr,hbit]
      exact he

theorem opening_log {S : Scheme} {L : Log} {i p : ℕ} {ci : CapI} {body rest : Bytes} {row : List K}
    (hi : i < 3) (ht : ci.ht = mchgTreeHt i) (lv : ci.lv = 0) (lb : S.lb ci = mchgLeafBytes i)
    (h : (openOneBip S .mchg i ci p body).runLog L = some (some (row,rest))) :
    ∃ a : Lvm6.CompactB.Prefix, PrefixOk L i (26-i) 256 (26-i) a ∧
      a.position = p % 2^ci.ht ∧ ci.cap[0]? = some a.current ∧ row = S.padRow ci a.row.data.toList := by
  have ht' : ci.ht = 26-i := by rw [ht]; interval_cases i <;> rfl
  have lb' : S.lb ci = 256 := by rw [lb]; interval_cases i <;> rfl
  simp only [openOneBip,lv,Nat.sub_zero,lb',Nat.div_eq_of_lt (Nat.mod_lt p (by positivity : 0 < 2^ci.ht))] at h
  split at h
  · simp [OProg.runLog] at h
  rename_i len
  simp only [OProg.runLog] at h
  cases he : L.find? _ with
  | none => rw [he] at h;cases h
  | some e =>
    rw [he,Option.bind_some,OProgFacts.runLog_bind] at h
    cases hc : (climbMchg _ _ _ _ _ _ _).runLog L with
    | none => rw [hc] at h;cases h
    | some out =>
      rw [hc,Option.bind_some] at h
      rcases out with _|⟨top,b⟩
      · simp [OProg.runLog] at h
      simp only [OProg.runLog,Option.some.injEq] at h
      split at h
      · rename_i cap
        obtain ⟨xs,hx,cl⟩ := climb_log (level:=0) (pos:=p%2^ci.ht) (by simpa using hc :
          (climbMchg i ci.ht 0 ci.ht e.2 ((p%2^ci.ht)/2^0) (body.drop 256)).runLog L = some (some (top,b)))
        refine ⟨⟨p%2^ci.ht,⟨(body.take 256).toArray⟩,top,xs.reverse⟩,⟨?_,?_,e,he,?_⟩,rfl,cap,?_⟩
        · change (body.take 256).toArray.size = 256
          simp [Nat.min_eq_left (Nat.le_of_not_lt len)]
        · simpa using hx.trans ht'
        · simp only [List.reverse_reverse]
          rw [← ht']
          exact cl
        · simp only [Option.some.injEq,Prod.mk.injEq] at h
          simpa using h.1.symm
      · cases h
#print axioms opening_log
end Lvm.Bip
