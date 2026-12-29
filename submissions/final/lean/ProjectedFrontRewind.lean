import ProjectedFrontSeek
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedLedger
attribute [local irreducible] Lvm.X.rd copyOut
section
attribute [local irreducible] semXIR
def save:=copyOut [254,240,241,242,243]
def back (off:ℕ):=XIR.seq (seek matchesReply) (.seq save (takeWindow off 240))
structure Cursor (π:Proof) (L:Log) (s:St) (a:ℕ) (d:Digest):Prop extends Ready π L s where
  hot:Hot s.M d
  address:rd s.M 253=toWord (addr a)
def Outside (m n:Mem) (a b:ℕ) :=
  ∀ k,regs≤k→(k < addr a∨addr b≤k)→ rd n k=rd m k
variable {a b c:ℕ} {u t:St} {f:Digest}
theorem Outside.join (hu:Outside s.M u.M a b) (ht:Outside u.M t.M b c)
    (hl:a≤b) (hr:b≤c):Outside s.M t.M a c:=by
  intro k hk h
  unfold addr at h
  exact (ht k hk (by unfold addr;omega)).trans (hu k hk (by unfold addr;omega))
theorem Outside.earlier {m n:Mem} {e:ByteArray × Digest}
    (h:Outside m n a b) (he:Record π L m c e) (hc:c < a):Record π L n c e :=
  he.frame (fun k hk hj => h k (by unfold regs addr at *;omega)
    (.inl (by unfold addr at *;omega)))
theorem Cursor.change (hs:Cursor π L s a d) (hv:Inv u.M) (hz:u.M.size=s.M.size)
    (hf : ∀ k,240≤k→ rd u.M k=rd s.M k):Cursor π L u a d :=
  ⟨hs.toReady.move hv hz (fun k hk => hf k (by omega)),fun j hj => (hf _ (by omega)).trans
    (hs.hot j hj),(hf _ (by decide)).trans hs.address⟩
theorem Cursor.dec (hs:Cursor π L s a d):Cursor π L (decS 239 s) a d :=
  hs.change (Lvm.X.inv_decS hs.inv (by decide)) (size_decS ..) fun _ hk => rd_decS (by omega) _
theorem Record.dec {e:ByteArray × Digest} (h:Record π L s.M a e) :
    Record π L (decS 239 s).M a e :=
  h.frame (fun k hk _ => rd_decS (by unfold addr at hk;omega) _)
theorem Outside.dec {m:Mem} (h:Outside m s.M a b):Outside m (decS 239 s).M a b :=
  fun k hk hk' => (rd_decS (by unfold regs at hk;omega:239≠k) _).trans (h _ hk hk')
theorem back_spec (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    (hs:Cursor π L s a f) (ha:a < 400) {q:ByteArray} (hm:(q,f)∈L)
    {off:ℕ} (hl:8*off+32≤q.size) (hd:win q (8*off)=d) :
    let t:=semXIR (crTape x π L) (back off) s
    Cursor π L t (a+1) d∧Outside s.M t.M a (a+1)∧Record π L t.M a (q,f):=by
  obtain ⟨j,hj,he⟩:=List.getElem_of_mem hm
  obtain ⟨hu,hk,hu'⟩:=seek_reply h hs.toReady hb hj (by rw [he];exact hs.hot)
  have ha':=(hk 253 (by decide) (by decide)).trans hs.address
  obtain ⟨hv,hv',hw,hg⟩:=copy_spec (I:=crTape x π L) [254,240,241,242,243] hu ha'
    (by simp +decide) (by unfold addr regs;omega) (by simp only [List.length_cons,List.length_nil,addr];omega)
  simp only [List.length_cons,List.length_nil] at hv' hw hg
  have haddr:=(hg 254 (by decide) (by decide) (.inl (by unfold addr;omega))).trans hu'
  obtain ⟨hz,hf,hd'⟩:=window_spec (d:=d) (toDomain h) hv hj haddr (r:=240) (off:=off) (.inl rfl)
    (by rw [he];exact hl) (by rw [he] <;> exact hd)
  simp only [back,save,semXIR_seq]
  refine ⟨⟨hz,hot_of_list hd',?_⟩,?_,j,hj,he,?_,?_⟩
  · rw [hf 253 (by decide) (by decide),hv']
    congr 1
  · intro k hk' hbound
    unfold regs at hk'
    unfold addr at hbound
    rw [hf k (by omega) (by omega),hg k (by omega) (by omega) (by unfold addr;omega)]
    exact hk k (by omega) (by omega)
  · rw [hf (addr a) (by unfold addr;omega) (by unfold addr;omega)]
    exact (hw 0 (by decide)).trans hu'
  intro l hl'
  rw [hf (addr a+1+l) (by unfold addr;omega) (by unfold addr;omega),Nat.add_assoc,hw (1+l) (by omega)]
  have e:[254,240,241,242,243][1+l]'(by simp;omega)=240+l:=by
    rcases (by omega:l=0∨l=1∨l=2∨l=3) with rfl|rfl|rfl|rfl <;> rfl
  rw [e,hk (240+l) (by omega) (by omega),hs.hot l hl']
end
variable {a b c:ℕ} {u t:St} {f:Digest}
def countLoop (n:ℕ) (p:XIR):XIR :=
  .seq (.blk [.const 238 (toWord n)]) (.loopK 239 238 (toWord n) p)
def enterLoop (n:ℕ) (s:St):St :=
  ⟨entryK 239 238 (toWord n) (s.M.setIfInBounds 238 (toWord n)),s.o⟩
theorem loop_spec (hs:Ready π L s) {n:ℕ} (hn:n < 2^64) :
    semXIR I (countLoop n p) s=iterL (semXIR I p) 239 n (enterLoop n s) ∧
    Inv (enterLoop n s).M∧(enterLoop n s).M.size=s.M.size ∧
    ∀ k,240≤k→ rd (enterLoop n s).M k=rd s.M k:=by
  have hi:Inv (s.M.setIfInBounds 238 (toWord n)) :=
    inv_sem I (P:=.blk [.const 238 (toWord n)]) (by simp [WF,Prim.dst]) hs.inv
  have hu:238 < s.M.size:=(by decide:238 < regs).trans_le hs.inv.1
  have hv:Inv (semXIR I (.blk [.const 238 (toWord n)]) s).M:=hi
  refine ⟨?_,inv_entryK hi (by decide),?_,?_⟩
  · rw [countLoop,semXIR_seq,loopK_eq I p _ hv (by decide) (by decide) (by decide)
      (show rd (semXIR I (.blk [.const 238 (toWord n)]) s).M 238=toWord n from rd_set_self hu),
      toNat_toWord hn]
    rfl
  · simp only [enterLoop,size_entryK,size_set]
  intro k hk
  simp only [enterLoop,entryK_frame _ (by omega:239≠k) (by unfold cTmp;omega:cTmp≠k),
    rd_set_ne (by omega:238≠k)]
attribute [local irreducible] semXIR
def runR (n:ℕ):=countLoop n (back 0)
theorem rust_iter (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    {ps:List Bytes} {is:List (Fin L.length)} (he:rustTrace L d ps is f)
    (hs:Cursor π L s a f) (ha:a+ps.length≤400) :
    let t:=iterL (semXIR (crTape x π L) (back 0)) 239 ps.length s
    Cursor π L t (a+ps.length) d∧Outside s.M t.M a (a+ps.length) ∧
      Stored π L t.M ps.length (a+ps.length-1) ps (answers L is):=by
  induction ps generalizing s d is with
  | nil =>
    cases is with
    | nil =>
      change d=f at he
      subst d
      exact ⟨hs,fun _ _ _ => rfl,rfl,rfl,by simp⟩
    | cons => exact False.elim he
  | cons p ps ih =>
    cases is with
    | nil => exact False.elim he
    | cons j js =>
      rw [List.length_cons] at ha ⊢
      obtain ⟨hu,hgu,hh⟩:=ih he.2 hs (by omega)
      have hm:(rustKey d p,L[j.val].2)∈L:=by
        rw [←he.1];exact List.getElem_mem j.isLt
      have hw:win (rustKey d p) (8*0)=d:=win_at d [] p rfl
      obtain ⟨hv,hgv,hr⟩:=back_spec h hb hu (by omega) hm (by rw [rust_size];omega) hw
      rw [iterL_succ',←Nat.add_assoc,Nat.add_sub_cancel]
      refine ⟨hv.dec,(hgu.join hgv (by omega) (by omega)).dec,rfl,?_,?_⟩
      · rw [answers,List.map_cons,List.length_cons]
        exact congrArg Nat.succ hh.2.1
      intro l hl
      cases l with
      | zero => exact ⟨d,hr.dec⟩
      | succ l =>
        obtain ⟨y,hy⟩:=hh.2.2 l (by omega)
        rw [show a+ps.length-(l+1)=a+ps.length-1-l by omega]
        exact ⟨y,(hgv.earlier hy (by omega)).dec⟩
theorem runR_spec (h:ProjectedRow.Compiled.Admissible x π L) (hb : ¬ProjectedTranscript.Bad L)
    {ps:List Bytes} {is:List (Fin L.length)} (he:rustTrace L d ps is f)
    (hs:Cursor π L s a f) {n:ℕ} (hn:ps.length=n) (ha:a+n≤400) :
    let t:=semXIR (crTape x π L) (runR n) s
    Cursor π L t (a+n) d∧Outside s.M t.M a (a+n) ∧
      Stored π L t.M n (a+n-1) ps (answers L is):=by
  subst n
  obtain ⟨heq,hi,hz,hf⟩:=loop_spec (I:=crTape x π L) (p:=back 0) hs.toReady
    (by omega:ps.length < 2^64)
  obtain ⟨ht,hg,hh⟩:=rust_iter h hb he (hs.change hi hz hf) ha
  rw [runR,heq]
  exact ⟨ht,fun k hk h' => (hg _ hk h').trans (hf _ (by unfold regs at hk;omega)),hh⟩
end Lvm6.ProjectedFront.Tape
