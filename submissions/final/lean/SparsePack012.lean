import UnifiedSelect
import SparsePack011

section ScopeUnifiedSelectFrame
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem select_preserves (I : Array Word) (s : St) (q : Stack) (hs : Inv s.M)
    (stored : Stores s q) :
    let t := semXIR I selectA s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧ Stores t q := by
  refine ⟨inv_sem I (by simp +decide [selectA,readAt,WF,rA] : WF selectA) hs,sem_o _ _ _ (by decide),size_sem ..,?_⟩
  intro m hm r hr
  have high : regs ≤ source m + r := by simp only [source,columns,regs]; omega
  rw [← stored m hm r hr]
  generalize source m + r = a at high ⊢
  simp only [regs] at high
  simp (disch := omega) only [selectA,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_ne]

theorem tape_header (c : Digest) (π : Proof) (L : Log) (o : ℕ)
    (align : o % 8 = 0) (size : o + 32 ≤ π.size) :
    (List.range 4).map (fun i => (extractorInput c π L).toArray.getD (5 + o / 8 + i) 0) =
      packBytes (readDigestAt π o).toList := by
  have digest : rdD (π.data.toList.take π.size) o = readDigestAt π o := by
    apply Vector.ext
    intro i hi
    simp only [rdD,FS.dg,readDigestAt,Vector.getElem_ofFn,getD_drop']
    rw [getD_take' _ (by omega)]
    simp [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
  refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
  intro i hi hj
  have d := tape_digest (c := c) (π := π) (L := L) align size le_rfl (i := i) (by simp at hi; exact hi)
  rw [digest,List.getD_eq_getElem _ _ hj] at d
  rw [List.getElem_map,List.getElem_range]
  exact d

end Packed674.Unified.Machine
end ScopeUnifiedSelectFrame

section ScopeUnifiedOutput
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

/-- Selection reads the requested digest and A directly from the input.
    If A and B coincide the comparison selects the node witness. -/
theorem output_sem (c : Digest) (π : Proof) (L : Log) (h : Header)
    (read : parse π = some h) (sz : π.size = proofSize) (member : c = h.A ∨ c = h.B)
    (s : St) (q : Stack) (hs : Inv s.M) (empty : s.o = #[]) (space : 2^36 ≤ s.M.size)
    (stored : Stores s q) :
    let w := witnessOf (nodeHeader h) q
    decodeWit (semXIR (extractorInput c π L).toArray output s).o.toList =
      Joint.project h.A h.B c w.toChildren.wit (.leaf w.xs) := by
  intro w
  set I := (extractorInput c π L).toArray
  have cmp := on_tape c π L s hs h read
  obtain ⟨inv,o,z,cols⟩ := select_preserves I s q hs stored
  have wire : h.wire = π := by
    unfold parse at read
    split_ifs at read
    cases Option.some.inj read
    rfl
  have lo : (nodeHeader h).c' = readDigestAt π 104 := by simp [nodeHeader,wire]
  have hi : (nodeHeader h).h = readDigestAt π 136 := by simp [nodeHeader,wire]
  have big : 2^36 ≤ (semXIR I selectA s).M.size := by rw [z]; exact space
  rw [output,semXIR_seq,semXIR_ite]
  by_cases left : c = h.A
  · rw [ite_eq_right (cmp.mpr left), Joint.project, ite_eq_left left]
    have t0 := tape_header c π L 104 (by decide) (by rw [sz]; decide)
    have t1 := tape_header c π L 136 (by decide) (by rw [sz]; decide)
    rw [← lo] at t0
    rw [← hi] at t1
    have n := node_sem I (nodeHeader h).c' (nodeHeader h).h t0 t1 q (semXIR I selectA s) inv (o.trans empty) big cols
    dsimp only [w,witnessOf,Children.wit,childrenOf,region,Bool.false_eq_true,↓reduceIte]
    rw [show region 21 false q = q from rfl]
    exact n
  · have right := member.resolve_left left
    have zero := not_ne_iff.mp (mt cmp.mp left)
    rw [ite_eq_left zero,Joint.project,ite_eq_right left,ite_eq_left right]
    dsimp only [w,witnessOf]
    exact leaf_sem I (semXIR I selectA s) q inv (o.trans empty) big cols

end Packed674.Unified.Machine
end ScopeUnifiedOutput
