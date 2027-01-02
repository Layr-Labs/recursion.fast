import ExtractOpening76Seed
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
theorem appended (a b : Proof) (k : Nat) (size : a.size = 8*k) (j : Nat) :
    (packBytes (a ++ b).data.toList).getD j 0 =
      if j < k then (packBytes a.data.toList).getD j 0
      else (packBytes b.data.toList).getD (j-k) 0 := by
  rw [ByteArray.data_append,Array.toList_append,packBytes_appendK _ _ (k := k)
    (by rw [Array.length_toList,ByteArray.size_data,size])]
theorem safe_simple {v : XIR} (wf : WF v) (loop : NoLoopT v) : SafeStage v :=
  ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' loop s⟩
def suffix : XIR := .seq (fill 16) (.seq PublicSeedWords.code PublicTips.code)
theorem suffix_static : SafeStage suffix ∧ hasOut suffix = false ∧ sizeIR suffix ≤ 6200 ∧
    ∀ t, cost suffix t ≤ 5500+164*t := by
  obtain ⟨a,b,c,x,y⟩ := fill_static 16
  obtain ⟨d,e,f,u,v⟩ := PublicSeedWords.words_static 9
  obtain ⟨w,o,z,h⟩ := PublicTips.tight
  refine ⟨(safe_simple a b).seq ((safe_simple d e).seq w),?_,?_,?_⟩
  · simp only [suffix,PublicSeedWords.code,hasOut,c,f,o,Bool.or_self]
  · simp only [suffix,PublicSeedWords.code,sizeIR]; omega
  · intro j
    specialize y j
    specialize v j
    simp only [suffix,PublicSeedWords.code,cost,h]
    omega
attribute [local irreducible] fill PublicTips.code PublicSeedWords.code
theorem suffix_read (c : Digest) (p : Proof) (L : Log) (s : St)
    (len : 19638 ≤ p.size) (hp : p.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c p L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (pl : rd s.M pLSlot = toWord (posL p.size)) (clean : ¬ FullBad L) {r : PrefixData}
    (prior : recoverPrefix true c p L = some r) :
    let t := semXIR (crTape c p L) suffix s
    (∀ i < 24, rd t.M (denseBase+2024+i) =
      (packBytes (PublicChain.header c p r).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase+2024 ∨ denseBase + 2236 ≤ z) → rd t.M z = rd s.M z := by
  let I := crTape c p L
  let u := semXIR I (fill 16) s
  let v := semXIR I PublicSeedWords.code u
  have a : regs ≤ denseBase := by decide
  have hu : X.Inv u.M := inv_sem I (fill_static _).1 hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have hv : X.Inv v.M := inv_sem I PublicSeedWords.static.1 hu
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨raw,fr⟩ := fill_read c p L s len hp hs hz 16 le_rfl
  have given : Filled p u := raw
  have low : rd u.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32) :=
    by simpa only [slot,bit,width,show 0 < 8 by decide,↓reduceIte,Nat.mul_zero,Nat.zero_sub,pow_zero,Nat.div_one,Nat.add_zero] using given 0 (by decide)
  obtain ⟨first,f⟩ := PublicSeedWords.run c p L u hu zu len low
  obtain ⟨xs,ys,left,right,lx,ry⟩ := recovered_chains prior
  have ptr : rd v.M pLSlot = toWord (posL p.size) :=
    (f pLSlot (by decide) (by decide)).trans ((fr _ (by decide) (by decide)).trans pl)
  obtain ⟨tipL,tipR,g⟩ := PublicTips.run c p L v hp hq ht hv zv ptr clean left right
    (fun i hi => (f _ (by omega) (by omega)).trans (given.start false i hi))
    (fun i hi => (f _ (by omega) (by omega)).trans (given.start true i hi))
  dsimp only [suffix,semXIR_seq]
  refine ⟨?_,fun z hz' h => (g _ hz' (by omega)).trans
    ((f _ hz' (by omega)).trans (fr _ hz' (by omega)))⟩
  intro i hi
  have eq : PublicChain.header c p r = seedWords c p ++ _root_.Trial.bytes 32 r.left[6]! ++
      _root_.Trial.bytes 32 r.right[3]! := rfl
  rw [eq,lx,ry,appended _ _ 20 (by rw [ByteArray.size_append,seedWords_size c p len,bytes_size])]
  split
  · rw [appended _ _ 16 (seedWords_size c p len)]
    split
    · refine (g _ (by omega) (.inl (by omega))).trans ?_
      by_cases small : i < 9
      · exact first i small
      · let j := i-8
        have j0 : 0 < j := by omega
        have j8 : j < 8 := by omega
        have slotEq : denseBase+2024+i = slot j := by unfold slot; split <;> omega
        have ix : i = 8+j := by omega
        rw [f _ (by omega) (by omega),slotEq,raw _ (by omega),ix,wire_limb c p len j j0 j8]
    · rw [show denseBase+2024+i = denseBase+2040+(i-16) by omega]
      exact tipL _ (by omega)
  · rw [show denseBase+2024+i = denseBase+2044+(i-20) by omega]
    exact tipR _ (by omega)
end Packed674.Columns14.PublicPrefix
