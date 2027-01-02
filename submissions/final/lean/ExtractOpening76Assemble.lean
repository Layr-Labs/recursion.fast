import ExtractOpening76Segment
namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
open _root_.Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
def padBytes := Transport.zeros 2136
theorem assembly_pad_size : padBytes.size = 2136 := by simp [padBytes,Transport.zeros,ByteArray.size]
theorem pad_word (j : Nat) (hj : j < 267) :
    (packBytes padBytes.data.toList).getD j 0 = 0 := by
  have zero (n : Nat) : ofLE (List.replicate n (0 : UInt8)) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ofLE_cons,ih]
  apply BitVec.eq_of_toNat_eq
  rw [pack_at _ _ (by rw [assembly_pad_size]; omega)]
  rw [show padBytes.data.toList = List.replicate 2136 (0 : UInt8) by simp [padBytes,Transport.zeros],zero];simp
def assembled (c : Digest) (p : Proof) (r : PrefixData) :=
  tape (bare p) ++ padBytes ++ PublicChain.header c p r
theorem assembled_size (c : Digest) (p : Proof) (len : 19638 ≤ p.size) (r : PrefixData) :
    (assembled c p r).size = 16384 := by
  rw [assembled,ByteArray.size_append,ByteArray.size_append,tape_size,assembly_pad_size,suffix_size c p len]
def replayPrefix (c : Digest) (p : Proof) (L : Log) : Proof :=
  if 19638 ≤ p.size then
    match recoverPrefix true c p L with
    | some r => assembled c p r
    | none => Transport.zeros 16384
  else Transport.zeros 16384
theorem replay_size (c : Digest) (p : Proof) (L : Log) :
    (replayPrefix c p L).size = 16384 := by
  unfold replayPrefix
  split
  next h =>
    split
    · exact assembled_size c p h _
    · simp [Transport.zeros,ByteArray.size]
  · simp [Transport.zeros,ByteArray.size]
def clearPad : XIR := zeroIR 267 (denseBase+1757)
def code : XIR := .seq body (.seq clearPad suffix)
private theorem static_aux (first last : XIR)
    (main : WF first ∧ NoLoopT first ∧ hasOut first = false ∧ sizeIR first ≤ 49300 ∧
        ∀ t, cost first t ≤ 72200)
    (rest : SafeStage last ∧ hasOut last = false ∧ sizeIR last ≤ 6200 ∧
        ∀ t, cost last t ≤ 5500+164*t) :
    let program := XIR.seq first (.seq clearPad last)
    SafeStage program ∧ hasOut program = false ∧ sizeIR program ≤ 85500 ∧
    ∀ t, cost program t ≤ 128000+1500*t := by
  dsimp only
  obtain ⟨a,b,c,x,y⟩ := main
  obtain ⟨w,o,z,h⟩ := rest
  have pad : SafeStage clearPad := safe_simple (wf_zeroIR ..) (noLoopT_zeroIR ..)
  have so : hasOut clearPad = false := rfl
  have sz : sizeIR clearPad ≤ 50 := by decide
  refine ⟨(safe_simple a b).seq (pad.seq w),?_,?_,?_⟩
  · simp [hasOut,c,o,so]
  · simp only [sizeIR]; omega
  · intro j
    have cp : cost clearPad j = 2417 := cost_zeroIR 267 _ j (by decide)
    specialize h j
    specialize y j
    simp only [cost,cp]
    omega
theorem code_static : SafeStage code ∧ hasOut code = false ∧ sizeIR code ≤ 85500 ∧
    ∀ t, cost code t ≤ 128000+1500*t := by
  exact static_aux body suffix body_static suffix_static
attribute [local irreducible] body suffix
private theorem read_aux (c : Digest) (p : Proof) (L : Log) (s : St)
    (len : 19638 ≤ p.size) (hp : p.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c p L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (pl : rd s.M pLSlot = toWord (posL p.size)) (clean : ¬ FullBad L)
    (prior : ∃ r, recoverPrefix true c p L = some r)
    (main : XIR) (wf : WF main)
    (read : let u := semXIR (crTape c p L) main s
            (∀ i < 1757, rd u.M (denseBase+i) = (packBytes (tape (bare p)).data.toList).getD i 0) ∧
            ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 1757 ≤ z) → rd u.M z = rd s.M z) :
    let t := semXIR (crTape c p L) (.seq main (.seq clearPad suffix)) s
    (∀ i < 2048, rd t.M (denseBase+i) =
      (packBytes (replayPrefix c p L).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 2236 ≤ z) → rd t.M z = rd s.M z := by
  let I := crTape c p L
  let u := semXIR I main s
  let v := semXIR I clearPad u
  have a : regs ≤ denseBase := by decide
  have hu : X.Inv u.M := inv_sem I wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨first,f⟩ := read
  obtain ⟨pad,g,hv⟩ := zeroIR_sem I u hu (n := 267) (dst := denseBase+1757)
    (by decide) (by decide) (by decide) (le_trans (by decide) zu)
  have ptr : rd v.M pLSlot = toWord (posL p.size) :=
    (g pLSlot (by decide) (by decide)).trans ((f _ (by decide) (by decide)).trans pl)
  obtain ⟨r,hr⟩ := prior
  obtain ⟨last,k⟩ := suffix_read c p L v len hp hq ht hv zv ptr clean hr
  dsimp only [semXIR_seq]
  refine ⟨?_,fun z hz' h => (k _ hz' (by omega)).trans
    ((g _ hz' (by omega)).trans (f _ hz' (by omega)))⟩
  intro i hi
  simp only [replayPrefix,ite_eq_left len,hr,assembled]
  rw [appended _ _ 2024 (by rw [ByteArray.size_append,tape_size,assembly_pad_size])]
  split
  · rw [k _ (by omega) (by omega),appended _ _ 1757 (tape_size _)]
    split
    · exact (g _ (by omega) (.inl (by omega))).trans (first i (by omega))
    · rw [pad_word _ (by omega),show denseBase+i=denseBase+1757+(i-1757) by omega]
      exact pad _ (by omega)
  · rw [show denseBase+i=denseBase+2024+(i-2024) by omega]
    exact last _ (by omega)
theorem code_read (c : Digest) (p : Proof) (L : Log) (s : St)
    (len : 19638 ≤ p.size) (hp : p.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c p L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (pl : rd s.M pLSlot = toWord (posL p.size)) (clean : ¬ FullBad L)
    (prior : ∃ r, recoverPrefix true c p L = some r) :
    let t := semXIR (crTape c p L) code s
    (∀ i < 2048, rd t.M (denseBase+i) =
      (packBytes (replayPrefix c p L).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 2236 ≤ z) → rd t.M z = rd s.M z := by
  exact read_aux c p L s len hp hq ht hs hz pl clean prior body body_static.1
    (body_read c p L s len hs (le_trans (by decide) hz))
end Packed674.Columns14.PublicPrefix
