import Init.Data.ByteArray.Lemmas
import Init.Data.UInt.Lemmas

namespace ShortFrontAligned

abbrev logicalFront : Nat := 81920
abbrev physicalFront : Nat := 75960
abbrev proofBytes : Nat := 190264

/-- A word bit is set for a position that omits the four upper zero bytes. -/
def wordMask : Array UInt64 := #[
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000040, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0020000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0900000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000090000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000800000000, 0x0000000000000000
]

def short (logicalWord : Nat) : Bool :=
  let group := wordMask[logicalWord / 64]?.getD 0
  let shift := UInt64.ofNat (logicalWord % 64)
  group >>> shift &&& 1 == 1

/-- Words carried as two little-endian bytes. -/
def narrowMask : Array UInt64 := #[
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000400000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000800, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000200, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000080, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000020, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000008, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000002, 0x0000000000000000, 0x0000000000000000, 0x8000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x2000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0800000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0200000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0080000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0020000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000001000, 0x0000000000000000, 0x0000000000000000, 0x0002000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000400000,
  0x0000000000000000, 0x0000000000000000, 0x0800000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000100000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000020, 0x0000000000000000,
  0x0000000000000000, 0x0000040000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000008000, 0x0000000000000000, 0x0000000000000000,
  0x0010000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000002000000, 0x0000000000000000, 0x0000000000000000, 0x4000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000800000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000020, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x4010000008040200,
  0x0000080402010080, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000080402010, 0x0000000000000000, 0x2010000000000000,
  0x0000000001008040, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000010000
]

def narrow (logicalWord : Nat) : Bool :=
  (narrowMask[logicalWord / 64]?.getD 0 >>> UInt64.ofNat (logicalWord % 64) &&& 1) == 1

def byteMask : Array UInt64 := #[
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x8000000000000000, 0x0000040000000000, 0x0000000000000000,
  0x2108421084210000, 0x0204081020421084, 0x0000040810204081, 0x0000000000000000,
  0x0842108421084000, 0x4081020408108421, 0x0000010204081020, 0x0000000000000000,
  0x4210842108421000, 0x1020408102042108, 0x0000004081020408, 0x0000000000000000,
  0x1084210842108400, 0x0408102040810842, 0x0000001020408102, 0x0000000000000000,
  0x8421084210842100, 0x8102040810204210, 0x0000000408102040, 0x0000000000000000,
  0x2108421084210840, 0x2040810204081084, 0x0000000102040810, 0x0000000000000000,
  0x0842108421084210, 0x0810204081020421, 0x0000000040810204, 0x0000000000000000,
  0x4210842108421084, 0x0204081020408108, 0x0000000010204081, 0x0000000000000000,
  0x1084210842108421, 0x4081020408102042, 0x0000000004081020, 0x4000000000000000,
  0x8421084210842108, 0x1020408102040810, 0x0000000001020408, 0x1000000000000000,
  0x2108421084210842, 0x0408102040810204, 0x0000000000408102, 0x8400000000000000,
  0x0842108421084210, 0x8102040810204081, 0x4204210842102040, 0x0000084210842108,
  0x0000000000000000, 0x01fff00000000000, 0x0000080000000000, 0x0000000000000000,
  0x4210842108420000, 0x2040810204081020, 0x0000000000040810, 0x0840000000000000,
  0x8102040842108421, 0x0081020408102040, 0x0000000000000000, 0x4210842108000000,
  0x0204081020408108, 0x0000000010204081, 0x0000000000000000, 0x0810210842108421,
  0x0408102040810204, 0x0000000000000002, 0x4210842000000000, 0x1020408102042108,
  0x0000004081020408, 0x0000000000000000, 0x4084210842108400, 0x2040810204081020,
  0x0000000000000810, 0x4210800000000000, 0x8102040810842108, 0x0001020408102040,
  0x0000000000000000, 0x1084210842100000, 0x0204081020408102, 0x0000000000204081,
  0x4200000000000000, 0x0810204210842108, 0x0408102040810204, 0x0000000000000000,
  0x1084210840000000, 0x1020408102040842, 0x0000000081020408, 0x0000000000000000,
  0x4081084210842108, 0x2040810204081020, 0x0000000000000010, 0x1084210000000000,
  0x8102040810210842, 0x2108420408102040, 0x0842108421084084, 0x0000000000000000,
  0xf000000000000000, 0x8421084210843fff, 0x421087ffff804210, 0x8421084210842108,
  0x2108421084204210, 0x4210842108421084, 0x0842108421080000, 0x0000190842108421,
  0x0000000000000000, 0x0080403fec0c0c00, 0x0020100804030000, 0x100804020100c000,
  0x04020100c0000020, 0x0000008040201008, 0x0080402010080403, 0x0000000000000001,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000,
  0x1084210000000000, 0x0000000000000842
]

def oneByte (logicalWord : Nat) : Bool :=
  (byteMask[logicalWord / 64]?.getD 0 >>> UInt64.ofNat (logicalWord % 64) &&& 1) == 1

def width (logicalWord : Nat) : Nat :=
  if oneByte logicalWord then 1 else if narrow logicalWord then 2 else if short logicalWord then 4 else 8

def plan (logicalWord physical : Nat) (left : Nat) : List (Nat × Nat) :=
  match left with
  | 0 => []
  | n + 1 =>
    let size := width logicalWord
    (physical, size) :: plan (logicalWord + 1) (physical + size) n

def layout : List (Nat × Nat) := plan 0 0 (logicalFront / 8)

def expandWord (p : ByteArray) (pos size : Nat) : ByteArray :=
  let stored := p.extract pos (pos + size)
  if size = 1 then stored ++ ⟨#[0, 0, 0, 0, 0, 0, 0]⟩
  else if size = 2 then stored ++ ⟨#[0, 0, 0, 0, 0, 0]⟩
  else if size = 4 then stored ++ ⟨#[0, 0, 0, 0]⟩ else stored

def expandFront (p : ByteArray) : ByteArray :=
  layout.foldl (fun data (start, size) => data ++ expandWord p start size) ByteArray.empty

def expand (p : ByteArray) : Option ByteArray :=
  if p.size = proofBytes then
    some (expandFront p ++ p.extract physicalFront p.size)
  else none

theorem width_cases (logicalWord : Nat) : width logicalWord = 1 ∨ width logicalWord = 2 ∨ width logicalWord = 4 ∨ width logicalWord = 8 := by
  unfold width
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split <;> simp

theorem plan_length (word pos n : Nat) : (plan word pos n).length = n := by
  induction n generalizing word pos with
  | zero => rfl
  | succ n ih => simp [plan, ih]

theorem valid_plan (p : ByteArray) (word pos n : Nat)
    (h : pos + ((plan word pos n).map Prod.snd).sum ≤ p.size) :
    ∀ field ∈ plan word pos n, field.1 + field.2 ≤ p.size ∧ (field.2 = 1 ∨ field.2 = 2 ∨ field.2 = 4 ∨ field.2 = 8) := by
  induction n generalizing word pos with
  | zero => simp [plan]
  | succ n ih =>
    intro field hm
    simp only [plan, List.mem_cons] at hm
    simp only [plan, List.map_cons, List.sum_cons] at h
    rcases hm with he | he
    · subst field
      exact ⟨by dsimp; omega, width_cases word⟩
    · apply ih (word + 1) (pos + width word) (by omega) field he

theorem expandWord_size (p : ByteArray) (pos take : Nat) (h : pos + take ≤ p.size)
    (ht : take = 1 ∨ take = 2 ∨ take = 4 ∨ take = 8) : (expandWord p pos take).size = 8 := by
  have hs : (p.extract pos (pos + take)).size = take := by
    rw [ByteArray.size_extract, Nat.min_eq_left h, Nat.add_sub_cancel_left]
  rcases ht with rfl | rfl | rfl | rfl
  · unfold expandWord
    rw [if_pos rfl, ByteArray.size_append, hs]
    decide
  · unfold expandWord
    rw [if_neg (by decide), if_pos rfl, ByteArray.size_append, hs]
    decide
  · unfold expandWord
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, ByteArray.size_append, hs]
    decide
  · unfold expandWord
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact hs

theorem expand_fold_size (p acc : ByteArray) (records : List (Nat × Nat))
    (h : ∀ e ∈ records, e.1 + e.2 ≤ p.size ∧ (e.2 = 1 ∨ e.2 = 2 ∨ e.2 = 4 ∨ e.2 = 8)) :
    (records.foldl (fun data (pos, width) => data ++ expandWord p pos width) acc).size =
      acc.size + 8 * records.length := by
  induction records generalizing acc with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨fit, width⟩ := h f List.mem_cons_self
    rw [List.foldl_cons, ih _ (fun e he => h e (List.mem_cons_of_mem _ he)),
      ByteArray.size_append, expandWord_size p f.1 f.2 fit width, List.length_cons]
    omega

def advance (word pos : Nat) : Nat → Nat
  | 0 => pos
  | n + 1 => advance (word + 1) (pos + width word) n

theorem advance_add (word pos a b : Nat) :
    advance word pos (a + b) = advance (word + a) (advance word pos a) b := by
  induction a generalizing word pos with
  | zero => simp [advance]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, advance, advance, ih]
    rw [show word + 1 + a = word + (a + 1) by omega]

/-- Consume one mask at a time while walking a consecutive interval. -/
def advanceIter (masks narrowMasks byteMasks : List UInt64) (bit pos : Nat) : Nat → Nat
  | 0 => pos
  | n+1 =>
    let width := if (byteMasks.head?.getD 0 >>> UInt64.ofNat bit &&& 1) == 1 then 1
      else if (narrowMasks.head?.getD 0 >>> UInt64.ofNat bit &&& 1) == 1 then 2
      else if (masks.head?.getD 0 >>> UInt64.ofNat bit &&& 1) == 1 then 4 else 8
    if bit = 63 then advanceIter masks.tail narrowMasks.tail byteMasks.tail 0 (pos + width) n
    else advanceIter masks narrowMasks byteMasks (bit+1) (pos + width) n

private theorem mask_at (mask : Array UInt64) (word : Nat) :
    mask[word / 64]?.getD 0 = (mask.toList.drop (word / 64)).head?.getD 0 := by
  rw [← Array.getElem?_toList, List.head?_eq_getElem?, List.getElem?_drop, Nat.add_zero]

theorem advance_iter (word pos count : Nat) :
    advance word pos count =
      advanceIter (wordMask.toList.drop (word / 64)) (narrowMask.toList.drop (word / 64)) (byteMask.toList.drop (word / 64)) (word % 64) pos count := by
  induction count generalizing word pos with
  | zero => rfl
  | succ n ih =>
    have eq : width word =
        (if ((byteMask.toList.drop (word / 64)).head?.getD 0 >>> UInt64.ofNat (word % 64) &&& 1) == 1 then 1
         else if ((narrowMask.toList.drop (word / 64)).head?.getD 0 >>> UInt64.ofNat (word % 64) &&& 1) == 1 then 2
         else if ((wordMask.toList.drop (word / 64)).head?.getD 0 >>> UInt64.ofNat (word % 64) &&& 1) == 1
         then 4 else 8) := by
      unfold width oneByte narrow short
      rw [mask_at, mask_at, mask_at]
    rw [advance, ih, advanceIter, ← eq]
    split
    · rename_i h
      have d : (word+1)/64 = word/64 + 1 := by omega
      have m : (word+1)%64 = 0 := by omega
      rw [d, m, ← List.drop_drop, List.drop_one, ← List.drop_drop, List.drop_one, ← List.drop_drop, List.drop_one]
    · rename_i h
      have d : (word+1)/64 = word/64 := by omega
      have m : (word+1)%64 = word%64+1 := by omega
      rw [d,m]


private theorem advance_sum (word pos count : Nat) :
    advance word pos count = pos + ((plan word pos count).map Prod.snd).sum := by
  induction count generalizing word pos with
  | zero => simp [advance, plan]
  | succ n ih =>
    rw [advance, ih, plan, List.map_cons, List.sum_cons]
    omega

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem advance_0_103 : advance 0 0 103 = 824 := by
  rw [advance_iter]
  decide

private theorem advance_103_512 : advance 103 824 409 = 4096 := by
  rw [advance_iter]
  decide

private theorem advance_512_1024 : advance 512 4096 512 = 7977 := by
  rw [advance_iter]
  decide

private theorem advance_1024_1536 : advance 1024 7977 512 = 11683 := by
  rw [advance_iter]
  decide

private theorem advance_1536_2048 : advance 1536 11683 512 = 15389 := by
  rw [advance_iter]
  decide

private theorem advance_2048_2560 : advance 2048 15389 512 = 19089 := by
  rw [advance_iter]
  decide

private theorem advance_2560_3072 : advance 2560 19089 512 = 22788 := by
  rw [advance_iter]
  decide

private theorem advance_3072_3584 : advance 3072 22788 512 = 26487 := by
  rw [advance_iter]
  decide

private theorem advance_3584_4096 : advance 3584 26487 512 = 30191 := by
  rw [advance_iter]
  decide

private theorem advance_4096_4608 : advance 4096 30191 512 = 33905 := by
  rw [advance_iter]
  decide

private theorem advance_4608_5120 : advance 4608 33905 512 = 37625 := by
  rw [advance_iter]
  decide

private theorem advance_5120_5632 : advance 5120 37625 512 = 41359 := by
  rw [advance_iter]
  decide

private theorem advance_5632_6144 : advance 5632 41359 512 = 45135 := by
  rw [advance_iter]
  decide

private theorem advance_6144_6656 : advance 6144 45135 512 = 48870 := by
  rw [advance_iter]
  decide

private theorem advance_6656_7168 : advance 6656 48870 512 = 52259 := by
  rw [advance_iter]
  decide

private theorem advance_7168_7680 : advance 7168 52259 512 = 55820 := by
  rw [advance_iter]
  decide

private theorem advance_7680_7992 : advance 7680 55820 312 = 58112 := by
  rw [advance_iter]
  decide

private theorem advance_7992_8192 : advance 7992 58112 200 = 59712 := by
  rw [advance_iter]
  decide

private theorem advance_8192_8296 : advance 8192 59712 104 = 60512 := by
  rw [advance_iter]
  decide

private theorem advance_8296_8428 : advance 8296 60512 132 = 61560 := by
  rw [advance_iter]
  decide

private theorem advance_8428_8704 : advance 8428 61560 276 = 63738 := by
  rw [advance_iter]
  decide

private theorem advance_8704_9216 : advance 8704 63738 512 = 67834 := by
  rw [advance_iter]
  decide

private theorem advance_9216_9553 : advance 9216 67834 337 = 70464 := by
  rw [advance_iter]
  decide

private theorem advance_9553_10065 : advance 9553 70464 512 = 74560 := by
  rw [advance_iter]
  decide

private theorem advance_10065_10240 : advance 10065 74560 175 = 75960 := by
  rw [advance_iter]
  decide

theorem advance_from_zero_0 : advance 0 0 0 = 0 := rfl

theorem advance_from_zero_103 : advance 0 0 103 = 824 := by
  rw [show (103 : Nat) = 0 + 103 by rfl, advance_add, advance_from_zero_0]
  exact advance_0_103

theorem advance_from_zero_512 : advance 0 0 512 = 4096 := by
  rw [show (512 : Nat) = 103 + 409 by rfl, advance_add, advance_from_zero_103]
  exact advance_103_512

theorem advance_from_zero_1024 : advance 0 0 1024 = 7977 := by
  rw [show (1024 : Nat) = 512 + 512 by rfl, advance_add, advance_from_zero_512]
  exact advance_512_1024

theorem advance_from_zero_1536 : advance 0 0 1536 = 11683 := by
  rw [show (1536 : Nat) = 1024 + 512 by rfl, advance_add, advance_from_zero_1024]
  exact advance_1024_1536

theorem advance_from_zero_2048 : advance 0 0 2048 = 15389 := by
  rw [show (2048 : Nat) = 1536 + 512 by rfl, advance_add, advance_from_zero_1536]
  exact advance_1536_2048

theorem advance_from_zero_2560 : advance 0 0 2560 = 19089 := by
  rw [show (2560 : Nat) = 2048 + 512 by rfl, advance_add, advance_from_zero_2048]
  exact advance_2048_2560

theorem advance_from_zero_3072 : advance 0 0 3072 = 22788 := by
  rw [show (3072 : Nat) = 2560 + 512 by rfl, advance_add, advance_from_zero_2560]
  exact advance_2560_3072

theorem advance_from_zero_3584 : advance 0 0 3584 = 26487 := by
  rw [show (3584 : Nat) = 3072 + 512 by rfl, advance_add, advance_from_zero_3072]
  exact advance_3072_3584

theorem advance_from_zero_4096 : advance 0 0 4096 = 30191 := by
  rw [show (4096 : Nat) = 3584 + 512 by rfl, advance_add, advance_from_zero_3584]
  exact advance_3584_4096

theorem advance_from_zero_4608 : advance 0 0 4608 = 33905 := by
  rw [show (4608 : Nat) = 4096 + 512 by rfl, advance_add, advance_from_zero_4096]
  exact advance_4096_4608

theorem advance_from_zero_5120 : advance 0 0 5120 = 37625 := by
  rw [show (5120 : Nat) = 4608 + 512 by rfl, advance_add, advance_from_zero_4608]
  exact advance_4608_5120

theorem advance_from_zero_5632 : advance 0 0 5632 = 41359 := by
  rw [show (5632 : Nat) = 5120 + 512 by rfl, advance_add, advance_from_zero_5120]
  exact advance_5120_5632

theorem advance_from_zero_6144 : advance 0 0 6144 = 45135 := by
  rw [show (6144 : Nat) = 5632 + 512 by rfl, advance_add, advance_from_zero_5632]
  exact advance_5632_6144

theorem advance_from_zero_6656 : advance 0 0 6656 = 48870 := by
  rw [show (6656 : Nat) = 6144 + 512 by rfl, advance_add, advance_from_zero_6144]
  exact advance_6144_6656

theorem advance_from_zero_7168 : advance 0 0 7168 = 52259 := by
  rw [show (7168 : Nat) = 6656 + 512 by rfl, advance_add, advance_from_zero_6656]
  exact advance_6656_7168

theorem advance_from_zero_7680 : advance 0 0 7680 = 55820 := by
  rw [show (7680 : Nat) = 7168 + 512 by rfl, advance_add, advance_from_zero_7168]
  exact advance_7168_7680

theorem advance_from_zero_7992 : advance 0 0 7992 = 58112 := by
  rw [show (7992 : Nat) = 7680 + 312 by rfl, advance_add, advance_from_zero_7680]
  exact advance_7680_7992

theorem advance_from_zero_8192 : advance 0 0 8192 = 59712 := by
  rw [show (8192 : Nat) = 7992 + 200 by rfl, advance_add, advance_from_zero_7992]
  exact advance_7992_8192

theorem advance_from_zero_8296 : advance 0 0 8296 = 60512 := by
  rw [show (8296 : Nat) = 8192 + 104 by rfl, advance_add, advance_from_zero_8192]
  exact advance_8192_8296

theorem advance_from_zero_8428 : advance 0 0 8428 = 61560 := by
  rw [show (8428 : Nat) = 8296 + 132 by rfl, advance_add, advance_from_zero_8296]
  exact advance_8296_8428

theorem advance_from_zero_8704 : advance 0 0 8704 = 63738 := by
  rw [show (8704 : Nat) = 8428 + 276 by rfl, advance_add, advance_from_zero_8428]
  exact advance_8428_8704

theorem advance_from_zero_9216 : advance 0 0 9216 = 67834 := by
  rw [show (9216 : Nat) = 8704 + 512 by rfl, advance_add, advance_from_zero_8704]
  exact advance_8704_9216

theorem advance_from_zero_9553 : advance 0 0 9553 = 70464 := by
  rw [show (9553 : Nat) = 9216 + 337 by rfl, advance_add, advance_from_zero_9216]
  exact advance_9216_9553

theorem advance_from_zero_10065 : advance 0 0 10065 = 74560 := by
  rw [show (10065 : Nat) = 9553 + 512 by rfl, advance_add, advance_from_zero_9553]
  exact advance_9553_10065

theorem advance_from_zero_10240 : advance 0 0 10240 = 75960 := by
  rw [show (10240 : Nat) = 10065 + 175 by rfl, advance_add, advance_from_zero_10065]
  exact advance_10065_10240

theorem fixed_layout : (layout.map Prod.snd).sum = physicalFront := by
  have sum := advance_sum 0 0 10240
  rw [advance_from_zero_10240, Nat.zero_add] at sum
  exact sum.symm

theorem layout_length : layout.length = logicalFront / 8 := plan_length _ _ _

private theorem valid_plan_at_finish (p : ByteArray) (word pos count : Nat)
    (h : advance word pos count ≤ p.size) :
    ∀ e ∈ plan word pos count, e.1 + e.2 ≤ p.size ∧ (e.2 = 1 ∨ e.2 = 2 ∨ e.2 = 4 ∨ e.2 = 8) := by
  apply valid_plan
  rw [← advance_sum]
  exact h

theorem layout_valid (p : ByteArray) (h : physicalFront ≤ p.size) :
    ∀ e ∈ layout, e.1 + e.2 ≤ p.size ∧ (e.2 = 1 ∨ e.2 = 2 ∨ e.2 = 4 ∨ e.2 = 8) :=
  valid_plan_at_finish p 0 0 10240 (Nat.le_trans (Nat.le_of_eq advance_from_zero_10240) h)

attribute [local irreducible] layout

theorem expandFront_size (p : ByteArray) (h : physicalFront ≤ p.size) :
    (expandFront p).size = logicalFront := by
  unfold expandFront
  rw [expand_fold_size _ _ _ (layout_valid p h), layout_length]
  rfl

attribute [local irreducible] expandFront

theorem expand_size (p q : ByteArray) (h : expand p = some q) : q.size = 196224 := by
  unfold expand at h
  split at h
  · rename_i size
    have fit : physicalFront ≤ p.size := by rw [size]; decide
    cases h
    rw [ByteArray.size_append, expandFront_size p fit, ByteArray.size_extract, Nat.min_self, size]
    rfl
  · contradiction

end ShortFrontAligned
