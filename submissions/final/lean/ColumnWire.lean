import PackedExtChainSlots
import PackedExtChainRecover

/-! ## Wire -/

section
namespace Packed674.Columns14.Wire
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Machine.Chain
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- The nonce table spans the first 32-byte suffix and half of the second.
Exchanging the 22- and 37-bit fields puts the boundary between nonces. -/
def stream (π : Proof) (start : Nat) :=
  π.extract start (start+32) ++ π.extract (start+256) (start+272)

theorem extract_stream (π : Proof) (start : Nat) (hp : start + 272 ≤ π.size)
    (bit width : Nat) (hw : width ≤ 64) (fit : bit + width ≤ 384)
    (aligned : bit + width ≤ 256 ∨ 256 ≤ bit) :
    extractBitsNat (stream π start) bit width =
      if bit + width ≤ 256 then extractBitsNat π (8*start+bit) width
      else extractBitsNat π (8*(start+256)+(bit-256)) width := by
  let a := π.extract start (start+32)
  let b := π.extract (start+256) (start+272)
  have ha : a.data.toList.length = 32 := by simp [a]; omega
  have high : ofLE (stream π start).data.toList / 2^256 = ofLE b.data.toList := by
    change ofLE (a ++ b).data.toList / 2^256 = _
    simp only [ByteArray.data_append,Array.toList_append]
    rw [show (2:Nat)^256 = 256^a.data.toList.length by rw [ha]; decide,
      ofLE_drop_div _ _ (by simp),List.drop_left]
  have low : ofLE (stream π start).data.toList % 2^256 = ofLE a.data.toList := by
    change ofLE (a ++ b).data.toList % 2^256 = _
    simp only [ByteArray.data_append,Array.toList_append]
    rw [show (2:Nat)^256 = 256^a.data.toList.length by rw [ha]; decide,
      ofLE_take_mod _ _ (by simp),List.take_left]
  split
  next h =>
    rw [← extract_slice π start (start+32) bit width hw (by omega),extract_all _ _ _ hw,extract_all _ _ _ hw,
      ← low, div_low _ _ _ _ h]
  next h =>
    have h' : 256 ≤ bit := by omega
    rw [← extract_slice π (start+256) (start+272) (bit-256) width hw (by omega),extract_all _ _ _ hw,
      extract_all _ _ _ hw,← high,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le h']

/-- Byte offsets relative to the opening, bit offsets within the packed stream,
and widths of the 21 grinding nonces. -/
def slots14 : List (Nat × Nat × Nat) :=
  [(32,0,21), (184,21,10), (352,31,21), (552,52,21), (768,267,22),
   (1000,110,22), (1104,132,15), (1208,147,35),
   (5312,182,12), (5480,194,15), (5680,209,15), (5896,224,16),
   (6128,240,16), (6232,256,11), (6336,73,37),
   (9160,289,12), (9328,301,12), (9528,313,12), (9744,325,12),
   (9976,337,13), (11600,350,34)]

def fits14 (x : Nat × Nat × Nat) :=
  let (p,b,n) := x
  decide (p+8 ≤ 13768 ∧ n ≤ 64 ∧ b+n ≤ 384 ∧
    (b+n ≤ 256 ∨ 256 ≤ b))

theorem slots_fit : slots14.all fits14 = true := by decide +kernel

def readNonce (π : Proof) (start bit width : Nat) :=
  if bit + width ≤ 256 then extractBitsNat π (8*start+bit) width
  else extractBitsNat π (8*(start+256)+(bit-256)) width

theorem readNonce_eq (π : Proof) (start : Nat) (hp : start + 272 ≤ π.size)
    (p b n : Nat) (hx : (p,b,n) ∈ slots14) :
    readNonce π start b n = extractBitsNat (stream π start) b n := by
  have h := List.all_eq_true.mp slots_fit _ hx
  simp only [fits14,decide_eq_true_eq] at h
  exact (extract_stream π start hp b n h.2.1 h.2.2.1 h.2.2.2).symm

/-- Restore nonce fields and the sixteen zero suffixes, then append the
sibling bytes which occupied those holes. The front is passed through. -/
def decode (base : Nat) (π : Proof) : Option Proof := do
  guard (base + 13768 ≤ π.size)
  let mut out := π
  let mut spill := ByteArray.emptyWithCapacity 632
  for (p,b,n) in slots14 do
    let atByte := base+p
    spill := spill ++ π.extract atByte (atByte+8)
    let w := putLE64 (readNonce π (base+1440) b n)
    out := w.copySlice 0 out atByte 8
  let zeros := ByteArray.mk (Array.replicate 32 0)
  for j in [:16] do
    let pos := base+1440+256*j
    let used := min 32 (48-32*j)
    spill := spill ++ π.extract (pos+used) (pos+32)
    out := zeros.copySlice 0 out pos 32
  return out ++ spill

end Packed674.Columns14.Wire

end

/-! ## Extractor -/

section
namespace Packed674.Columns14.Extractor
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Machine.Chain
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000

/-- Each opening nonce is now a contiguous slice within one of two rows. -/
def nonceSlot (b n : Nat) : Slot :=
  ((if b < 256 then 8*7240+b else 8*7496+(b-256)), n)

def pieces : List (Nat × Nat × Nat) → Nat → List PieceSpec
  | [], w => [(w,64,2105-w)]
  | (p,b,n)::xs, w =>
    let j := 725+p/8
    let s := nonceSlot b n
    (w,64,j-w) :: (s.1,s.2,1) :: pieces xs (j+1)

/-- The first 28 words of each row are on disk. Four zero words are restored.
The 2236-word chain window ends 66 field elements into the final polynomial. -/
def rows : List PieceSpec :=
  (List.range 16).flatMap fun i => [(877+32*i,64,28),(0,65,4)]

def seed14 : List PieceSpec := [(725,64,4),(57920,21,1),(730,64,12)]

def disk14 : List PieceSpec :=
  (pieces ((Wire.slots14.drop 1).take 7) 742).dropLast ++ rows ++
    pieces ((Wire.slots14.drop 8).take 12) 1389

def fields := headerSlots ++ seed14.flatMap pieceSlots ++ bodySlots bodySpec 103 0 ++
  disk14.flatMap pieceSlots

theorem fields_length : fields.length = 2236 := by decide +kernel

theorem fields_good : fields.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel

theorem fields_split : fields[164]? = some (54,2) ∧
    (fields.take 164 ++ fields.drop 165).contains (54,2) = false := by decide +kernel

def plan14 : Plan :=
  ⟨fields,2236,709,fields_length,le_rfl,by decide,fields_good,fields_split⟩

theorem resources : WF plan14.code ∧ NoLoopT plan14.code ∧ hasOut plan14.code = false ∧
    sizeIR plan14.code ≤ 72500 ∧ ∀ t, cost plan14.code t ≤ 99000 := by
  obtain ⟨a,b,c,d,e⟩ := plan14.resources
  exact ⟨a,b,c,d.trans (by decide),fun t => (e t).trans (by decide)⟩

def tape (π : Proof) := concatBytes (fields.map (plan14.read π))

theorem read_word (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + 2236 ≤ s.M.size)
    {j : Nat} (hj : j < 2236) :
    let v := semXIR (extractorInput c π L).toArray plan14.code s
    rd v.M (denseBase+j) = toWord (ofLE (plan14.read π (fields[j]'(by rw [fields_length]; exact hj))).data.toList) :=
  plan14.read_word c π L s hp hs hz hj

end Packed674.Columns14.Extractor

end
