import PackedExtChainDense

namespace Packed674.Nonce
open RecursionFast Lvm.X Lvm6.Balanced
open Lvm6.CompactB (denseBase)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 80000

/- The original prefix has eight padding words in each first-layer row.
   The first two runs hold the encoded nonce stream and its size.
   The following runs provide temporary words. Zero them all before replay. -/
def queue := (List.range 8).map (863+·) ++ (List.range 6).map (895+·)
def firstSlots : List Nat :=
  [122,123,124,125,126,127,128,135,142,149,156,163,170,177,184,191,198,205,212,
   219,226,233,242,251,260,269,278,293,302,311,320,339,340,341,346,351,356,361,
   366,371,376,381,386,391,396,401,406,411,416,423,430,437,444,451,458,467,474,
   481,490,495,500,505,510,515,520,525,530,535,540,545,550,555,560,565,572,579,
   586,593,600,607,614,621,628,637,640,703]
def laterSlots := [109,710,731,756,783,812,825,838,1351,1372,1397,1424,1453,1466,1479,
    1864,1885,1910,1937,1966]
def lows := [5] ++ List.replicate 6 0 ++ List.replicate 15 1 ++
    List.replicate 10 2 ++ [1,0] ++ List.replicate 24 1 ++ [2] ++
    List.replicate 24 1 ++ [2,1,13] ++
    [15,1,16,16,16,15,10,23,10,11,11,11,10,5,23,4,5,5,6,5,23]
def locations := firstSlots ++ laterSlots

def init : List Prim :=
  [.const 927 1, .const 928 0, .const 929 64,
   .const 930 0x5555555555555555, .const 931 0x3333333333333333,
   .const 932 0x0f0f0f0f0f0f0f0f, .const 933 0x0101010101010101,
   .const 934 56, .op .ltu 934 934 901, .op .sub 934 928 934,
   .const 959 2, .const 960 4, .const 961 56]

def advance : List Prim :=
  ((queue.zip queue.tail).flatMap fun (a,b) =>
    [Prim.op .shr a a 962, .op .shl 963 b 964, .op .or a a 963]) ++
    [.op .shr 900 900 962]

-- Count the trailing zeroes with a population count, then consume the delimiter.
-- The last nonce is only needed after prefix replay.
def item (dest k : Nat) : List Prim :=
  [.const 965 (toWord k), .const 966 (toWord (2^k-1)),
   .op .and 966 863 966, .op .shr 962 863 965,
   .op .sub 963 962 927, .op .xor 962 962 963,
   .op .shr 963 962 927, .op .and 963 963 930, .op .sub 962 962 963,
   .op .shr 963 962 959, .op .and 963 963 931,
   .op .and 962 962 931, .op .add 962 962 963,
   .op .shr 963 962 960, .op .add 962 962 963, .op .and 962 962 932,
   .op .mul 962 962 933, .op .shr 962 962 961,
   .op .sub 963 962 927, .op .shl 963 963 965, .op .or 963 963 966,
   .op .xor 963 963 dest, .op .and 963 963 934, .op .xor dest dest 963,
   .op .add 962 962 965, .op .sub 964 929 962] ++ advance

def clearWords : List Prim :=
  (queue ++ [901] ++ (List.range 8).map (927+·) ++ (List.range 8).map (959+·)).map
    fun i => .const i 0

def ops : List Prim :=
  init ++ (locations.zip lows).flatMap (fun (i,k) => item i k) ++ clearWords

def shift (b : Nat) : Prim → Prim
  | .const d x => .const (b+d%2067) x
  | .op f d a c => .op f (b+d%2067) (b+a%2067) (b+c%2067)

attribute [local irreducible] ops
def program := XIR.blk (ops.map (shift denseBase))
def simulate (w : List Word) := runPrims (ops.map (shift 0)) w.toArray
def restored (buf : Proof) : Proof :=
  ⟨(wordsBytes (simulate (packFast buf.data.toList)).toList).toArray⟩

theorem lengths : locations.length = 106 ∧ lows.length = 107 ∧ ops.length = 7040 := by
  decide +kernel

theorem wf : WF program := by
  intro p h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  cases q <;> simp only [shift,Prim.dst,denseBase] <;> omega

theorem size : sizeIR program = 14079 := by
  simp only [program,sizeIR,List.length_map,lengths.2.2]
  decide

theorem work (t : Nat) : cost program t = 14079 := by
  simp only [program,cost,List.length_map,lengths.2.2]
  decide

def Aligned (m w : Mem) :=
  denseBase+2067 ≤ m.size ∧ w.size = 2067 ∧ ∀ j < 2067, rd m (denseBase+j) = rd w j

theorem Aligned.write {m w : Mem} (a : Aligned m w) (i : Nat) (v : Word) (hi : i < 2067) :
    Aligned (m.setIfInBounds (denseBase+i) v) (w.setIfInBounds i v) := by
  obtain ⟨hm,hw,e⟩ := a
  refine ⟨by simpa only [Array.size_setIfInBounds] using hm,by simpa only [Array.size_setIfInBounds] using hw,?_⟩
  intro j hj
  by_cases ij : i = j
  · subst j
    rw [rd_set_self (by omega),rd_set_self (by omega)]
  · rw [rd_set_ne (by omega),rd_set_ne ij,e j hj]

theorem Aligned.step {m w : Mem} (h : Aligned m w) (p : Prim) :
    Aligned ((shift denseBase p).run m) ((shift 0 p).run w) := by
  cases p with
  | const d v =>
    simp only [shift,Prim.run,Nat.zero_add]
    exact h.write _ _ (by omega)
  | op f d a c =>
    simp only [shift,Prim.run,Nat.zero_add,h.2.2 _ (Nat.mod_lt _ (by decide : 0 < 2067))]
    exact h.write _ _ (by omega)

theorem alignedRun (ps : List Prim) (m w : Mem) (h : Aligned m w) :
    Aligned (runPrims (ps.map (shift denseBase)) m) (runPrims (ps.map (shift 0)) w) := by
  induction ps generalizing m w with
  | nil => exact h
  | cons p ps ih => exact ih _ _ (h.step p)

theorem keepRun (ps : List Prim) (m : Mem) (z : Nat) (outside : z < denseBase ∨ denseBase+2067 ≤ z) :
    rd (runPrims (ps.map (shift denseBase)) m) z = rd m z := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    change rd (runPrims (ps.map (shift denseBase)) ((shift denseBase p).run m)) z = _
    rw [ih]
    cases p <;> simp only [shift,Prim.run] <;> apply rd_set_ne <;> omega

theorem run (I : Array Word) (s : St) (hz : denseBase+2067 ≤ s.M.size) :
    Dense.prefixWords (semXIR I program s) = (simulate (Dense.prefixWords s)).toList ∧
    ∀ z, z < denseBase ∨ denseBase+2067 ≤ z → rd (semXIR I program s).M z = rd s.M z := by
  have a : Aligned s.M (Dense.prefixWords s).toArray := by
    refine ⟨hz,by rw [List.size_toArray,Dense.prefixWords_length],?_⟩
    intro j hj
    have hj' : j < (Dense.prefixWords s).toArray.size := by
      rw [List.size_toArray,Dense.prefixWords_length]; exact hj
    change _ = (Dense.prefixWords s).toArray.getD j 0
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hj']
    simp [Dense.prefixWords]
  have h : Aligned (semXIR I program s).M (simulate (Dense.prefixWords s)) :=
    alignedRun ops _ _ a
  refine ⟨?_,keepRun ops s.M⟩
  apply List.ext_getElem
  · rw [Dense.prefixWords_length,Array.length_toList,h.2.1]
  · intro j hj hk
    rw [Dense.prefixWords_length] at hj
    rw [Array.length_toList] at hk
    simp only [Dense.prefixWords,List.getElem_map,List.getElem_range,Array.getElem_toList]
    rw [h.2.2 j hj,rd,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hk,Option.getD_some]
    rfl
end Packed674.Nonce
