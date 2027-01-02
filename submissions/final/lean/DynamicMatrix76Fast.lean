import DynamicMatrix76
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm6 Lvm6.V Lvm6.Ty Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def table (p : List FE2) (j : Nat) :=
  let c := chunk p
  c.weights.getD (j%c.radix) 0
def low (p : List FE2) := p.take 7 ++ (p.drop 20).take 6
def highX (p : List FE2) := (p.take 20).drop 7
def highY (p : List FE2) := (p.drop 20).drop 6
theorem point (p : List FE2) (hp : p.length = 41) (h : Group) (t : Tap) :
    eqAtF p ((combine h t).x + 2^xVars*(combine h t).y) =
      table (highX p) h.x * table (highY p) h.y * table (low p) t.1 := by
  let r := (combine h t).x + 2^xVars*(combine h t).y
  have e : r = t.1%128 + 128*(h.x%8192) + 1048576*(t.1/128%64 + 64*h.y) := rfl
  have len : (p.take 20).length = 20 := by simp [hp]
  have la : (p.take 7).length = 7 := by simp [hp]
  have lb : (highX p).length = 13 := by simp [highX,hp]
  have lc : ((p.drop 20).take 6).length = 6 := by simp [hp]
  have split := eqAtF_append (p.take 20) (p.drop 20) r
  rw [List.take_append_drop,len] at split
  have x := eqAtF_append ((p.take 20).take 7) (highX p) r
  rw [highX,List.take_append_drop,List.take_take,show min 7 20 = 7 by decide,la] at x
  have y := eqAtF_append ((p.drop 20).take 6) (highY p) (r/2^20)
  rw [highY,List.take_append_drop,lc] at y
  have mod_eq (q : List FE2) (i j : Nat) (he : i%2^q.length = j%2^q.length) :
      eqAtF q i = eqAtF q j := by rw [eqAtF_mod q i,he,← eqAtF_mod]
  have a := mod_eq (p.take 7) r t.1 (by rw [la]; omega)
  have b := mod_eq (highX p) (r/2^7) h.x (by rw [lb]; omega)
  have c := mod_eq ((p.drop 20).take 6) (r/2^20) (t.1/2^7) (by rw [lc]; omega)
  have d : r/2^20/2^6 = h.y := by omega
  change eqAtF p r = _
  rw [split,x,y,a,show eqAtF ((p.take 20).drop 7) (r/2^7) = _ from b,c,d]
  simp only [table,chunk_ok,low,eqAtF_append,la,highY,highX]
  ac_rfl
def selector (g : FE2) (o : Nat) := if o = 0 then 1 else if o = 1 then g else g*g
def pattern (a : Chunk) (ts : Array Tap) : FE2 :=
  ts.foldl (fun s t =>
    let k := a.weights.getD (t.1%a.radix) 0
    s + if t.2 == 1 then k else m2B t.2 k) 0
def basis : FE2 := ⟨0,1⟩
def scaled (a : Chunk) := a.weights.map KT.mX
theorem scaled_eq (a : Chunk) : scaled a = a.weights.map (m2B basis) := by
  have e : KT.mX = m2B basis := funext fun w => by rw [KT.mX_eq,m2B_mul]; rfl
  rw [scaled,e]
@[noinline] def tapTable (a : Chunk) (b : Array FE2) :=
  Array.ofFn fun i : Fin 16384 =>
    if i.val < 8192 then a.weights.getD i.val 0 else b.getD (i.val-8192) 0
@[inline] def decodeTap (a : Chunk) (table : Array FE2) (ts : Array Tap) (code : Nat) :=
  if code < 16384 then table.getD code 0 else
    let t := ts.getD (code-16384) (0,0)
    m2B t.2 (a.weights.getD (t.1%a.radix) 0)
def scanRaw (a : Chunk) (b : Array FE2) (pat : PackedPattern) :=
  pat.1.foldl (fun s i => s + decodeTap a b pat.2 i) 0
theorem decodeTap_eq (a : Chunk) (ha : a.radix = 8192) (ts : Array Tap) (i : Fin ts.size) :
    decodeTap a (tapTable a (scaled a)) ts (tapCode i.val ts[i]) =
      (if ts[i].2 == 1 then a.weights.getD (ts[i].1%a.radix) 0 else
        m2B ts[i].2 (a.weights.getD (ts[i].1%a.radix) 0)) := by
  have get (j : Nat) : (scaled a).getD j 0 = m2B basis (a.weights.getD j 0) := by
    rw [scaled_eq,Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getD_eq_getD_getElem?]
    cases a.weights[j]? <;> simp [m2B_mul]
  have val : ts.getD i.val (0,0) = ts[i] := by
    simp [Array.getD_eq_getD_getElem?,i.isLt]
  generalize ts[i] = t at val ⊢
  unfold tapCode
  split
  · rename_i h
    have lt : t.1 < 16384 := by omega
    simp [decodeTap,lt,tapTable,Array.getD_eq_getD_getElem?,h.1,h.2,ha,Nat.mod_eq_of_lt h.1]
  split
  · rename_i h
    have e : t.2 = basis := h.2
    have ne : basis ≠ 1 := by grind
    have lt : 8192+t.1 < 16384 := by omega
    have read : (tapTable a (scaled a)).getD (8192+t.1) 0 = (scaled a).getD t.1 0 := by
      simp [tapTable,Array.getD_eq_getD_getElem?,lt]
    simp [decodeTap,lt,read,get,ha,Nat.mod_eq_of_lt h.1,ne,e]
  · simp only [decodeTap,
      ite_eq_right (by omega : ¬ 16384+i.val < 16384),Nat.add_sub_cancel_left,val]
    by_cases h : t.2 = 1 <;> simp [h,m2B_mul]
theorem scanRaw_eq (a : Chunk) (ha : a.radix = 8192) :
    (scanRaw a (tapTable a (scaled a))) ∘ rawPattern = pattern a := by
  funext ts
  let f : Tap → FE2 := fun t => if t.2 == 1 then a.weights.getD (t.1%a.radix) 0
    else m2B t.2 (a.weights.getD (t.1%a.radix) 0)
  have he : (rawPattern ts).1.map (decodeTap a (tapTable a (scaled a)) ts) = ts.map f := by
    ext i hi
    · simp [rawPattern]
    · simp only [Array.size_map,rawPattern,Array.size_ofFn] at hi
      simp only [Array.getElem_map,rawPattern,Array.getElem_ofFn]
      exact decodeTap_eq a ha ts ⟨i,hi⟩
  have h := congrArg (fun arr : Array FE2 => arr.foldl (· + ·) 0) he
  simp only [Array.foldl_map] at h
  exact h
@[inline] def scalarWeight (c : FK) (w : FE2) : FE2 :=
  ⟨fastMul c w.re,fastMul c w.im⟩
theorem scalarWeight_eq (c : FK) (w : FE2) :
    scalarWeight c w = (⟨c,0⟩ : FE2) * w := by
  simp [scalarWeight,fastMul_eq,FE2.mul_def]
@[inline] def generalTap (c w : FE2) :=
  if c.im = 0 then scalarWeight c.re w else m2B c w
theorem generalTap_eq (c w : FE2) : generalTap c w = m2B c w := by
  cases c
  simp only [generalTap]
  split
  · next h => simp [h,scalarWeight_eq,m2B_mul]
  · rfl
@[noinline] def pairTable (b : Array FE2) :=
  b ++ Array.ofFn fun i : Fin 8064 => b.getD i.val 0 + b.getD (i.val+8320) 0
@[inline] def readCode (a : Chunk) (b : Array FE2) (ts : Array Tap) (code : Nat) :=
  if code < 24448 then b.getD code 0 else
    let t := ts.getD (code-24448) (0,0)
    generalTap t.2 (a.weights.getD (t.1%a.radix) 0)
def scanCodes (a : Chunk) (b : Array FE2) (pat : PackedPattern) :=
  pat.1.foldl (fun s i => s + readCode a b pat.2 i) 0
@[noinline] def uncommon (a : Chunk) (ts : Array Tap) (code : Nat) :=
  let t := ts.getD (code-24448) (0,0)
  generalTap t.2 (a.weights.getD (t.1%a.radix) 0)
def sumCodes (a : @& Chunk) (b : @& Array FE2) (ts : @& Array Tap)
    (codes : @& Array Nat) (stop : USize) (hs : stop.toNat = codes.size)
    (hb : codes.size < 4294967296) (i : USize) (r s : UInt64) : FE2 :=
  if h : i < stop then
    have hi : i.toNat < codes.size := hs ▸ (show i.toNat < stop.toNat from h)
    let k := codes.uget i hi
    let x := if k < 24448 then b.getD k 0 else uncommon a ts k
    sumCodes a b ts codes stop hs hb (i+1) (r ^^^ x.re.val) (s ^^^ x.im.val)
  else ⟨⟨r⟩,⟨s⟩⟩
termination_by codes.size - i.toNat
decreasing_by rw [usize_toNat_add_one i (by omega)]; omega
theorem sumCodes_eq (a : Chunk) (b : Array FE2) (ts : Array Tap)
    (codes : Array Nat) (stop : USize) (hs : stop.toNat = codes.size)
    (hb : codes.size < 4294967296) (i : USize) (r s : UInt64) :
    sumCodes a b ts codes stop hs hb i r s =
    (codes.toList.drop i.toNat).foldl (fun z k => z + readCode a b ts k) (⟨⟨r⟩,⟨s⟩⟩ : FE2) := by
  rw [sumCodes]
  split
  · next h =>
      have hi : i.toNat < codes.size := hs ▸ (show i.toNat < stop.toNat from h)
      have hl : i.toNat < codes.toList.length := by simpa
      rw [sumCodes_eq,usize_toNat_add_one i (by omega),List.drop_eq_getElem_cons hl,
        List.foldl_cons,Array.getElem_toList]
      rfl
  · next h =>
      have hi : stop.toNat ≤ i.toNat := le_of_not_gt h
      rw [List.drop_eq_nil_of_le (by simpa [← hs] using hi : codes.toList.length ≤ i.toNat)]
      rfl
termination_by codes.size - i.toNat
decreasing_by rw [usize_toNat_add_one i (by omega)]; omega
def scanFast (a : Chunk) (b : Array FE2) (pat : PackedPattern) :=
  if small : pat.1.size < 1073741824 then
    have h : pat.1.size < 4294967296 := by omega
    sumCodes a b pat.2 pat.1 (USize.ofNat pat.1.size) (usize_toNat_ofNat_lt _ h) h 0 0 0
  else scanCodes a b pat
theorem scanFast_eq (a : Chunk) (b : Array FE2) : scanFast a b = scanCodes a b := by
  funext pat
  unfold scanFast
  split
  · rw [sumCodes_eq,scanCodes,← Array.foldl_toList,USize.toNat_zero,List.drop_zero]
    rfl
  · rfl
theorem singleCode_eq (a : Chunk) (b : Array FE2) (hb : b.size = 16384)
    (ts : Array Tap) (i : Nat) :
    readCode a (pairTable b) ts (singleCode i) = decodeTap a b ts i := by
  by_cases h : i < 16384
  · have hi : i < b.size := by omega
    simp [readCode,singleCode,h,show i < 24448 by omega,decodeTap,pairTable,
      Array.getD_eq_getD_getElem?,Array.getElem?_append,hi]
  · simp [readCode,singleCode,h,show ¬ i+8064 < 24448 by omega,decodeTap,
      show i+8064-24448=i-16384 by omega,generalTap_eq]
theorem pairCode_eq (a : Chunk) (b : Array FE2) (hb : b.size = 16384)
    (ts : Array Tap) (i : Nat) (hi : i < 8064) :
    readCode a (pairTable b) ts (16384+i) =
      decodeTap a b ts i + decodeTap a b ts (i+8320) := by
  simp [readCode,decodeTap,pairTable,show 16384+i < 24448 by omega,
    show i < 16384 by omega,show i+8320 < 16384 by omega,
    Array.getD_eq_getD_getElem?,hb]
theorem pairCodes_eq (a : Chunk) (b : Array FE2) (hb : b.size = 16384)
    (ts : Array Tap) (xs : List Nat) (z : FE2) :
    (pairCodes xs).foldl (fun s i => s + readCode a (pairTable b) ts i) z =
      xs.foldl (fun s i => s + decodeTap a b ts i) z := by
  induction xs using pairCodes.induct generalizing z with
  | case1 => rfl
  | case2 i => simp [pairCodes,singleCode_eq a b hb]
  | case3 i j is h ih =>
      rw [pairCodes,ite_eq_left h,List.foldl_cons,ih,pairCode_eq a b hb ts i h.1,
        ← add_assoc,h.2]
      rfl
  | case4 i j is h ih =>
      rw [pairCodes,ite_eq_right h,List.foldl_cons,singleCode_eq a b hb,ih]
      rfl
theorem scanCodes_eq (a : Chunk) (ha : a.radix = 8192) :
    (scanCodes a (pairTable (tapTable a (scaled a)))) ∘ packPattern = pattern a := by
  rw [← scanRaw_eq a ha]
  funext ts
  simp only [Function.comp_apply,scanCodes,scanRaw,packPattern,← Array.foldl_toList]
  exact pairCodes_eq a _ (by simp [tapTable]) ts _ _
def multiplier (x : Chunk) (y : Nat → FE2) (g : FE2) (h : Group) : FE2 :=
  m2B (selector g h.o)
    (m2B (x.weights.getD (h.x%x.radix) 0) (y h.y))
structure FixedRow where
  key : Nat
  c0 : FE2
  c1 : FE2
  c2 : FE2
  total : FE2
def emptyRow (key : Nat) (s : FE2) : FixedRow := ⟨key,0,0,0,s⟩
@[inline] def flushRow (x : Chunk) (g : FE2) (s : FixedRow) :=
  s.total + m2B (x.weights.getD (s.key%x.radix) 0)
    (s.c0 + m2B g (s.c1 + m2B g s.c2))
@[inline] def addTerm (s : FixedRow) (o : Nat) (k : FE2) : FixedRow :=
  if o = 0 then {s with c0 := s.c0+k} else
  if o = 1 then {s with c1 := s.c1+k} else {s with c2 := s.c2+k}
@[inline] def extendRow (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (s : FixedRow) (h : Group) :=
  let r := if s.key = h.x then s else emptyRow h.x (flushRow x g s)
  addTerm r h.o (m2B (y h.y) (ps.getD h.pat 0))
theorem flushEmpty (x : Chunk) (g : FE2) (key : Nat) (s : FE2) :
    flushRow x g (emptyRow key s) = s := by simp [flushRow,emptyRow,m2B_mul]
theorem flushTerm (x : Chunk) (g : FE2) (s : FixedRow) (o : Nat) (k : FE2) :
    flushRow x g (addTerm s o k) = flushRow x g s +
      selector g o * (x.weights.getD (s.key%x.radix) 0 * k) := by
  unfold addTerm selector
  split_ifs <;> simp only [flushRow,m2B_mul,mul_add,one_mul] <;> ring
theorem flushExtend (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (s : FixedRow) (h : Group) :
    flushRow x g (extendRow x y g ps s h) = flushRow x g s +
      m2B (multiplier x y g h) (ps.getD h.pat 0) := by
  rw [extendRow,flushTerm,multiplier,m2B_mul,m2B_mul,m2B_mul,m2B_mul]
  split
  · rename_i he
    rw [he]
    ac_rfl
  · rw [flushEmpty]
    simp only [emptyRow]
    ac_rfl
theorem flushFold (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (hs : List Group) (s : FixedRow) :
    flushRow x g (hs.foldl (extendRow x y g ps) s) =
      hs.foldl (fun sum h => sum + m2B (multiplier x y g h) (ps.getD h.pat 0))
        (flushRow x g s) := by
  induction hs generalizing s with
  | nil => rfl
  | cons h hs ih => rw [List.foldl_cons,ih,flushExtend,List.foldl_cons]
abbrev StripValues := FE2 × FE2 × FE2
def stripValue (y : Chunk) : List Tap → FE2
  | [] => 0
  | t::ts => m2B t.2 (y.weights.getD (t.1%y.radix) 0) + stripValue y ts
@[noinline] def stripValues (y : Chunk) (s : Strips) : StripValues :=
  (stripValue y s.1,stripValue y s.2.1,stripValue y s.2.2)
def addStrips (x : Chunk) (i : Nat) (s : StripValues) :=
  let w := fun j => x.weights.getD (j%x.radix) 0
  m2B (w i) s.1 + m2B (w (i+1)) s.2.1 + m2B (w (i+2)) s.2.2
def runPattern (a : Chunk) (b : Array FE2) (x : Chunk) (u v : StripValues) : ScanPlan → FE2
  | .plain pat => scanFast a b pat
  | .shared second i => addStrips x i (if second then v else u)
@[noinline] def basisTable (a : Chunk) (b : Array FE2) :=
  if a.weights.size = 8192 ∧ b.size = 8192 then
    Array.mkEmpty (a.weights.size + b.size + 8064) ++ a.weights ++ b
  else tapTable a b
theorem basisTable_eq (a : Chunk) (b : Array FE2) : basisTable a b = tapTable a b := by
  simp only [basisTable,Array.mkEmpty_eq,Array.empty_append]
  split
  · next h =>
      obtain ⟨ha,hb⟩ := h
      unfold tapTable
      apply Array.ext
      · simp [ha,hb]
      · intro i hi _
        rw [Array.getElem_ofFn]
        simp only [Array.size_append,ha,hb] at hi
        by_cases lt : i < 8192
        · rw [ite_eq_left lt,Array.getElem_append_left (by omega : i < a.weights.size)]
          simp [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (by omega : i < a.weights.size)]
        · rw [ite_eq_right lt,Array.getElem_append_right (by omega : a.weights.size ≤ i)]
          simp [ha,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (by omega : i-8192 < b.size)]
  · rfl
@[noinline] def runPlan (t : Template) (a : Chunk) (b : Array FE2) (x y : Chunk) :=
  let u := stripValues y (strips t.patterns 15847)
  let v := stripValues y (strips t.patterns 16300)
  t.encoded.map (runPattern a (pairTable (basisTable a b)) x u v)
@[inline] def rowWords (key : Nat) (a b c d e f : UInt64) (total : FE2) : FixedRow :=
  ⟨key,⟨⟨a⟩,⟨b⟩⟩,⟨⟨c⟩,⟨d⟩⟩,⟨⟨e⟩,⟨f⟩⟩,total⟩
@[noinline] def finishWords (x : Chunk) (g : FE2) (key : Nat)
    (a b c d e f : UInt64) (total : FE2) :=
  flushRow x g (rowWords key a b c d e f total)
def sumGroups (x : @& Chunk) (y : @& (Nat → FE2)) (g : @& FE2) (ps : @& Array FE2)
    (gs : @& Array Group) (stop : USize) (hs : stop.toNat = gs.size)
    (hb : gs.size < 4294967296) (i : USize) (key : Nat)
    (a b c d e f : UInt64) (total : FE2) : FE2 :=
  if h : i < stop then
    have hi : i.toNat < gs.size := hs ▸ (show i.toNat < stop.toNat from h)
    let z := gs.uget i hi
    let w := m2B (y z.y) (ps.getD z.pat 0)
    let same := key == z.x
    let t := if same then total else finishWords x g key a b c d e f total
    let a := if same then a else 0
    let b := if same then b else 0
    let c := if same then c else 0
    let d := if same then d else 0
    let e := if same then e else 0
    let f := if same then f else 0
    let a := if z.o = 0 then a ^^^ w.re.val else a
    let b := if z.o = 0 then b ^^^ w.im.val else b
    let c := if z.o = 1 then c ^^^ w.re.val else c
    let d := if z.o = 1 then d ^^^ w.im.val else d
    let e := if z.o = 0 ∨ z.o = 1 then e else e ^^^ w.re.val
    let f := if z.o = 0 ∨ z.o = 1 then f else f ^^^ w.im.val
    sumGroups x y g ps gs stop hs hb (i+1) z.x a b c d e f t
  else finishWords x g key a b c d e f total
termination_by gs.size - i.toNat
decreasing_by rw [usize_toNat_add_one i (by omega)]; omega
theorem sumGroups_eq (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2)
    (gs : Array Group) (stop : USize) (hs : stop.toNat = gs.size)
    (hb : gs.size < 4294967296) (i : USize) (key : Nat)
    (a b c d e f : UInt64) (total : FE2) :
    sumGroups x y g ps gs stop hs hb i key a b c d e f total =
      flushRow x g ((gs.toList.drop i.toNat).foldl (extendRow x y g ps)
        (rowWords key a b c d e f total)) := by
  rw [sumGroups]
  split
  · next h =>
      have hi : i.toNat < gs.size := hs ▸ (show i.toNat < stop.toNat from h)
      have hl : i.toNat < gs.toList.length := by simpa
      have inc := usize_toNat_add_one i (by omega)
      rw [List.drop_eq_getElem_cons hl,List.foldl_cons,Array.getElem_toList]
      rw [sumGroups_eq,inc]
      simp only [Array.uget,beq_iff_eq,extendRow,addTerm,rowWords]
      by_cases hk : key = gs[i.toNat].x
      · subst key
        simp only [↓reduceIte]
        split_ifs <;> first | rfl | omega
      · simp only [hk,↓reduceIte,emptyRow]
        split_ifs <;> first | rfl | omega
  · next h =>
      have hi : stop.toNat ≤ i.toNat := le_of_not_gt h
      rw [List.drop_eq_nil_of_le (by simpa [← hs] using hi : gs.toList.length ≤ i.toNat)]
      rfl
termination_by gs.size - i.toNat
decreasing_by omega
def grouped (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (gs : Array Group) :=
  if small : gs.size < 1073741824 then
    have h : gs.size < 4294967296 := by omega
    sumGroups x y g ps gs (USize.ofNat gs.size) (usize_toNat_ofNat_lt _ h) h 0 0 0 0 0 0 0 0 0
  else flushRow x g (gs.foldl (extendRow x y g ps) (emptyRow 0 0))
theorem grouped_eq (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (gs : Array Group) :
    grouped x y g ps gs = flushRow x g (gs.foldl (extendRow x y g ps) (emptyRow 0 0)) := by
  unfold grouped
  split
  · rw [sumGroups_eq,← Array.foldl_toList,USize.toNat_zero,List.drop_zero]
    rfl
  · rfl
@[inline] def tripleValue (x : Chunk) (y : Nat → FE2) (ps : Array FE2) (h : Group) :=
  m2B (x.weights.getD (h.x%x.radix) 0) (m2B (y h.y) (ps.getD h.pat 0))
def runGroups (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (plan : GroupPlan) :=
  let v := plan.2.foldl (fun s h => s + tripleValue x y ps h) 0
  grouped x y g ps plan.1 + m2B (1+g+g*g) v
def charge (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (s : FE2) (h : Group) :=
  s + m2B (multiplier x y g h) (ps.getD h.pat 0)
theorem grouped_charge (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2) (gs : Array Group) :
    grouped x y g ps gs = gs.foldl (charge x y g ps) 0 := by
  rw [grouped_eq,← Array.foldl_toList,flushFold,flushEmpty,← Array.foldl_toList]
  rfl
theorem runGroups_push (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2)
    (u v : Array Group) (a : Group) :
    runGroups x y g ps (u.push a,v) = charge x y g ps (runGroups x y g ps (u,v)) a := by
  simp only [runGroups,grouped_charge,Array.foldl_push,charge]
  ac_rfl
theorem runGroups_triple (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2)
    (u v : Array Group) (a b c : Group) (h : triple a b c) :
    let f := charge x y g ps
    runGroups x y g ps (u,v.push a) = f (f (f (runGroups x y g ps (u,v)) a) b) c := by
  obtain ⟨ha,hb,hc,bx,cx,by',cy,bp,cp⟩ := h
  simp only [runGroups,Array.foldl_push,charge,multiplier,selector,tripleValue,m2B_mul,
    ha,hb,hc,bx,cx,by',cy,bp,cp,↓reduceIte,Nat.one_ne_zero,show (2:Nat) ≠ 0 by decide,
    show (2:Nat) ≠ 1 by decide]
  ring
theorem splitGroups_eq (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2)
    (gs : List Group) (u v : Array Group) :
    runGroups x y g ps (splitGroups gs u v) =
      gs.foldl (charge x y g ps) (runGroups x y g ps (u,v)) := by
  induction gs, u, v using splitGroups.induct with
  | case1 => rfl
  | case2 => simp only [splitGroups,runGroups_push,List.foldl_cons,List.foldl_nil]
  | case3 => simp only [splitGroups,runGroups_push,List.foldl_cons,List.foldl_nil]
  | case4 a b c gs u v h ih =>
    rw [splitGroups,ite_eq_left h,ih,runGroups_triple _ _ _ _ _ _ _ _ _ h]
    rfl
  | case5 a b c gs u v h ih =>
    rw [splitGroups,ite_eq_right h,ih,runGroups_push]
    rfl
theorem runGroups_eq (x : Chunk) (y : Nat → FE2) (g : FE2) (ps : Array FE2)
    (gs : Array Group) :
    runGroups x y g ps (splitGroups gs.toList #[] #[]) = grouped x y g ps gs := by
  rw [splitGroups_eq,grouped_charge,← Array.foldl_toList]
  simp [runGroups,grouped_charge,m2B_mul]
def staticFast (t : Template) (p : List FE2) (g : FE2) (a x : Chunk) (y : Nat → FE2) (b : Array FE2) :=
  let ps := runPlan t a b (chunk (p.take 7)) (chunk ((p.drop 20).take 6))
  runGroups x y g ps t.plan
structure Running where
  h : Group
  inner : FE2
  total : FE2
@[inline] def finishPatches (x : Chunk) (y : Nat → FE2) (g : FE2) (s : Running) :=
  s.total + m2B (multiplier x y g s.h) s.inner
@[inline] def upper (e : EntT) : Group :=
  ⟨e.o,e.x/128,(e.y+e.x/1048576)/64,0⟩
@[inline] def lower (e : EntT) := e.x%128 + 128*((e.y+e.x/1048576)%64)
@[inline] def push (a x : Chunk) (y : Nat → FE2) (g : FE2) (s : Running) (e : EntT) : Running :=
  let z := m2B e.c (a.weights.getD (lower e%a.radix) 0)
  if s.h.o = (upper e).o ∧ s.h.x = (upper e).x ∧ s.h.y = (upper e).y then
    ⟨s.h,s.inner + z,s.total⟩
  else ⟨upper e,z,finishPatches x y g s⟩
theorem finish_push (p : List FE2) (hp : p.length = 41) (g : FE2)
    (s : Running) (e : EntT) :
    finishPatches (chunk (highX p)) (table (highY p)) g
      (push (chunk (low p)) (chunk (highX p)) (table (highY p)) g s e) =
    finishPatches (chunk (highX p)) (table (highY p)) g s +
      selector g e.o * (e.c * eqAtF p (e.x + 2^xVars*e.y)) := by
  let t : Tap := (lower e,e.c)
  have he : e.x + 2^xVars*e.y =
      (combine (upper e) t).x + 2^xVars*(combine (upper e) t).y := by
    change e.x + 1048576*e.y = _ + 1048576*_
    dsimp only [t,combine,upper,lower]
    omega
  rw [he,point p hp _ t]
  unfold push
  dsimp only
  split
  · rename_i h
    simp only [finishPatches,multiplier,h.1,h.2.1,h.2.2,m2B_mul,mul_add,table,t,upper]
    ac_rfl
  · simp only [finishPatches,multiplier,m2B_mul,table,t,upper]
    ac_rfl
theorem fold_push {α : Type} (p : List FE2) (hp : p.length = 41) (g : FE2)
    (s : Running) (es : List α) (f : α → EntT) :
    finishPatches (chunk (highX p)) (table (highY p)) g
      (es.foldl (fun u e => push (chunk (low p)) (chunk (highX p))
        (table (highY p)) g u (f e)) s) =
    finishPatches (chunk (highX p)) (table (highY p)) g s +
      Grid.Compact.coefficient (es.map f) g p := by
  induction es generalizing s with
  | nil => simp [Grid.Compact.coefficient]
  | cons e es ih =>
    rw [List.foldl_cons,ih,finish_push p hp,List.map_cons,add_assoc]
    rfl
def zeroRun : Running := ⟨⟨0,0,0,0⟩,0,0⟩
@[inline] def patchWeight (v : Values) (p : Patch) (a : Chunk) (b : Array FE2) (j : Nat) :=
  let c := v.coeff.getD p.idx 0
  if p.field = 1 ∧ p.base.c.im = 0 then scalarWeight c (a.weights.getD j 0)
  else if p.field = 2 ∧ p.base.c.re = 0 then scalarWeight c (b.getD j 0)
  else if p.field = 0 ∧ p.base.c = 1 then a.weights.getD j 0
  else m2B (materialize v p).c (a.weights.getD j 0)
theorem patchWeight_eq (v : Values) (p : Patch) (a : Chunk) (j : Nat) :
    patchWeight v p a (scaled a) j =
      m2B (materialize v p).c (a.weights.getD j 0) := by
  have get : (scaled a).getD j 0 = m2B basis (a.weights.getD j 0) := by
    rw [scaled_eq,Array.getD_eq_getD_getElem?,Array.getElem?_map,Array.getD_eq_getD_getElem?]
    cases a.weights[j]? <;> simp [m2B_mul]
  have axis (c : FK) : (⟨c,0⟩ : FE2) * basis = ⟨0,c⟩ := by
    simp [basis,FE2.mul_def]
  unfold patchWeight
  dsimp only
  split
  · rename_i h
    simp [h.1,h.2,scalarWeight_eq,m2B_mul,materialize]
  split
  · rename_i h
    rw [scalarWeight_eq,get,m2B_mul,← mul_assoc,axis]
    simp [h.1,h.2,m2B_mul,materialize]
  split
  · rename_i h
    simp [h.1,h.2,m2B_mul,materialize]
  rfl
@[inline] def pushPatch (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) (p : Patch) :=
  let m := p.base.y + if p.field = 0 then v.offsets.getD p.idx 0 else 0
  let i := p.base.x
  let j := relocate m + i/1048576
  let z := patchWeight v p a b ((i%128 + 128*(j%64))%a.radix)
  if s.h.o = p.base.o ∧ s.h.x = i/128 ∧ s.h.y = j/64 then
    Running.mk s.h (s.inner + z) s.total
  else ⟨⟨p.base.o,i/128,j/64,0⟩,z,finishPatches x y g s⟩
theorem pushPatch_eq (v : Values) (a x : Chunk) (y : Nat → FE2) (g : FE2) :
    pushPatch v a (scaled a) x y g =
    fun r p => push a x y g r (materialize v p) := by
  funext r p
  simp only [pushPatch,patchWeight_eq]
  rfl
open Lvm.Loop.Build
def basisProducts (w : List FK) : Nat → List FK
  | 0 => [1]
  | k+1 =>
    let lo := basisProducts w k
    let x := w.getD k 0
    lo ++ lo.map (fun v => fastMul v x)
theorem novel_period (w : List FK) (j r k : Nat) (hk : k ≤ r) :
    novN w (2^r+j) k = novN w j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [novN,novN,ih (by omega),Nat.testBit_two_pow_add_gt (by omega : k < r)]
theorem basisProducts_eq (w : List FK) (k : Nat) :
    basisProducts w k = (List.range (2^k)).map (fun j => novN w j k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [basisProducts,ih,pow_succ,Nat.mul_two,List.range_add,List.map_append,
      List.map_map,List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i hi
      simp [novN,Nat.testBit_lt_two_pow (List.mem_range.mp hi)]
    · apply List.map_congr_left
      intro i hi
      simp only [Function.comp_apply,novN,novel_period w i k k le_rfl,
        Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (List.mem_range.mp hi),fastMul_eq]
      rfl
@[noinline] def firstFrom (w : List FK) : List FK :=
  let z := w.getD 15 0
  (List.range 15).map (fun i => 1 + w.getD i 0) ++
    ((basisProducts w 3).take 7).map (fastMul z)
def firstFast (x : Nat) := kOf x :: firstFrom (nwF (kOf x))
theorem firstFast_eq : firstFast = firstCoeffs := by
  funext x
  simp only [firstFast,firstFrom,basisProducts_eq,← List.map_take,List.take_range,List.map_map]
  rfl
def secondFast (x : Nat) : List FK :=
  let w := nwF (kOf x)
  let lo := basisProducts w 9
  let z := w.getD 9 0
  kOf x :: (lo ++ (lo.take 6).map (fastMul z))
theorem secondFast_eq : secondFast = secondCoeffs := by
  funext x
  simp only [secondFast,basisProducts_eq,← List.map_take,List.take_range,List.map_map]
  rfl
def fastValues (a b : Array Nat) : Values :=
  let pa := (positions Auth.first a).toList
  let pb := (positions Auth.second b).toList
  ⟨(digestWords (a++b) ++ pa.flatMap firstFast ++ pb.flatMap secondFast).toArray,
   (pa.flatMap (routeOffsets 8) ++ pb.flatMap (routeOffsets 7)).toArray⟩
theorem fastValues_eq : fastValues = values := by
  unfold fastValues
  rw [firstFast_eq,secondFast_eq]
  rfl
@[inline] def addPatchTerm (x : Chunk) (y : Nat → FE2) (g : FE2)
    (s : Running) (o i j : Nat) (z : FE2) : Running :=
  if s.h.o = o ∧ s.h.x = i ∧ s.h.y = j then
    ⟨s.h,s.inner + z,s.total⟩
  else ⟨⟨o,i,j,0⟩,z,finishPatches x y g s⟩
theorem addPatchTerm_twice (x : Chunk) (y : Nat → FE2) (g : FE2)
    (s : Running) (o i j : Nat) (z w : FE2) :
    addPatchTerm x y g s o i j (z+w) = addPatchTerm x y g (addPatchTerm x y g s o i j z) o i j w := by
  by_cases h : s.h.o = o ∧ s.h.x = i ∧ s.h.y = j <;> simp [addPatchTerm,h,add_assoc]
@[inline] def runOp (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) : PatchOp → Running
  | .one p => pushPatch v a b x y g s p
  | .two o i j idx lo hi =>
    let w := a.weights.getD (lo%a.radix) 0 + b.getD (hi%a.radix) 0
    addPatchTerm x y g s o i j (scalarWeight (v.coeff.getD idx 0) w)
theorem runOp_pair (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) (p q : Patch) (h : compatible p q) :
    runOp v a b x y g s (.two p.base.o (p.base.x/128) (patchY p/64) p.idx (patchLow p) (patchLow q)) =
    pushPatch v a b x y g (pushPatch v a b x y g s p) q := by
  obtain ⟨hp,im,hq,re,hidx,ho,hx,hy⟩ := h
  unfold patchY at hy
  rw [runOp,scalarWeight_eq,mul_add,addPatchTerm_twice]
  simp only [addPatchTerm,pushPatch,patchWeight,patchLow,patchY,hp,hq,im,re,hidx,ho,hx,hy,
    Nat.one_ne_zero, show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide, and_self, false_and, ↓reduceIte,Nat.add_zero,scalarWeight_eq]
  rfl
theorem packPatches_eq (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) (ps : List Patch) (ops : Array PatchOp) :
    (packPatches ps ops).foldl (runOp v a b x y g) s =
    ps.foldl (pushPatch v a b x y g) (ops.foldl (runOp v a b x y g) s) := by
  induction ps, ops using packPatches.induct with
  | case1 => rfl
  | case2 p ops => simp [packPatches,runOp]
  | case3 p q ps ops h ih =>
      rw [packPatches,ite_eq_left h,ih,Array.foldl_push,runOp_pair _ _ _ _ _ _ _ _ _ h]
      rfl
  | case4 p q ps ops h ih =>
      rw [packPatches,ite_eq_right h,ih,Array.foldl_push]
      rfl
@[inline] def tapWeight (a : Chunk) (b : Array FE2) (t : PatchTap) :=
  a.weights.getD (t.lo%a.radix) 0 + b.getD (t.hi%a.radix) 0
@[inline] def patchProduct (v : Values) (idx : Nat) (w : FE2) :=
  m2UK (v.coeff.getD idx 0).val w
theorem patchProduct_eq (v : Values) (idx : Nat) (w : FE2) :
    (patchProduct v idx w).fin = scalarWeight (v.coeff.getD idx 0) w := by
  rw [patchProduct,fin_m2UK_eq,scalarWeight_eq]
  rfl
def patchLoop (v : @& Values) (a : @& Chunk) (b : @& Array FE2)
    (idx : Nat) (r s l m h k : UInt64) : List PatchTap → FE2
  | [] => ((U6.mk l 0 m h 0 k).add (patchProduct v idx ⟨⟨r⟩,⟨s⟩⟩)).fin
  | t::ts =>
    let w := tapWeight a b t
    if idx = t.idx then
      patchLoop v a b idx (r ^^^ w.re.val) (s ^^^ w.im.val) l m h k ts
    else
      let z := patchProduct v idx ⟨⟨r⟩,⟨s⟩⟩
      patchLoop v a b t.idx w.re.val w.im.val (l ^^^ z.l0) (m ^^^ z.lm)
        (h ^^^ z.h0) (k ^^^ z.hm) ts
def patchSum (v : Values) (a : Chunk) (b : Array FE2) (t : PatchTap) :=
  scalarWeight (v.coeff.getD t.idx 0) (tapWeight a b t)
theorem patchLoop_eq (v : Values) (a : Chunk) (b : Array FE2)
    (idx : Nat) (w : FE2) (l m h k : UInt64) (ts : List PatchTap) :
    patchLoop v a b idx w.re.val w.im.val l m h k ts =
      (U6.mk l 0 m h 0 k).fin + scalarWeight (v.coeff.getD idx 0) w +
        (ts.map (patchSum v a b)).sum := by
  induction ts generalizing idx w l m h k with
  | nil => rw [patchLoop,fin_add,patchProduct_eq,List.map_nil,List.sum_nil,add_zero]
  | cons t ts ih =>
    rw [patchLoop,List.map_cons,List.sum_cons]
    dsimp only
    split
    · next he =>
      subst idx
      rw [← fe2_add_re_val,← fe2_add_im_val,ih,patchSum,scalarWeight_eq,scalarWeight_eq,
        scalarWeight_eq,mul_add,add_assoc,add_assoc,add_assoc]
    · rw [ih]
      let z := patchProduct v idx w
      have hz : U6.mk (l ^^^ z.l0) 0 (m ^^^ z.lm) (h ^^^ z.h0) 0 (k ^^^ z.hm) =
          (U6.mk l 0 m h 0 k).add z := by simp [U6.add,z,patchProduct,m2UK]
      rw [hz,fin_add,show z.fin = _ from patchProduct_eq v idx w,add_assoc]
      rfl
def patchRow (v : Values) (a : Chunk) (b : Array FE2) (t : PatchTap) (ts : List PatchTap) :=
  let w := tapWeight a b t
  patchLoop v a b t.idx w.re.val w.im.val 0 0 0 0 ts
theorem patchRow_eq (v : Values) (a : Chunk) (b : Array FE2) (t : PatchTap) (ts : List PatchTap) :
    patchRow v a b t ts = patchSum v a b t + (ts.map (patchSum v a b)).sum := by
  rw [patchRow]
  rw [patchLoop_eq,show U6.mk 0 0 0 0 0 0 = U6.zero from rfl,fin_zero,zero_add]
  rfl
@[inline] def runBatch (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) : PatchBatch → Running
  | .one p => pushPatch v a b x y g s p
  | .row o i j t ts => addPatchTerm x y g s o i j (patchRow v a b t ts)
theorem prependPatch_eq (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) (op : PatchOp) (bs : List PatchBatch) :
    (prependPatch op bs).foldl (runBatch v a b x y g) s =
      bs.foldl (runBatch v a b x y g) (runOp v a b x y g s op) := by
  cases op with
  | one => rfl
  | two o i j idx lo hi =>
    cases bs with
    | nil => simp [prependPatch,runBatch,patchRow_eq,patchSum,tapWeight,runOp]
    | cons h bs =>
      cases h with
      | one => simp [prependPatch,runBatch,patchRow_eq,patchSum,tapWeight,runOp]
      | row q u n t ts =>
        rw [prependPatch]
        split
        · next h =>
          obtain ⟨rfl,rfl,rfl⟩ := h
          simp only [List.foldl_cons,runBatch,patchRow_eq,List.map_cons,List.sum_cons]
          rw [addPatchTerm_twice]
          rfl
        · simp [runBatch,patchRow_eq,patchSum,tapWeight,runOp]
theorem patchBatches_eq (v : Values) (a : Chunk) (b : Array FE2) (x : Chunk) (y : Nat → FE2)
    (g : FE2) (s : Running) (ps : Array Patch) :
    (patchBatches ps).foldl (runBatch v a b x y g) s =
      (packPatches ps.toList #[]).foldl (runOp v a b x y g) s := by
  rw [patchBatches,← Array.foldl_toList]
  generalize (packPatches ps.toList #[]).toList = ops
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih => rw [List.foldr_cons,prependPatch_eq,ih,List.foldl_cons]
def changesFast (t : Template) (u v : Array Nat) (a x : Chunk) (y : Nat → FE2) (g : FE2) (b : Array FE2) :=
  let vs := fastValues u v
  let s := t.batches.foldl (runBatch vs a b x y g) zeroRun
  finishPatches x y g (extra.foldl (fun r e => push a x y g r (id e)) s)
def sourceY (j : Nat) := if j < 3072 then j else if j < 7168 then j+5120 else j+9216
structure YReader where
  read : Nat → FE2
@[noinline] def cacheY (lo hi : Chunk) : YReader :=
  let f := fun i => m2B (lo.weights.getD (i%lo.radix) 0)
    (hi.weights.getD (i/lo.radix%hi.radix) 0)
  let a := Array.ofFn fun i : Fin 9216 => f (sourceY i.val)
  have size : a.size = 9216 := by simp [a]
  ⟨fun i => if h : i < 3072 then a[i]'(by omega)
    else if h : 8192 ≤ i ∧ i < 12288 then a[i-5120]'(by omega)
    else if h : 16384 ≤ i ∧ i < 18432 then a[i-9216]'(by omega)
    else f i⟩
theorem cacheY_eq (p : List FE2) :
    (cacheY (chunk (p.take 10)) (chunk (p.drop 10))).read = table p := by
  funext i
  have he := eqAtF_append (p.take 10) (p.drop 10) i
  rw [List.take_append_drop] at he
  simp only [cacheY,table]
  split_ifs
  · simp only [Array.getElem_ofFn]
    rw [show sourceY i = i by unfold sourceY; split_ifs <;> omega]
    rw [m2B_mul,chunk_ok,chunk_ok,chunk_ok]
    exact he.symm
  · simp only [Array.getElem_ofFn]
    rw [show sourceY (i-5120) = i by unfold sourceY; split_ifs <;> omega]
    rw [m2B_mul,chunk_ok,chunk_ok,chunk_ok]
    exact he.symm
  · simp only [Array.getElem_ofFn]
    rw [show sourceY (i-9216) = i by unfold sourceY; split_ifs <;> omega]
    rw [m2B_mul,chunk_ok,chunk_ok,chunk_ok]
    exact he.symm
  · rw [m2B_mul,chunk_ok,chunk_ok,chunk_ok]
    exact he.symm
@[noinline] def chunkFactors (n : Nat) (c : Chunk) : Array GatherFactor :=
  prepareGather n (fun i => c.weights.getD i 0)
def chunk13 (p : List FE2) : Chunk :=
  if p.length = 13 then
    let a := chunkFactors 128 (chunk (p.take 7))
    let b := chunkFactors 64 (chunk (p.drop 7))
    ⟨Array.ofFn fun i : Fin 8192 =>
        (multiplyGatherFactors (a.getD (i.val%128) gf0) (b.getD (i.val/128) gf0)).fin,
      8192⟩
  else chunk p
private theorem kernelSize (p : List FE2) : (eqKernelAF p).size = 2 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    simp only [eqKernelAF, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_append, Array.size_map] at *
    rw [ih]
    simp [pow_succ, mul_two]
private theorem readFactors (n : Nat) (c : Chunk) (i : Nat) (h : i < n) :
    (chunkFactors n c).getD i gf0 = prepareGatherFactor (c.weights.getD i 0) := by
  simp [chunkFactors,prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,h]
theorem chunk13_eq (p : List FE2) : chunk13 p = chunk p := by
  unfold chunk13
  split
  · rename_i hp
    dsimp only [chunk]
    rw [hp]
    apply congrArg (fun a => Chunk.mk a 8192)
    apply Array.ext
    · rw [Array.size_ofFn, eqKernelAFB_eq, kernelSize, hp]
      rfl
    intro i hi hj
    rw [Array.size_ofFn] at hi
    have hu : i%128 < 128 := Nat.mod_lt _ (by decide)
    have hv : i/128 < 64 := by omega
    have hr : (eqKernelAFB p)[i] = (eqKernelAFB p).getD i 0 := by
      simp [Array.getD_eq_getD_getElem?,hj]
    rw [Array.getElem_ofFn,hr,readFactors _ _ _ hu,readFactors _ _ _ hv,
      multiplyGatherFactors_eq,fin_m2U_eq]
    have he := eqAtF_append (p.take 7) (p.drop 7) i
    rw [List.take_append_drop,show (p.take 7).length = 7 by simp [hp]] at he
    simp only [eqKernelAFB_eq,eqKernelAF_getD,
      List.length_take,List.length_drop,hp]
    norm_num
    rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left hi, he]
    rw [← show 2 ^ (p.take 7).length = 128 by simp [hp], ← eqAtF_mod,show (p.take 7).length = 7 by simp [hp]]
  · rfl
def evaluate (t : Template) : Capture.Matrix := fun u v g p =>
  if p.length = 41 then
    let a := chunk13 (low p)
    let x := chunk13 (highX p)
    let y := (cacheY (chunk ((highY p).take 10)) (chunk ((highY p).drop 10))).read
    let b := scaled a
    staticFast t p g a x y b + changesFast t u v a x y g b
  else changeEval (entries76 t u v) g p
theorem pattern_eq (p : List FE2) (ts : Array Tap) :
    pattern (chunk (low p)) ts =
      (ts.toList.map fun t => t.2 * table (low p) t.1).sum := by
  rw [pattern,← Array.foldl_toList]
  generalize ts.toList = xs
  suffices ∀ s : FE2, xs.foldl (fun s t =>
      let k := (chunk (low p)).weights.getD (t.1%(chunk (low p)).radix) 0
      s + if t.2 == 1 then k else m2B t.2 k) s =
        s + (xs.map fun t => t.2 * table (low p) t.1).sum by simpa using this 0
  induction xs with
  | nil => simp
  | cons t xs ih =>
    intro s
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
    by_cases q : t.2 = 1 <;> simp [q,table,m2B_mul]
theorem group_eq (p : List FE2) (hp : p.length = 41) (g : FE2) (h : Group)
    (ts : Array Tap) :
    m2B (multiplier (chunk (highX p)) (table (highY p)) g h)
      (pattern (chunk (low p)) ts) = Grid.Compact.coefficient (ts.toList.map (combine h)) g p := by
  rw [pattern_eq,m2B_mul]
  have hw : multiplier (chunk (highX p)) (table (highY p)) g h =
      selector g h.o * (table (highX p) h.x * table (highY p) h.y) := by
    simp only [multiplier,table,m2B_mul]
  rw [hw]
  generalize ts.toList = xs
  induction xs with
  | nil => simp [Grid.Compact.coefficient]
  | cons t xs ih =>
    rw [List.map_cons,List.sum_cons,mul_add,ih,List.map_cons]
    unfold Grid.Compact.coefficient
    rw [List.foldr_cons,point p hp h t]
    apply congrArg (· + _)
    change _ = selector g h.o * (t.2 * _)
    ac_rfl
theorem append (es fs : List EntT) (g : FE2) (p : List FE2) :
    Grid.Compact.coefficient (es++fs) g p =
      Grid.Compact.coefficient es g p + Grid.Compact.coefficient fs g p := by
  induction es with
  | nil => simp [Grid.Compact.coefficient]
  | cons e es ih =>
    simp only [Grid.Compact.coefficient,List.cons_append,List.foldr_cons] at ih ⊢
    rw [ih,add_assoc]
theorem stripValue_eq (p : List FE2) (hp : p.length = 41) (ts : List Tap) (i : Nat) (hi : i < 128) :
    (List.map (fun t : Tap => t.2 * table (low p) t.1) (atX i ts)).sum =
      eqAtF (p.take 7) i * stripValue (chunk ((p.drop 20).take 6)) ts := by
  induction ts with
  | nil => simp [atX,stripValue]
  | cons t ts ih =>
    have e := eqAtF_append (p.take 7) ((p.drop 20).take 6) (i+128*t.1)
    have h : (p.take 7).length = 7 := by simp [hp]
    rw [h,show (i+128*t.1)/2^7=t.1 by omega,eqAtF_mod (p.take 7),h,
      show (i+128*t.1)%2^7=i by omega] at e
    rw [show atX i (t::ts) = (i+128*t.1,t.2)::atX i ts from rfl,
      List.map_cons,List.sum_cons,ih,stripValue,m2B_mul,chunk_ok,mul_add]
    simp only [table,chunk_ok,low,e]
    ring
theorem addStrips_eq (p : List FE2) (hp : p.length = 41) (s : Strips) (i : Nat)
    (hi : i+2 < 128) :
    addStrips (chunk (p.take 7)) i (stripValues (chunk ((p.drop 20).take 6)) s) =
      (List.map (fun t : Tap => t.2 * table (low p) t.1) (expandStrips s i)).sum := by
  simp only [addStrips,stripValues,expandStrips,List.map_append,List.sum_append,
    stripValue_eq p hp _ i (by omega),stripValue_eq p hp _ (i+1) (by omega),
    stripValue_eq p hp _ (i+2) hi,m2B_mul,chunk_ok]
theorem runPattern_eq (p : List FE2) (hp : p.length = 41) (u v : Strips) :
    let a := chunk (low p)
    let y := chunk ((p.drop 20).take 6)
    (runPattern a (pairTable (tapTable a (scaled a))) (chunk (p.take 7))
      (stripValues y u) (stripValues y v)) ∘ planPattern u v = pattern a := by
  dsimp only
  funext ts
  have hr : (chunk (low p)).radix = 8192 := by simp [chunk,low,hp]
  have plain := congrFun (scanCodes_eq _ hr) ts
  simp only [Function.comp_apply,planPattern]
  split
  · next h =>
      split
      · next he => rw [runPattern,pattern_eq,he]; exact addStrips_eq p hp u _ h.2
      · split
        · next he => rw [runPattern,pattern_eq,he]; exact addStrips_eq p hp v _ h.2
        · rw [runPattern,scanFast_eq]; exact plain
  · rw [runPattern,scanFast_eq]; exact plain
theorem static_eq (t : Template) (g : FE2) (p : List FE2) (hp : p.length = 41) :
    staticFast t p g (chunk (low p)) (chunk (highX p)) (table (highY p)) (scaled (chunk (low p))) =
      Grid.Compact.coefficient (constantRows t) g p := by
    unfold staticFast runPlan constantRows
    have lookup (i : Nat) : (t.patterns.map (pattern (chunk (low p)))).getD i 0 =
        pattern (chunk (low p)) (t.patterns.getD i #[]) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map,Array.getD_eq_getD_getElem?]
      cases t.patterns[i]? <;> rfl
    dsimp only
    rw [basisTable_eq,t.plan_eq,runGroups_eq,grouped_eq,t.encoded_eq,scanPlan,Array.map_map,runPattern_eq p hp,← Array.foldl_toList,flushFold,flushEmpty]
    simp only [lookup,group_eq p hp]
    generalize t.groups.toList = hs
    suffices ∀ s : FE2, hs.foldl (fun sum h =>
      sum + Grid.Compact.coefficient ((t.patterns.getD h.pat #[]).toList.map (combine h)) g p) s =
      s + Grid.Compact.coefficient (hs.flatMap fun h =>
        (t.patterns.getD h.pat #[]).toList.map (combine h)) g p by simpa using this 0
    induction hs with
    | nil => simp [Grid.Compact.coefficient]
    | cons h hs ih =>
      intro s
      rw [List.foldl_cons,ih,List.flatMap_cons,append,add_assoc]
theorem changes_eq (t : Template) (u v : Array Nat) (g : FE2)
    (p : List FE2) (hp : p.length = 41) :
    changesFast t u v (chunk (low p)) (chunk (highX p)) (table (highY p)) g (scaled (chunk (low p))) =
      Grid.Compact.coefficient (variableRows t u v) g p := by
  unfold changesFast variableRows
  rw [fastValues_eq]
  dsimp only
  rw [t.batches_eq,patchBatches_eq,packPatches_eq]
  simp only [Array.foldl_empty]
  rw [pushPatch_eq]
  rw [fold_push p hp g _ extra id,fold_push p hp g,append]
  simp [finishPatches,zeroRun,m2B_mul]
theorem evaluate_ok (t : Template) (a b : Array Nat) :
    Grid.Compact.CoefficientOk (entries76 t a b) (evaluate t a b) := by
  intro g x y
  rw [evaluate]
  split
  · rename_i hp
    dsimp only
    simp only [chunk13_eq]
    rw [cacheY_eq,static_eq _ _ _ hp,changes_eq _ _ _ _ _ hp,← append]
    exact Grid.Compact.coefficient_ok _ _ _ _
  · rw [changeEval_eq]
    exact Grid.Compact.coefficient_ok _ _ _ _
end Trial.Entry.DynamicMatrix
