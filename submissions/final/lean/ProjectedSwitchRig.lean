import ProjectedSwitchMath
import ProjectedFrontRaw
import ProjectedSwitchLines
import ProjectedRecodeData

-- ProjectedSwitchSlots.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
open Physical.Machine
open Lvm6.ProjectedFront.Tape
open Lvm6.ProjectedParser (Parsed Event limb64)
open Lvm.FS (chalOf)
open ProjectedRun (expand direct)
open ProjectedLedger (Stage)
abbrev Index:=Fin 4
variable {p m:ℕ} {M:Mem}
def slot (f:Terms p m) (i:Index) :=
  FE2.toE2 (![f.x₀,f.x₁,f.x₂,f.x] i)
theorem slot_eq (es:List Event) (p m:ℕ) (i:Index) :
    slot (Terms.fields es p m) i = FE2.toE2 (direct (foldDigest es i.val)):=by
  fin_cases i <;> rfl
theorem limb_word (d:Digest) (i:Fin 3) :
    toWord (limb64 d i.val)=Channels.raw ((chalOf d).limb i):=by
  rw [ProjectedTerminalWire.limb_eq]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord]
  · rfl
  · exact (Lvm.FK.ofBF64 ((chalOf d).limb i)).val.toBitVec.isLt
theorem pair_cast (x y:LeanVM.Parameters.K) :
    cast (ProjectedPack.pair x y) =
      Physical.join (Machine.scalar (Channels.raw x)) (Machine.scalar (Channels.raw y)):=by
  rw [cast_eq,Channels.raw_eq,Channels.raw_eq]
  change Physical.join (ProjectedOuterRecovery.Lanes.whole (ProjectedPack.limb _ 0))
    (ProjectedOuterRecovery.Lanes.whole (ProjectedPack.limb _ 1))=_
  simp [ProjectedPack.limb]
theorem slot_word (d:Digest) (i:Index) :
    Physical.join (scalar (toWord (limb64 d (rawStart i))))
      (scalar (toWord (limb64 d (rawStart i+1)))) =
      cast (FE2.toE2 (direct d)):=by
  rw [rawStart,ProjectedRun.direct_eq,
      show toWord (limb64 d 1)=_ from limb_word d 1,
      show toWord (limb64 d (1+1))=_ from limb_word d 2]
  exact (pair_cast _ _).symm
def Loaded (a:ProjectedLedger.Stage) (f:Terms p m) (M:Mem) :=
  ∀ i:Index,readPair M (rawAddr a i)=cast (slot f i)
theorem from_slots (a:ProjectedLedger.Stage) (q:Parsed) (h:RawSlots q a M) (i:Index) :
    readPair M (rawAddr a i) =
      cast (FE2.toE2 (direct (rawDigest q a i))):=by
  rw [readPair,(h i).1,(h i).2,slot_word]
theorem loaded_outer {q:Parsed} (h:RawSlots q .outer M) :
    Loaded .outer (Terms.outer q) M:=by
  intro i
  rw [from_slots _ _ h,Terms.outer,slot_eq]
  rfl
theorem loaded_middle {q:Parsed} (h:RawSlots q .middle M) :
    Loaded .middle (Terms.middle q) M:=by
  intro i
  rw [from_slots _ _ h,Terms.middle,slot_eq]
  rfl
end
end ProjectedRow.Fold
end

-- ProjectedSwitchFeed.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 1000
attribute [local irreducible] Fintype.card Finset.univ
open Physical.Machine
abbrev Side:=SuffixCheckBridge.Matrix.X.Stage
variable {M:Mem} {j:Side}
open Channels
attribute [local irreducible] scalar raw
def home (s:Fin 64):Option ℕ :=
  if s.val < 13 then some s.val
  else if 22≤s.val∧s.val < 32 then some (s.val-9)
  else if s.val=32 then some 23 else none
def link:Side→Fin 32→Option ℕ
  | .middle,i => some i.val
  | .first,i =>
    let k:=finProdFinEquiv.symm (show Fin (16*2) from i)
    home (ProjectedPack.slot k.1 k.2)
def item (W:ℕ→Word):Option ℕ→Word
  | none => 0
  | some i => W i
theorem link_lt (j:Side) (i:Fin 32) {n:ℕ} (h:link j i=some n) :
    n < Rhs.sourceWidth j:=by
  cases j with
  | middle => rw [link] at h; rw [← Option.some.inj h]; exact i.isLt
  | first =>
    simp only [link,home] at h
    change n < 24
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega
def Image (j:Side) (W:ℕ→Word) (v:Fin 16→E2):Prop :=
  ∀ i:Fin 16,Physical.join (scalar (item W (link j (finProdFinEquiv (i,(0:Fin 2))))))
    (scalar (item W (link j (finProdFinEquiv (i,(1:Fin 2))))))=cast (v i)
theorem home_value (s:Fin 64) (Y:ProjectedPack.WireWord)
    (i:ProjectedSwitch.Site) {w:ProjectedPack.Wire} (h:Y i=some w) :
    scalar (item (bigCache Y i) (home s))=scalar (raw (w.row s)):=by
  by_cases h₀:s.val < 13
  · rw [home,ite_eq_left h₀,item,bigCache,dite_eq_left (by omega),h]
    apply congrArg scalar
    apply congrArg raw
    rw [ProjectedPack.Wire.payload_row]
    exact congrArg w.row (Fin.ext (ite_eq_left h₀))
  rw [home,ite_eq_right h₀]
  by_cases h₁:22≤s.val∧s.val < 32
  · rw [ite_eq_left h₁,item,bigCache,dite_eq_left (by omega),h]
    apply congrArg scalar
    apply congrArg raw
    rw [ProjectedPack.Wire.payload_row]
    apply congrArg w.row
    apply Fin.ext
    dsimp only; split <;> omega
  rw [ite_eq_right h₁]
  by_cases h₂:s.val=32
  · rw [ite_eq_left h₂,item,bigCache,dite_eq_left (show 23 < 24 by decide),h]
    apply congrArg scalar
    apply congrArg raw
    rw [ProjectedPack.Wire.payload_row]
    exact congrArg w.row (Fin.ext (show 32=s.val from h₂.symm))
  rw [ite_eq_right h₂,item,ProjectedPack.Wire.row,dite_eq_right h₀,dite_eq_right h₁,ite_eq_right h₂,
    raw_eq,scalar_zero,map_zero]
theorem image_outer (Y:ProjectedPack.WireWord) (i:ProjectedSwitch.Site)
    (hi:i∈ProjectedPack.sites Y) :
    Image .first (bigCache Y i) (fun k => ProjectedPack.received Y k i):=by
  have hh:(Y i).isSome:=(Finset.mem_filter.mp hi).2
  obtain ⟨w,h⟩:=Option.isSome_iff_exists.mp hh
  intro k
  simp only [link,Equiv.symm_apply_apply,home_value _ _ i h,
    ProjectedPack.received,ProjectedPack.partialWord,h,Option.map_some,Option.getD_some]
  exact (pair_cast (w.row (ProjectedPack.slot k 0)) (w.row (ProjectedPack.slot k 1))).symm
theorem image_middle (Y:ProjectedSwitch.Word) (i:ProjectedSwitch.Last.Index) :
    Image .middle (midCache Y i) (fun k => Y k i):=by
  intro k
  have step (l:Fin 2) :
      scalar (item (midCache Y i) (link .middle (finProdFinEquiv (k,l)))) =
        ProjectedOuterRecovery.Lanes.whole (ProjectedSwitch.coords (Y k i) l):=by
    rw [link,item,midCache,dite_eq_left (Fin.isLt _)]
    simp only [Fin.eta,Equiv.symm_apply_apply,raw_eq]
  rw [step,step,cast_eq]
end
end ProjectedRow.Fold
end

-- ProjectedSwitchGrow.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
open Physical.Machine
open ProjectedFront.Tape (rawAddr rawBase)
abbrev Step:=ProjectedLedger.Stage
abbrev Grid (b:ℕ):=Fin b→Fin b→Option Index × Option Index
variable {j:Step} {b p m d n:ℕ} {f:Terms p m} {M N:Mem}
def peek (j:Step):Option Index→ℕ
  | none => 32
  | some i => rawAddr j i
def see (f:Terms p m):Option Index→E2
  | none => 0
  | some i => slot f i
def matrix (f:Terms p m) (g:Grid b) (i k:Fin b) :=
  see f (g i k).1 + see f (g i k).2
theorem far (j:Step) (i:Index):256≤rawAddr j i:=by
  unfold rawAddr;cases j <;> simp only [rawBase] <;> omega
theorem peek_arg (j:Step) (i:Option Index) (h:36≤d) :
    arg d (peek j i):=by
  cases i with
  | none => simp only [arg,peek];omega
  | some k => have:=far j k; simp only [peek,arg];omega
theorem peek_read (j:Step) (h:Loaded j f M) (h0:readPair M 32=0)
    (i:Option Index):readPair M (peek j i)=cast (see f i):=by
  cases i
  · rw [peek,see,h0,map_zero]
  · exact h _
structure Config (j:Step) (f:Terms p m) (u:ℕ) (x:Fin b→E2) (M:Mem):Prop where
  inv:Inv M
  ok:Loaded j f M
  zero:readPair M 32=0
  prior:table u (cast ∘ x) M
def build (j:Step) (g:Grid b) (u:ℕ) (i:Fin (b*2)):Line b :=
  let v:=finProdFinEquiv.symm i
  if v.2=0 then .copy (u+2*v.1.val) else
    .sum fun k => ⟨peek j (g k v.1).1,peek j (g k v.1).2,u+2*k.val⟩
variable {u:ℕ} {x:Fin b→E2}
theorem build_legal (j:Step) (g:Grid b) (hu:36≤u) (hd:u+2*b≤d)
    (i:Fin (b*2)):(build j g u i).legal d:=by
  have small (k:Fin b):arg d (u+2*k.val):=by unfold arg;omega
  simp only [build]
  split
  · exact small _
  · exact fun k => ⟨peek_arg j _ (by omega),peek_arg j _ (by omega),small k⟩
theorem build_eq (g:Grid b) (h:Config j f u x M) (i:Fin (b*2)) :
    (build j g u i).eval M=cast (back (matrix f g) x i):=by
  simp only [build,back]
  split
  · exact h.prior _
  · have he:=h.prior
    unfold table at he
    simp only [Line.eval,Product.eval,peek_read j h.ok h.zero,he,Function.comp_apply,
      adj,map_sum,matrix,map_add,map_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
def grow (j:Step) (g:Grid b) (u d:ℕ) :=
  series d (b*2) (build j g u)
theorem grow_eq (g:Grid b) (hu:36≤u) (hd:u+2*b≤d) (hd':d+4*b≤256)
    (h:Config j f u x M) :
    Config j f d (back (matrix f g) x) (runPrims (grow j g u d) M):=by
  have ⟨hi,hk,he⟩:=series_spec _ (build_legal j g hu hd) (by omega) (by omega) h.inv h.zero
  refine ⟨hi,?_,(hk.read (i:=32) (by unfold arg;omega)).trans h.zero,?_⟩
  · intro i
    have ht:=far j i
    exact (hk.read (i:=rawAddr j i) (by unfold arg;omega)).trans (h.ok i)
  · intro i
    exact (he i).trans (build_eq g h i)
end
end ProjectedRow.Fold
end

-- ProjectedSwitchGrids.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
open Physical.Machine
open ProjectedFront.Tape (rawAddr)
variable {p m:ℕ} {f:Terms p m} {M:Mem} {j:Step}
def diagonal {b : ℕ} (a : Index) : Grid b := fun i k =>
  (if i=k then some a else none,none)
def gridA:Grid 8:=diagonal 0
def gridB:Grid 4:=diagonal 1
def gridC:Grid 2:=diagonal 2
theorem diagonal_eq (f:Terms p m) (a:Index) (b:ℕ) :
    matrix f (diagonal a) = Puncture.diag b (slot f a) := by
  funext i k
  simp only [matrix,diagonal,Puncture.diag]
  split <;> simp [see]
theorem gridA_eq (f:Terms p m):matrix f gridA=A f:=diagonal_eq f 0 8
theorem gridB_eq (f:Terms p m):matrix f gridB=B f:=diagonal_eq f 1 4
theorem gridC_eq (f:Terms p m):matrix f gridC=C f:=diagonal_eq f 2 2
def initCode (j:Step):List Prim :=
  [.const 32 0,.const 33 0,.const 36 1,.const 37 0] ++ pairAdd 38 (rawAddr j 3) 32
theorem init_spec (h:Inv M) (ht:Loaded j f M) :
    Config j f 36 (last f) (runPrims (initCode j) M):=by
  let ts:List Prim:=[.const 32 0,.const 33 0,.const 36 1,.const 37 0]
  let N:=runPrims ts M
  have ih:Inv N:=inv_runPrims (by decide +kernel) h
  have hm:256≤M.size:=h.1
  have hn:256≤N.size:=ih.1
  have keep (i:ℕ) (hi:256≤ i):rd N i=rd M i:=by
    apply rd_runPrims_of_not_writes; simp [ts,Prim.dst];omega
  have hk (i:Index):readPair N (rawAddr j i)=readPair M (rawAddr j i):=by
    rw [readPair,readPair,keep _ (far j i),keep _ (by have:=far j i;omega)]
  have hz:readPair N 32=0:=by
    simp (disch:=((try simp only [size_set]);omega)) only [N,ts,readPair,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,scalar_zero,Physical.join,map_zero,mul_zero,add_zero]
  have hu:readPair N 36=1:=by
    simp (disch:=((try simp only [size_set]);omega)) only [N,ts,readPair,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,scalar_zero,scalar_one,
      Physical.join,map_one,map_zero,mul_zero,add_zero]
  let R:=runPrims (pairAdd 38 (rawAddr j 3) 32) N
  have saved (i:ℕ) (hi:i+1 < 38∨256≤ i):readPair R i=readPair N i:=by
    unfold R
    simp (disch:=omega) only [readPair,pairAdd_keep]
  rw [initCode,runPrims_append]
  change Config _ _ _ _ R
  refine ⟨inv_runPrims (pairAdd_wf (by decide)) ih,?_,(saved 32 (by decide)).trans hz,?_⟩
  · intro i
    rw [saved _ (.inr (far j i)),hk,ht i]
  · intro i
    fin_cases i
    · change readPair R 36=cast 1
      rw [saved _ (by decide),hu,map_one]
    · change readPair R 38=cast (FE2.toE2 f.x)
      have ha:=far j 3
      unfold R
      rw [pairAdd_spec (by omega) (by omega) (by decide),hk,hz,add_zero,ht 3]
      rfl
def prepareWeights (j:Step):=initCode j ++ grow j gridC 36 40 ++
    grow j gridB 40 48 ++ grow j gridA 48 64
theorem prepareWeights_spec (h:Inv M) (ht:Loaded j f M) :
    Config j f 64 (coeff f) (runPrims (prepareWeights j) M):=by
  have h₀:=init_spec h ht
  have h₁:=grow_eq gridC (d:=40) (by decide:36≤36) (by decide) (by decide) h₀
  have h₂:=grow_eq gridB (d:=48) (by decide:36≤40) (by decide) (by decide) h₁
  have h₃:=grow_eq gridA (d:=64) (by decide:36≤48) (by decide) (by decide) h₂
  rw [gridA_eq,gridB_eq,gridC_eq] at h₃
  simp only [prepareWeights,runPrims_append]
  exact h₃
private theorem roll_frame {n:ℕ} (v:Fin n→Product) (M:Mem) {k:ℕ} (hk:256≤k) :
    rd (runPrims (roll n v) M) k=rd M k:=by
  induction n with
  | zero =>
    apply rd_runPrims_of_not_writes
    simp only [roll,clear,List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl) <;> simp only [Prim.dst] <;> omega
  | succ n ih =>
    rw [roll,Product.code,runPrims_append,runPrims_append,runPrims_append,
      pairAdd_keep (by omega),mulPair_keep (by omega) (by omega) (by omega),
      pairAdd_keep (by omega)]
    exact ih _
private theorem series_frame {n b d:ℕ} (v:Fin n→Line b) (M:Mem) {k:ℕ} (hk:256≤k) (hd:d+2*n≤256) :
    rd (runPrims (series d n v) M) k=rd M k:=by
  induction n with
  | zero => rw [series,runPrims_nil]
  | succ n ih =>
    rw [series,runPrims_append]
    cases v (Fin.last n) with
    | copy i => rw [Line.code,pairAdd_keep (by omega)]; exact ih _ (by omega)
    | sum z =>
      rw [Line.code,runPrims_append,pairAdd_keep (by omega),roll_frame _ _ hk]
      exact ih _ (by omega)
theorem prepare_keep (j:Step) (M:Mem) (k:ℕ) (hk:256≤k) :
    rd (runPrims (prepareWeights j) M) k=rd M k:=by
  simp only [prepareWeights,grow,runPrims_append]
  rw [series_frame _ _ hk (by decide),series_frame _ _ hk (by decide),
    series_frame _ _ hk (by decide),initCode,runPrims_append,pairAdd_keep (by omega)]
  apply rd_runPrims_of_not_writes
  simp [Prim.dst]
  omega
end
end ProjectedRow.Fold
end

-- ProjectedSwitchRig.lean
section
namespace ProjectedRow.Fold
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6
open ProjectedSwitch (First Second)
open Lvm (FE2)
open ProjectedMatrix ProjectedMatrix.Puncture
open LeanVM.Parameters (E2)
open ProjectedRun (Terms)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
open Delivery Recode
open Lvm6.Hybrid
open ProjectedRow.Collect (length)
open ProjectedOuterRecovery
open ProjectedRow.Channels
def step:Side→Step | .first => .outer | .middle => .middle
def cacheBase:Side→ℕ | .first => bigMap.c | .middle => midMap.c
def fetchCell (k:ℕ):Option ℕ→Dense.Op
  | none => .block [.const (96+k) 0]
  | some i => .block [.const 132 (toWord i),.op .add 132 130 132] ;; .load (96+k) 132
def fetch (j:Side) (k:ℕ):Dense.Op :=
  if h:k < 32 then fetchCell k (link j ⟨k,h⟩) else .block []
def inner:Fin 16→Product:=fun i => ⟨64+2*i.val,32,96+2*i.val⟩
def combine:=roll 16 inner ++ pairAdd 144 24 32
def separate:Side→Dense.Op
  | .first => .block (Lut.limb 148 144 ++ Lut.limb 150 145)
  | .middle => .block (pairAdd 148 144 32)
def save (j:Side) (l:ℕ):Dense.Op :=
  .block [.const 132 (toWord (foldedAt j l 0)),.op .add 132 131 132] ;;
  .store 132 (148+l)
def bump (j:Side):List Prim:=[.const 132 (toWord (Rhs.sourceWidth j)),
  .op .add 130 130 132,.op .add 131 131 cOne]
def body (j:Side):Dense.Op :=
  each (fetch j) 32 ;; .block combine ;; separate j ;; each (save j) (lanes j) ;; .block (bump j)
def beginAt (j:Side):List Prim :=
  [.const 130 (toWord (cacheBase j)),.const 131 0,.const 133 (toWord (length j))]
def program (j:Side):Dense.Op :=
  .block (prepareWeights (step j)) ;; .block (beginAt j) ;; .repeatK 200 133 (length j) (body j)
abbrev outerPiece:=Recode.outerEntry
abbrev middlePiece:=Recode.middleEntry
def outerLanes (z:First):WordArray .first :=
  fun i => outerPiece (ProjectedSwitch.folded z.two (FE2.toE2 z.terms.x) i)
def middleLanes (z:Second):WordArray .middle :=
  fun i => middlePiece (ProjectedSwitch.Last.folded z.two (FE2.toE2 z.terms.x) i)
end
end ProjectedRow.Fold
end
