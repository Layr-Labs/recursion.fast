import PackedRow
import ProjectedECFFT
import PackedGeometry

-- RowSpecialization.lean
section
namespace ProjectedRow
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {d w:Nat}
def weights (u:Fin w→K) (j:ℕ):=if h:j < w then u ⟨j,h⟩ else 0
def mults (d:ℕ) (s:ℕ→K) (v:Fin w→K) (j:ℕ) :=
  if h:j < w then factors s d (v ⟨j,h⟩) else []
theorem sum_taps (s:ℕ→K) (d:Nat) (v u:Fin w→K) (i:Fin (2^d)) :
    subtotal (weights u) (mults d s v) w i.val =
    ∑ j,u j * transform s d (Pi.single i 1) (v j):=by
  rw [subtotal,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl ?_
  intro j _
  rw [weights,mults,dite_eq_left j.isLt,dite_eq_left j.isLt]
  exact coeff _ _ _ _ _
theorem transform_embed (s:Nat→H) (d:Nat) (m:VectorAt H d) (z:H) :
    transform (fun j => embed (s j)) d (fun i => embed (m i)) (embed z) =
      embed (transform s d m z):=by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [transform,transform,map_add,map_mul,map_div₀,map_add]
    have hf:Inner.Physical.FFT.fold (embed (s d)) (embed z) =
        embed (Inner.Physical.FFT.fold (s d) z):=by
      rw [Inner.Physical.FFT.fold,Inner.Physical.FFT.fold,map_div₀,map_pow,map_add]
    rw [hf]
    exact congrArg₂ (· + ·) (ih (Inner.Physical.FFT.left m) _)
      (congrArg (_ * ·) (ih (Inner.Physical.FFT.right m) _))
def bigShifts (j:ℕ):=embed (shifts16 j)
def bigPoint (j:Index):Fin 25→K:=Fin.cases (embed (point j))
  (fun i => embed (point (((finRotate (2^22))^[i.val+1]) j)))
def bigWeight (ω:Raw) (j:Index):Fin 25→K:=Fin.cases 1
  (fun i => embed (decode ω j i))
theorem transported (j:Index) (l:Fin 65536) :
    transform bigShifts 16 (Pi.single l 1) (embed (point j)) =
      embed (parent.read j (Pi.single l 1)):=by
  rw [value,← transform_embed]
  have he:(fun i => embed ((Pi.single l 1:Fin 65536→H) i))=Pi.single l (1:K):=by
    funext i
    by_cases h:i=l <;> simp [h]
  exact congrArg (fun m => transform bigShifts 16 m (embed (point j))) he.symm
theorem outer_cell (ω:Raw) (j:Index) (l:Fin 65536) :
    subtotal (weights (bigWeight ω j)) (mults 16 bigShifts (bigPoint j)) 25 l.val =
    embed (rows parent.read (decode ω) j (Pi.single l 1)):=by
  rw [sum_taps _ 16 _ _ l,Fin.sum_univ_succ]
  simp only [bigWeight,bigPoint,Fin.cases_zero,Fin.cases_succ,one_mul,transported,
    rows,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_add,
    map_sum,map_mul]
def midPoint (b:Digest) (i:Fin 8):=evaluation (middleSites ((middleBlock val b).1 i))
def midWeight (b:Digest) (i:Fin 8):=middleTaps.weight (middleBlock val b).2.1 i
theorem middle_cell (b:Digest) (l:Fin 4096) :
    subtotal (weights (midWeight b)) (mults 12 (shifts beta 12) (midPoint b)) 8 l.val =
    middleRow parameters.middle val b (Pi.single l 1):=by
  rw [sum_taps _ 12 _ _ l]
  simp only [middleRow,row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl ?_
  intro i _
  exact congrArg (midWeight b i * ·) (parent_value middleSites 12 (by decide)
    (Pi.single l 1) ((middleBlock val b).1 i)).symm
theorem outer_fixed:Fixed outer.ir 60268656 0 1062 :=
  Dense.Op.valid (p:=outer) (by decide +kernel)
theorem kernel_total :
    outer.fuel*84186 + middle.fuel*12096=5089953079008:=by decide +kernel
def outerFeed (s:St) (ω:Raw) (j:Index) :=
  Feed true s 16 25 (weights (bigWeight ω j)) (mults 16 bigShifts (bigPoint j))
def middleFeed (s:St) (b:Digest) :=
  Feed false s 12 8 (weights (midWeight b)) (mults 12 (shifts beta 12) (midPoint b))
theorem outer_row (I:Array Word) (s:St) (ω:Raw) (j:Index) (i:Fin 84186)
    (hi:Inv s.M) (hs:2^34≤s.M.size) (h:outerFeed s ω j)
    (hd:rd s.M 31=toWord (Dense.matrixBase + 32768 * Dense.atRow i)) :
    let N:=(semXIR I outer.ir s).M
    ∀ l:Fin 65536,Dense.eval32 (Dense.lane N (Dense.matrixBase + 32768 * Dense.atRow i) l.val) =
      embed (rows parent.read (decode ω) j (Pi.single l 1)):=by
  have hb:Dense.atRow i < 84192:=by unfold Dense.atRow; split <;> omega
  have hg:=generated I hi (by omega) h (by decide) (by decide) (by decide) hd
    (by unfold stream Dense.matrixBase; omega)
    (by unfold Dense.matrixBase countOut; simp; omega)
    (by unfold Dense.matrixBase countOut; simp; omega)
  intro N l
  exact (hg.value _ l.isLt).trans (outer_cell ω j l)
attribute [local irreducible] semXIR Machine.scalar rd
theorem middle_row (I:Array Word) (s:St) (b:Digest) (dst:ℕ)
    (hi:Inv s.M) (hs:2^34≤s.M.size) (h:middleFeed s b)
    (hd:rd s.M 31=toWord dst) (lo:stream≤dst) (hh:dst + 4096≤2^34) :
    let N:=(semXIR I middle.ir s).M
    ∀ l:Fin 4096,Machine.scalar (rd N (dst+l.val)) =
      middleRow parameters.middle val b (Pi.single l 1):=by
  have hg:=generated I hi (by omega) h (by decide) (by decide) (by decide) hd lo
    (hh.trans hs) (hh.trans (by decide))
  intro N l
  have v:=(hg.value l.val l.isLt).trans (middle_cell b l)
  simpa only [outValue,Bool.false_eq_true,ite_false,N,middle] using v
end
end ProjectedRow
end

-- RowGeometry.lean
section
namespace ProjectedRow
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.OuterSetup.Geometry.EC
open Quad.Tasks.Inner.Physical FFT Lvm6.ProjectedCode.Outer
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
theorem position (j:Index):embed (point j) =
    curve.x (addr 22 j.val • Physical.base):=by
  let _:DecidableEq H:=Classical.typeDecidableEq _
  have hC : ∀ a,a≠0→ onCurve (embed (groundBeta embed cardH)) (curve.x a) (curve.y a):=by
    rw [groundBeta_eq]
    exact curve.curve
  let C:Curve Group (embed (groundBeta embed cardH)):={ curve with curve:=hC }
  have ht:C.tangent:=by
    intro a ha hn
    change curve.x a ^ 2 * curve.x (a+a)=curve.x a ^ 4 + embed (groundBeta embed cardH)
    rw [groundBeta_eq]
    exact tangent a ha hn
  exact ((groundCurve embed cardH).transfer (groundOrder embed cardH) embed C order
    (groundTangent embed cardH) ht (groundX embed cardH).symm
    (Lvm6.ProjectedCode.Outer.site j)
    (by unfold Lvm6.ProjectedCode.Outer.site; omega)
    (by unfold Lvm6.ProjectedCode.Outer.site; omega)).symm
theorem shifts_eq:bigShifts=shifts Physical.beta 16:=by
  funext j
  rw [bigShifts,shifts16,shifts,map_pow,groundBeta_eq]
  rfl
def geo {a:Nat} (sm:Bool) (d:Nat) (s:Nat→K) (v:Fin a→K) (t:St) :=
  ∀ j:Fin a,∀ i,i < d→At sm t (allBase+j.val*d+i) (cell (factors s d (v j)) i)
def outerGeo:=geo true 16 bigShifts (fun j => embed (point j))
def midGeo:=geo false 12 (shifts beta 12) (fun j => evaluation (middleSites j))
theorem outer_table (I:Array Word) (s:St) (hi:Inv s.M) (hs:2^27≤s.M.size) :
    let t:=semXIR I firstGeometry.ir s
    Inv t.M∧outerGeo t ∧ ∀ i,2^27≤ i→ rd t.M i=rd s.M i:=by
  obtain ⟨hv,h,hkeep⟩:=Geo.geometry_spec I true (a:=22) (d:=16) hi hs
    (by decide) (by decide) (by decide)
  refine ⟨hv,?_,hkeep⟩
  intro j i hl
  dsimp only
  rw [shifts_eq,position]
  exact h j.val j.isLt _ hl
theorem middle_table (I:Array Word) (s:St) (hi:Inv s.M) (hs:2^27≤s.M.size) :
    let t:=semXIR I middleGeometry.ir s
    Inv t.M∧midGeo t ∧ ∀ i,2^27≤ i→ rd t.M i=rd s.M i:=by
  obtain ⟨hv,h,hkeep⟩:=Geo.geometry_spec I false (a:=20) (d:=12) hi hs
    (by decide) (by decide) (by decide)
  refine ⟨hv,?_,hkeep⟩
  intro j i hl
  have he:evaluation (middleSites j)=curve.x (addr 20 j.val • Physical.base) :=
    middle_point j
  dsimp only
  rw [he]
  exact h j.val j.isLt _ hl
theorem outer_geo_fixed:Fixed firstGeometry.ir 80778108467 0 635 :=
  Dense.Op.valid (p:=firstGeometry) (by decide +kernel)
theorem middle_geo_fixed:Fixed middleGeometry.ir 30931952209 0 711 :=
  Dense.Op.valid (p:=middleGeometry) (by decide +kernel)
end
end ProjectedRow
end
