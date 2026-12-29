import ProjectedSwitchExec
import ProjectedScalarPair

-- ProjectedSwitchFold.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
abbrev Vec (b:ℕ):=Fin b→FE2
abbrev Mat (b:ℕ):=Fin b→Vec b
variable {p b m n k:ℕ}
def decode (x:Vec b) (i:Fin b):=FE2.toE2 (x i)
def entries (A:Mat b) (i j:Fin b):=FE2.toE2 (A i j)
def elt (i:Fin b) (s:Fin 2):Fin (b*2) :=
  ⟨s.val + 2*i.val,by omega⟩
def sparse (p b:ℕ) (R:Vec (p+4*b)) (x:FE2):Mat b :=
  fun i j => (if h:i.val < 4 then R ⟨p+(i.val*b+j.val),by
    have h':=Nat.mul_le_mul_right b h
    rw [Nat.succ_mul] at h'
    omega⟩ else 0) + if i=j then x else 0
def traceMatrix (t:Vec 3):Mat 2 :=
  ![![t 0,t 1],![t 2,t 0]]
theorem sparse_eq (hb:4≤b) (R:Vec (p+4*b)) (x:FE2) :
    entries (sparse p b R x)=shearP hb (readShear p b (decode R)) (FE2.toE2 x):=by
  funext i j
  simp only [entries,sparse,shearP,readShear,decode,FE2.toE2_add]
  split <;> split <;> rfl
theorem traceMatrix_eq (t:Vec 3) :
    entries (traceMatrix t)=traceP (tripleOrder E2 (decode t)):=by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl
def fold (P:Mat b) (v:Vec (b*2)):Vec b :=
  store fun i => v (elt i 0) + total fun j => P i j * v (elt j 1)
theorem fold_eq (P:Mat b) (v:Vec (b*2)) :
    decode (fold P v)=ProjectedSwitch.projectPoint (entries P) (decode v):=by
  funext i
  simp only [decode,fold,store_id,FE2.toE2_add,total_eq,FE2.fe2_mul_eq]
  rfl
def shear (p b:ℕ) (R:Vec (p+4*b)) (x:FE2) (w:Vec (b*2)):Vec b :=
  let M:=sparse p b R 0
  store fun i => w (elt i 0) + x * (w (elt i 1) +
    total fun j => w (elt j 0) * M j i)
def trace (t:Vec 3) (w:Vec 4):Vec 2 :=
  let M:=traceMatrix t
  store fun i => w (elt i 0) + total fun j => w (elt j 1) * M j i
def column (S:State E2 b k n) (j:Fin k) (i:Fin b):=S.a i j
theorem shear_eq (hb:4≤b) (R:Vec (p+4*b)) (x:FE2)
    (v:Vec (b*2)) (S:State E2 (b*2) k n) (j:Fin k) (g:Fin 2→E2)
    (h:decode v=column S j) :
    decode (shear p b R x v) =
      column (afterShear hb S (readShear p b (decode R)) g (FE2.toE2 x)) j:=by
  funext i
  have hw:=congrFun h
  have hm:=sparse_eq hb R 0
  simp only [shear,store_id,decode,FE2.toE2_add,FE2.fe2_mul_eq,total_eq]
  have hv (a):FE2.toE2 (v a)=S.a a j:=hw a
  have he (a c):FE2.toE2 (sparse p b R 0 a c) =
      shearP hb (readShear p b (decode R)) 0 a c:=congrFun (congrFun hm a) c
  simp only [hv,he]
  rfl
theorem trace_eq (t:Vec 3) (v:Vec 4) (S:State E2 4 k n) (j:Fin k) (g:Fin 4→E2)
    (h:decode v=column S j) :
    decode (trace t v)=column (afterTrace S g (tripleOrder E2 (decode t))) j:=by
  funext i
  simp only [trace,store_id,decode,FE2.toE2_add,FE2.fe2_mul_eq,total_eq]
  have hv (a):FE2.toE2 (v a)=S.a a j:=congrFun h a
  have he (a c):FE2.toE2 (traceMatrix t a c)=traceP (tripleOrder E2 (decode t)) a c :=
    congrFun (congrFun (traceMatrix_eq t) a) c
  simp only [hv,he]
  rfl
def quad (σ:FE2) (g:Vec 2) (x:FE2):=g 0 + x * (g 1 + x * (σ + g 0))
def traceTarget (σ:FE2) (g:Vec 4) (t:Vec 3) :=
  (σ + g 3) + g 0*t 0 + g 1*t 1 + g 2*t 2 + (t 0*t 0 + t 1*t 2)*g 3
theorem quad_eq (σ:FE2) (g:Vec 2) (x:FE2) :
    FE2.toE2 (quad σ g x) =
      evalShear (wireShear (FE2.toE2 σ) (FE2.toE2 (g 0)) (FE2.toE2 (g 1))) (FE2.toE2 x):=by
  simp only [quad,FE2.toE2_add,FE2.fe2_mul_eq]
  rfl
theorem traceTarget_eq (σ:FE2) (g:Vec 4) (t:Vec 3) :
    FE2.toE2 (traceTarget σ g t) =
      traceEval (FE2.toE2 σ,FE2.toE2 (g 0),FE2.toE2 (g 1),FE2.toE2 (g 2),FE2.toE2 (g 3))
        (tripleOrder E2 (decode t)):=by
  simp only [traceTarget,FE2.toE2_add,FE2.fe2_mul_eq]
  rfl
def mle (v:Vec m) (i:Fin (2^m)) :=
  product fun j => if i.val.testBit j.val then v j else 1 - v j
theorem mle_eq (v:Vec m) (i:Fin (2^m)) :
    FE2.toE2 (mle v i)=ProjectedScalar.mleWeight (decode v)
      ((LeanVM.Protocol.Whir.bitsEquiv m).symm i):=by
  simp only [mle,product_eq,ProjectedScalar.mleWeight,LeanVM.Protocol.Whir.bitsEquiv_symm_apply]
  refine prod_congr rfl fun j _ => ?_
  split
  · rfl
  · simp only [decode,FE2.toE2_sub,FE2.toE2_one]
end Lvm6.ProjectedRun
end

-- ProjectedSwitchTerms.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {p m n:ℕ}
namespace PairData
def fields (es : List Event) (j p m : ℕ) : PairData FE2 m :=
  let atE := fun k => es.getD (j+k) ⟨.packing,[],0,default,default,default,[]⟩
  let msg := fun k i => read (atE k).payload i
  let x := fun k => direct (atE k).draw
  { pts := store fun i => expand ((atE 0).extensions.getD (p+i.val) default)
    ae := store fun i => store fun t => msg 1 (2*i.val+t.val)
    ge := store fun i => msg 1 (8+i.val)
    xe := x 1
    βe := x 2
    deltas := store fun i => msg 3 i.val
    extra := store fun i => msg 3 (4+i.val)
    go := store fun i => msg 3 (6+i.val)
    xo := x 3
    βo := x 4 }

theorem decode_even (r : PairData FE2 m) (i : Fin 4) :
    decode (evenPoint r.pts i) = evenPoint (r.map FE2.toE2).pts i := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp only [decode,evenPoint,Fin.cons_zero,Fin.cons_succ] <;> rfl

theorem decode_odd (r : PairData FE2 m) (i : Fin 5) :
    decode (oddPoint r.pts i) = oddPoint (r.map FE2.toE2).pts i := rfl

theorem decode_answer (r : PairData FE2 m) (i : Fin 5) (j : Fin 2) :
    FE2.toE2 (r.oddAnswer i j) = (r.map FE2.toE2).oddAnswer i j := by
  simp only [oddAnswer,saved,map,coord,Function.comp_apply]
  split_ifs <;> simp only [FE2.toE2_add,FE2.fe2_mul_eq]
end PairData

structure Terms (p m : ℕ) where
  parity : Vec p
  early : PairData FE2 (m+2)
  late : PairData FE2 m

namespace Terms
open PairData (evenPoint oddPoint)
def fields (es : List Event) (p m : ℕ) : Terms p m :=
  let head := es.getD 0 ⟨.packing,[],0,default,default,default,[]⟩
  ⟨store (fun i => expand (head.extensions.getD i.val default)),
    PairData.fields es 0 p (m+2), PairData.fields es 5 0 m⟩
def outer (x : Parsed) := fields x.outer.tail 60 16
def middle (x : Parsed) := fields x.middle 0 12
def tape (f : Terms p m) : Vec (p+(5*(m+2)+4)) := Fin.append f.parity f.early.pts
theorem tape_fields (es : List Event) (p m : ℕ) :
    (fields es p m).tape = fun i =>
      expand ((es.getD 0 ⟨.packing,[],0,default,default,default,[]⟩).extensions.getD i.val default) := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [tape,Fin.append_left];rfl
  · rw [tape,Fin.append_right];rfl
theorem parity_tape (f : Terms p m) (i : Fin p) :
    f.tape (i.castAdd (5*(m+2)+4)) = f.parity i := Fin.append_left ..
theorem pts_tape (f : Terms p m) (i : Fin (5*(m+2)+4)) :
    f.tape (i.natAdd p) = f.early.pts i := Fin.append_right ..

def x₀ (f : Terms p m) := f.early.xe
def x₁ (f : Terms p m) := f.early.xo
def x₂ (f : Terms p m) := f.late.xe
def x (f : Terms p m) := f.late.xo
def β (f : Terms p m) := f.late.βo
def g₀ (f : Terms p m) := f.early.ge
def g₁ (f : Terms p m) := f.early.go
def g₂ (f : Terms p m) := f.late.ge
def g₃ (f : Terms p m) := f.late.go
def t₀ (f : Terms p m) : Vec (p+32) := Fin.append f.parity (fun _ => 0)
def t₁ (_f : Terms p m) : Vec 16 := fun _ => 0
def t₂ (f : Terms p m) : Vec 3 := ![f.x₂,0,0]
def point (f : Terms p m) := oddPoint f.late.pts
def pt (f : Terms p m) : Vec (5*m) :=
  fun i => f.point (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
def a (f : Terms p m) := f.late.oddAnswer
def pointTable (f : Terms p m) := oddPoint (decode f.late.pts)
def reply (f : Terms p m) := (f.late.map FE2.toE2).oddAnswer

theorem parity_eq (f : Terms p m) : readParity p 8 (decode f.t₀) = decode f.parity := by
  funext i
  change FE2.toE2 (Fin.append f.parity (fun _ => 0) (i.castAdd 32)) = _
  rw [Fin.append_left];rfl

theorem early_zero (f : Terms p m) (i : Fin 32) : f.t₀ (i.natAdd p) = 0 := Fin.append_right ..

theorem matrix₀ (f : Terms p m) :
    shearP (by decide : 4 ≤ 8) (readShear p 8 (decode f.t₀)) (FE2.toE2 f.x₀)
      = Puncture.diag 8 (FE2.toE2 f.x₀) := by
  funext i j
  have h (i : Fin 4) : readShear p 8 (decode f.t₀) i j = 0 := by
    change FE2.toE2 (f.t₀ (Fin.natAdd p (⟨i.val*8+j.val,by omega⟩ : Fin 32))) = _
    rw [early_zero];rfl
  simp [shearP,h,Puncture.diag]

theorem matrix₁ (f : Terms p m) :
    shearP (by decide : 4 ≤ 4) (readShear 0 4 (decode f.t₁)) (FE2.toE2 f.x₁)
      = Puncture.diag 4 (FE2.toE2 f.x₁) := by
  funext i j
  simp [shearP,readShear,decode,t₁,Puncture.diag]

theorem matrix₂ (f : Terms p m) :
    traceP (tripleOrder E2 (decode f.t₂)) = Puncture.diag 2 (FE2.toE2 f.x₂) := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

def query (f:Terms p m) (v:Vec 16):FE2 :=
  let a:=fold (sparse p 8 f.t₀ f.x₀) v
  let b:=fold (sparse 0 4 f.t₁ f.x₁) a
  let c:=fold (traceMatrix f.t₂) b
  c 0 + f.x * c 1
theorem query_eq (f:Terms p m) (v:Vec 16) :
    FE2.toE2 (query f v) =
      ProjectedSwitch.atPoint
        (shearP (by decide:4≤8) (readShear p 8 (decode f.t₀)) (FE2.toE2 f.x₀))
        (shearP (by decide:4≤4) (readShear 0 4 (decode f.t₁)) (FE2.toE2 f.x₁))
        (traceP (tripleOrder E2 (decode f.t₂))) (FE2.toE2 f.x) (decode v):=by
  let w:=fold (traceMatrix f.t₂)
    (fold (sparse 0 4 f.t₁ f.x₁) (fold (sparse p 8 f.t₀ f.x₀) v))
  change FE2.toE2 (w 0+f.x*w 1)=_
  rw [FE2.toE2_add,FE2.fe2_mul_eq]
  change decode w 0 + FE2.toE2 f.x * decode w 1=_
  unfold w
  rw [fold_eq,fold_eq,fold_eq,traceMatrix_eq,
      sparse_eq (by decide:4≤4),sparse_eq (by decide:4≤8)]
  rfl
variable {b d q : ℕ}

def foldScalar (v : Vec (b*2)) (x : FE2) : Vec b :=
  store fun i => v (elt i 0) + x * v (elt i 1)

def tap (t : Vec d) (j : Fin (2^m)) (i : Fin b) : FE2 :=
  product fun k : Fin d => if probeBits (m:=m) i j k then t k else 1 - t k

def taps (t : Fin q → Vec d) (β : FE2) (j : Fin (2^m)) : Vec b :=
  fun i => total fun h => β^(h.val+1) * tap (t h) j i

def oneWeight (t : Fin q → Vec d) (x β : FE2) (j : Fin (2^m)) (v : Vec (b*2)) : Vec b :=
  store fun i => foldScalar v x i + taps t β j i

def oneTarget (σ : FE2) (a : Fin q → Vec 2) (g : Vec 2) (x β : FE2) :=
  quad σ g x + total fun i => β^(i.val+1) * (a i 0 + x * a i 1)

def target (f : Terms p m) (σ : FE2) : FE2 :=
  let σ₁ := oneTarget σ f.early.ae f.g₀ f.x₀ f.early.βe
  let σ₂ := oneTarget σ₁ f.early.oddAnswer f.g₁ f.x₁ f.early.βo
  let σ₃ := oneTarget σ₂ f.late.ae f.g₂ f.x₂ f.late.βe
  oneTarget σ₃ f.late.oddAnswer f.g₃ f.x f.β

def weight (f : Terms p m) (w : Vec 16) (j : Fin (2^m)) : FE2 :=
  let a := oneWeight (b:=8) (evenPoint f.early.pts) f.x₀ f.early.βe j w
  let b := oneWeight (b:=4) (oddPoint f.early.pts) f.x₁ f.early.βo j a
  let c := oneWeight (b:=2) (evenPoint f.late.pts) f.x₂ f.late.βe j b
  c 0 + f.x * c 1 + total fun i => f.β^(i.val+1) * mle (f.point i) j

open ProjectedScalar (stepWeight stepTarget)
open LeanVM.Protocol.Whir (bitsEquiv)

noncomputable def eight (f : Terms p m) (S : State E2 16 (2^m) n) :=
  let r := f.early.map FE2.toE2
  scalarStep (b:=8) S (evenPoint r.pts) r.ae r.ge r.xe r.βe

noncomputable def four (f : Terms p m) (S : State E2 16 (2^m) n) :=
  let r := f.early.map FE2.toE2
  scalarStep (b:=4) (f.eight S) (oddPoint r.pts) r.oddAnswer r.go r.xo r.βo

noncomputable def two {s : Stage} (f : Terms (reserve s) m) (S : State E2 16 (2^m) n) :=
  let r := f.late.map FE2.toE2
  scalarStep (b:=2) (f.four S) (evenPoint r.pts) r.ae r.ge r.xe r.βe

noncomputable def weightSpec {s : Stage} (f : Terms (reserve s) m) (S : State E2 16 (2^m) n) :=
  stepWeight f.pointTable (weightRow (bitsEquiv m).symm (two (s:=s) f S) 0)
    (weightRow (bitsEquiv m).symm (two (s:=s) f S) 1) (FE2.toE2 f.x) (FE2.toE2 f.β)

noncomputable def targetSpec {s : Stage} (f : Terms (reserve s) m) (S : State E2 16 (2^m) n) :=
  stepTarget (two (s:=s) f S).σ f.reply (decode f.g₃) (FE2.toE2 f.x) (FE2.toE2 f.β)

theorem oneWeight_eq (t : Fin q → Vec d) (x β : FE2) (j : Fin (2^m)) (v : Vec (b*2))
    (S : State E2 (b*2) (2^m) n) (a : Fin q → Fin 2 → E2) (g : Fin 2 → E2)
    (hv : decode v = column S j) :
    decode (oneWeight t x β j v) =
      column (scalarStep S (fun i => decode (t i)) a g (FE2.toE2 x) (FE2.toE2 β)) j := by
  funext i
  have h (u : Fin (b*2)) : FE2.toE2 (v u) = S.a u j := congrFun hv u
  have ha (u : Vec d) :
      FE2.toE2 (tap u j i) = ProjectedScalar.mleWeight (decode u) (probeBits (m:=m) i j) := by
    rw [tap,product_eq,ProjectedScalar.mleWeight]
    refine prod_congr rfl fun k _ => ?_
    split
    · rfl
    · simp only [decode,FE2.toE2_sub,FE2.toE2_one]
  simp only [decode,oneWeight,store_id,foldScalar,taps,FE2.toE2_add,FE2.fe2_mul_eq,
    total_eq,FE2.toE2_npow,h,ha]
  rfl

variable {s : Stage}
theorem target_eq (f : Terms (reserve s) m) (S : State E2 16 (2^m) n) (σ : FE2)
    (hs : FE2.toE2 σ = S.σ) : FE2.toE2 (target f σ) = targetSpec (s:=s) f S := by
  simp only [target,oneTarget,quad,FE2.toE2_add,total_eq,FE2.fe2_mul_eq,FE2.toE2_npow,
    PairData.decode_answer,hs]
  rfl

theorem weight_eq (f : Terms (reserve s) m) (S : State E2 16 (2^m) n)
    (j : Fin (2^m)) (w : Vec 16) (hw : decode w = column S j) :
    FE2.toE2 (weight f w j) = weightSpec (s:=s) f S ((bitsEquiv m).symm j) := by
  let r := f.early.map FE2.toE2
  let t := f.late.map FE2.toE2
  have h₁ := oneWeight_eq (b:=8) (evenPoint f.early.pts) f.x₀ f.early.βe j w S r.ae r.ge hw
  simp only [PairData.decode_even] at h₁
  have h₂ := oneWeight_eq (b:=4) (oddPoint f.early.pts) f.x₁ f.early.βo j _ (f.eight S)
    r.oddAnswer r.go h₁
  have h₃ := oneWeight_eq (b:=2) (evenPoint f.late.pts) f.x₂ f.late.βe j _ (f.four S)
    t.ae t.ge h₂
  simp only [PairData.decode_even] at h₃
  simp only [weight,FE2.toE2_add,total_eq,FE2.fe2_mul_eq,FE2.toE2_npow,mle_eq,
    weightSpec,stepWeight,weightRow,Function.comp_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  exact congrArg (· + ∑ i : Fin 5, FE2.toE2 f.β ^ (i.val+1) *
      ProjectedScalar.mleWeight (decode (f.point i)) ((bitsEquiv m).symm j))
    (congrArg₂ (· + ·) (congrFun h₃ 0) (congrArg (FE2.toE2 f.x * ·) (congrFun h₃ 1)))
end Terms
end Lvm6.ProjectedRun
end

-- ProjectedSwitchInitial.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def conjugate (x:FE2):=FE2.mk (x.re + FK.x*x.im) x.im
theorem conjugate_eq (x:FE2):FE2.toE2 (conjugate x)=star (FE2.toE2 x):=by
  have h:=ProjectedPack.conjugate (FE2.toE2 x).re (g * (FE2.toE2 x).im)
  rw [show ProjectedPack.pair (FE2.toE2 x).re (g * (FE2.toE2 x).im)=FE2.toE2 x
      from ProjectedPack.pair_convert (FE2.toE2 x)] at h
  rw [h]
  apply QuadraticAlgebra.ext <;>
    simp only [FE2.toE2,conjugate,ProjectedPack.pair,FK.toBF64_add,FK.toBF64_mul,
      inv_mul_cancel_left₀ ProjectedPack.g_ne]
  rfl
def unit:FE2:=fromProjected ⟨0,1⟩
theorem unit_eq:FE2.toE2 unit=ProjectedPack.α:=by
  simp only [unit,fromProjected_eq,readProjected,FK.toBF64_one,mul_one,ProjectedPack.α]
  rfl
def slot (i:Fin 16) (s:Fin 2):Fin 64 :=
  ⟨(if i.val=7 then 32 else 2*i.val) + s.val,by split <;> omega⟩
def front (c:FClaim) (j:Fin 65536) (i:Fin 64):FE2 :=
  c.f ((List.range 22).map fun t => if (j.val+65536*i.val).testBit t then 1 else 0)
theorem front_eq (c:FClaim) (j:Fin 65536) (i:Fin 64) :
    FE2.toE2 (front c j i)=ProjectedPack.weights c.dec j i:=by
  simp only [front,ProjectedPack.weights,FClaim.dec,boolPt,List.map_map]
  have hz:FE2.ofE2 0=0:=by exact FE2.toE2_injective (by simp)
  have ho:FE2.ofE2 1=1:=by exact FE2.toE2_injective (by simp)
  apply congrArg (fun xs => FE2.toE2 (c.f xs))
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,apply_ite FE2.ofE2,hz,ho]
def packed (c:FClaim) (η:FE2) (j:Fin 65536):Vec 16 :=
  store fun i =>
    let e:=front c j (slot i 0)
    let o:=front c j (slot i 1)
    let v:=o + unit * e
    (e + v) + η * conjugate v
def target (σ y η:FE2):=y + η * conjugate (σ + y)
theorem packed_eq (c:FClaim) (η:FE2) (j:Fin 65536) :
    decode (packed c η j)=ProjectedPack.mixed (ProjectedPack.weights c.dec) (FE2.toE2 η) j:=by
  funext i
  simp only [decode,packed,store_id,FE2.toE2_add,FE2.fe2_mul_eq,conjugate_eq,unit_eq,front_eq]
  rfl
theorem target_eq (c:FClaim) (y η:FE2) :
    FE2.toE2 (target c.v y η)=ProjectedPack.target c.dec.2 (FE2.toE2 y) (FE2.toE2 η):=by
  simp only [target,FE2.toE2_add,FE2.fe2_mul_eq,conjugate_eq]
  rfl
def limb (bs:Bytes) (s:Fin 64):FK :=
  let v:=fun (i:ℕ) => FK.ofBytes (word8 bs (8*i))
  if s.val < 13 then v s.val
  else if 22≤s.val∧s.val < 32 then v (s.val-9)
  else if s.val=32 then v 23 else 0
theorem limb_eq (p:Leaf) (s:Fin 64) :
    FK.toBF64 (limb p.body s)=p.wire.row s:=by
  have ht (j:Fin 24):FK.toBF64 (FK.ofBytes (word8 p.body (8*j.val)))=p.wire.payload j :=
    ProjectedSwitch.payload_eq _ _
  unfold limb ProjectedPack.Wire.row
  by_cases h:s.val < 13
  · rw [ite_eq_left h,dite_eq_left h,ht ⟨s.val,by omega⟩]
    simp [ProjectedPack.Wire.payload,show s.val < 23 by omega]
  rw [ite_eq_right h,dite_eq_right h]
  by_cases h':22≤s.val∧s.val < 32
  · rw [ite_eq_left h',dite_eq_left h',ht ⟨s.val-9,by omega⟩]
    simp [ProjectedPack.Wire.payload,show s.val - 9 < 23 by omega]
  rw [ite_eq_right h',dite_eq_right h']
  split
  · exact ht 23
  · rfl
def leaf (row:OpenRow):Vec 16 :=
  store fun i => fromProjected ⟨limb row.body (slot i 0),limb row.body (slot i 1)⟩
theorem leaf_eq (row:OpenRow) (h : ∃ p,decodeBody .outer p=some row.body) :
    decode (leaf row)=(ProjectedSwitch.decode row.body).packed:=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨v,_,hv⟩:=Option.map_eq_some_iff.mp hp
  funext i
  simp only [decode,leaf,store_id,← hv,fromProjected_eq,readProjected,limb_eq,
    ProjectedSwitch.decode_body]
  rfl
end Lvm6.ProjectedRun
end

-- ProjectedSwitchRun.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
structure Claim (k:ℕ) where
  w:Vec k
  v:FE2
variable {k b:ℕ}
def firstEvent (q:Parsed):=q.outer.getD 0 ⟨.packing,[],0,default,default,default,[]⟩
def packReply (q:Parsed):=read (firstEvent q).payload 0
def packDraw (q:Parsed):=direct (firstEvent q).draw
def first (q:Parsed) (c:FClaim):Claim 65536 :=
  let f:=Terms.outer q
  let η:=packDraw q
  ⟨fun j => f.weight (packed c η j) j,
   f.target (target c.v (packReply q) η)⟩
def probeValues (q:Parsed):Vec 32 :=
  store fun i => expand (q.switch.extensions.getD i.val default)
def probeReplies (q:Parsed):FE2 × FE2 :=
  (read q.first.challenge.payload 0,read q.first.challenge.payload 1)
def rowIndex (k:ℕ) (row:OpenRow):Fin (2^k) :=
  ⟨row.index % 2^k,Nat.mod_lt _ (by positivity)⟩
def outerTable (cfg:Config) (rs:Fin b→OpenRow) :=
  store fun i => cfg.outer (rowIndex 22 (rs i)) (rs i).setup
def middleTable (cfg:Config) (rs:Fin b→OpenRow) :=
  store fun i => cfg.middle (rowIndex 21 (rs i)) (rs i).setup
def series (w:FE2) (y:Vec b) (a:FE2 × FE2):Vec (b+2+1) :=
  Fin.cons w (Fin.append y ![a.1,a.2])
def batch (z:FE2) (d:Vec (b+1)):=total fun i => d i * z^i.val
def bind (v:Vec 32) (j:Fin 65536):FE2 × FE2 :=
  (mle (m:=16) (fun i => v (Fin.castAdd 16 i)) j,
   mle (m:=16) (fun i => v (Fin.natAdd 16 i)) j)
def carry (c:Claim 65536) (v:Vec 32) (a:FE2 × FE2) (z:FE2)
    (A:Fin b→Vec 65536) (y:Vec b):Claim 65536 :=
  ⟨fun j => batch z (series (c.w j) (fun i => A i j) (bind v j)),
   batch z (series c.v y a)⟩
def firstAnswers (f:Terms 60 16) (rs:Fin b→OpenRow) :=
  store fun i => f.query (leaf (rs i))
def switched (cfg:Config) (q:Parsed) (c:FClaim) (rs:Fin b→OpenRow):Claim 65536 :=
  carry (first q c) (probeValues q) (probeReplies q) (direct q.first.carry.draw)
    (outerTable cfg rs) (firstAnswers (Terms.outer q) rs)
def second (q:Parsed) (c:Claim 65536):Claim 4096 :=
  let f:=Terms.middle q
  ⟨fun j => f.weight (store fun i => c.w ⟨i.val+16*j.val,by omega⟩) j,f.target c.v⟩
def lastAnswers (f:Terms 0 12) (rs:Fin b→OpenRow) :=
  store fun i => f.query (store fun j => read (rs i).body j.val)
def table (c:Claim 4096) (A:Fin b→Vec 4096):ProjectedTerminal.WireRows :=
  let a:Fin (b+1)→Vec 4096:=Fin.cons (store c.w) A
  fun i j => if h:i < b+1 then wire (a ⟨i,h⟩ j) else 0
def values (c:Claim 4096) (y:Vec b):ℕ→FE2 :=
  let a:Vec (b+1):=Fin.cons c.v y
  fun i => if h:i < b+1 then wire (a ⟨i,h⟩) else 0
def endCheck (o:Opening) (c:Claim 4096) (A:Fin b→Vec 4096) (y:Vec b) :=
  ProjectedTerminalWire.check o (table c A) (values c y) b
def finish (cfg:Config) (o:Opening) (c:Claim 4096) (rs:Fin b→OpenRow) :=
  endCheck o c (middleTable cfg rs) (lastAnswers (Terms.middle o.core) rs)
def accept (cfg:Config) (x:ProjectedFront.Input):Bool :=
  let o:=x.opening
  let q:=o.core
  let c:=switched cfg q x.front.claim q.first.rows.get
  finish cfg o (second q c) q.second.rows.get
end Lvm6.ProjectedRun
end
