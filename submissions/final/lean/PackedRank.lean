import PackedRun
namespace Lvm6.Hybrid.Lut
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical
open Decoder.Walk.Dense (eval32 eval32_xor)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
def encode32 (x:H):Word:=toWord (Quad.Tasks.Inner.Physical.lift.symm x).val
theorem encode32_lt (x:H):(encode32 x).toNat < 2^32:=by
  have h:=(Quad.Tasks.Inner.Physical.lift.symm x).isLt
  rw [encode32,toNat_toWord (h.trans (by decide))]
  exact h
theorem eval32_encode (x:H):eval32 (encode32 x)=embed x:=by
  have h:=(Quad.Tasks.Inner.Physical.lift.symm x).isLt
  rw [eval32,encode32,toNat_toWord (h.trans (by decide)),← lift_word,Equiv.apply_symm_apply]
end
end Lvm6.Hybrid.Lut
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6000
attribute [local instance] tower
local instance:Module H F:=tower.toModule
def cells (i:Fin 18650):Probe.Table F 20:=fun b =>
  if b=Bit.index 20 (Fin.castLE (by decide) i) then 1 else 0
def weights (z:Probe.Triple F 20):=Compress.checks split cells z
def dst:=2^33 + 2^29
def Results (M:Mem) (z:Probe.Triple F 20) (i:Fin 18650):Prop :=
  ∀ j:Fin 12,rd M (dst+12*i.val+j.val)=Lut.encode32 (weights z i j)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
section SourceV15RestoreBasis
namespace Quad.Eliminate
open Finset
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 350000
variable {E:Type} [Field E] [DecidableEq E] {n k:Nat}
theorem mark_first (r:Fin n→Row E (k+1)) {i:Fin n} (h:mark r=some i)
    (j:Fin n) (hj:j < i):(r j).a 0=0:=by
  rw [mark_eq] at h
  obtain ⟨_,l,t,hl,hz⟩:=List.find?_eq_some_iff_append.mp h
  have hp:=List.pairwise_lt_finRange n
  have hm:=List.mem_finRange j
  rw [hl,List.pairwise_append] at hp
  rw [hl,List.mem_append] at hm
  have hm:j∈l:=hm.resolve_right fun hj' =>
    (not_le_of_gt hj) ((List.pairwise_cons.mp (hp.2.1)).1 j
      ((List.mem_cons.mp hj').resolve_left (ne_of_lt hj)) |>.le)
  simpa using hz j hm
omit [DecidableEq E] in
theorem dot_zeros (a:Vec E k):dot a (fun _ => 0)=0:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [dot,mul_zero,zero_add];exact ih _
theorem pivot_witness (r:Fin n→Row E k) (hb : ∀ j,(r j).b=0) (i:Fin n) :
    i∈pivots r ↔ ∃ x,(∀ j < i,holds (r j) x) ∧ ¬ holds (r i) x:=by
  induction k with
  | zero =>
    have h : ∀ x,holds (r i) x:=fun _ => (hb i).symm
    simp [pivots,h]
  | succ k ih =>
    let p:=leading r
    let r':=fun j => substitute p (r j)
    have hp:p.a 0≠0:=(leading_spec r).1
    have hb₀:p.b=0:=by
      unfold p leading
      cases mark r <;> simp [free,hb]
    have hb' (j):(r' j).b=0:=by simp [r',substitute,hb,hb₀]
    rw [pivots,mem_union]
    constructor
    · rintro (hi|hi)
      · have hm:mark r=some i:=by simpa using hi
        have hd:=List.find?_some hm
        have ha:(r i).a 0≠0:=of_decide_eq_true hd
        refine ⟨Fin.cases 1 (fun _ => 0),?_,?_⟩
        · intro j hj
          simp [holds,hb,dot,dot_zeros,mark_first r hm j hj]
        · simp [holds,hb,dot,dot_zeros,ha]
      · obtain ⟨x,hlo,hno⟩:=(ih r' hb').mp hi
        have hstep (j):holds (r' j) x↔holds (r j) (back p x):=by
          have ht:tail (back p x)=x:=by funext a;simp [tail,back]
          have he:=residual p (r j) hp (back p x) (.inl (backHolds p hp x))
          rw [ht] at he
          exact he
        exact ⟨back p x,fun j hj => (hstep j).mp (hlo j hj),fun h => hno ((hstep i).mpr h)⟩
    · rintro ⟨x,hlo,hno⟩
      by_cases hm:mark r=some i
      · left; simp [hm]
      right
      have hstep (j:Fin n) (hj:j≤ i) :
          holds (r' j) (tail x)↔holds (r j) x:=by
        apply residual p _ hp
        cases h:mark r with
        | none => right; exact mark_none h j
        | some t =>
          by_cases ht:t < i
          · left
            have he:p=r t:=by simp [p,leading,h]
            rw [he]
            exact hlo t ht
          · right
            have:t≠i:=by intro he;exact hm (he ▸ h)
            exact mark_first r h j (by lia)
      exact (ih r' hb').mpr ⟨tail x,fun j hj => (hstep j hj.le).mpr (hlo j hj),
        fun h => hno ((hstep i le_rfl).mp h)⟩
theorem basisSet_iff (M:Matrix E k n) (i:Fin n) :
    i∈basisSet M ↔ ∃ x,(∀ j < i,M x j=0)∧M x i≠0:=by
  have he (j) (x:Vec E k):holds (homogeneous M j) x↔M x j=0:=by
    rw [holds,homogeneous,dot_coeffs];rfl
  simp only [basisSet,pivot_witness (homogeneous M) (fun _ => rfl),he,ne_eq]
end Quad.Eliminate
end SourceV15RestoreBasis
section SourceV15RestoreHeld
namespace Quad.Eliminate
open Finset
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 300000
variable {E:Type} [Field E] [DecidableEq E] {n k m l t:Nat}
variable {M:Matrix E k n} {Top:Matrix E k m} {Held:Matrix E l t}
variable {i:Fin m ↪o Fin n} {j:Fin t ↪o Fin n}
theorem top_basisSet (sep : ∀ a b,i a < j b)
    (allRows : ∀ r,(∃ a,i a=r) ∨ ∃ b,j b=r)
    (top : ∀ x a,M x (i a)=Top x a)
    (a:Fin m):i a∈basisSet M↔a∈basisSet Top:=by
  rw [basisSet_iff,basisSet_iff]
  constructor
  · rintro ⟨x,hx,hn⟩
    exact ⟨x,fun c hc => (top x c).symm.trans (hx _ (i.strictMono hc)),by rwa [← top]⟩
  · rintro ⟨x,hx,hn⟩
    refine ⟨x,?_,by rwa [top]⟩
    intro r hr
    rcases allRows r with ⟨c,rfl⟩|⟨c,rfl⟩
    · rw [top]; exact hx _ (i.lt_iff_lt.mp hr)
    · exact (not_lt_of_ge (sep a c).le hr).elim
theorem held_basisSet (V:Vec E l→Vec E k)
    (sep : ∀ a b,i a < j b)
    (allRows : ∀ r,(∃ a,i a=r) ∨ ∃ b,j b=r)
    (top : ∀ x a,M x (i a)=Top x a)
    (bot : ∀ y b,M (V y) (j b)=Held y b)
    (ker : ∀ x,(∀ a,Top x a=0) ↔ ∃ y,V y=x)
    (b:Fin t):j b∈basisSet M↔b∈basisSet Held:=by
  rw [basisSet_iff,basisSet_iff]
  constructor
  · rintro ⟨x,hx,hn⟩
    obtain ⟨y,rfl⟩:=(ker x).mp fun a => (top x a).symm.trans (hx _ (sep a b))
    exact ⟨y,fun c hc => (bot y c).symm.trans (hx _ (j.strictMono hc)),by rwa [← bot]⟩
  · rintro ⟨y,hy,hn⟩
    refine ⟨V y,?_,by rwa [bot]⟩
    intro r hr
    rcases allRows r with ⟨c,rfl⟩|⟨c,rfl⟩
    · rw [top]; exact (ker _).mpr ⟨y,rfl⟩ c
    · rw [bot]; exact hy _ (j.lt_iff_lt.mp hr)
theorem split_basisSet (V:Vec E l→Vec E k)
    (sep : ∀ a b,i a < j b)
    (allRows : ∀ r,(∃ a,i a=r) ∨ ∃ b,j b=r)
    (top : ∀ x a,M x (i a)=Top x a)
    (bot : ∀ y b,M (V y) (j b)=Held y b)
    (ker : ∀ x,(∀ a,Top x a=0) ↔ ∃ y,V y=x) :
    basisSet M=(basisSet Top).map i.toEmbedding∪(basisSet Held).map j.toEmbedding:=by
  ext r
  rw [mem_union,mem_map,mem_map]
  constructor
  · intro hr
    rcases allRows r with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact .inl ⟨a,(top_basisSet sep allRows top a).mp hr,rfl⟩
    · exact .inr ⟨b,(held_basisSet V sep allRows top bot ker b).mp hr,rfl⟩
  · rintro (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
    · exact (top_basisSet sep allRows top a).mpr ha
    · exact (held_basisSet V sep allRows top bot ker b).mpr hb
end Quad.Eliminate
namespace Quad.Eliminate
variable {E:Type} [Field E] [DecidableEq E] {n k:Nat}
theorem basisSet_kernel (M:Matrix E k n) (x:Vec E k) :
    (∀ i,M x i=0) ↔ ∀ i∈basisSet M,M x i=0:=by
  refine ⟨fun h i _ => h i,fun h i => ?_⟩
  have he (j):holds (homogeneous M j) x↔M x j=0:=by
    rw [holds,homogeneous,dot_coeffs];rfl
  exact (he i).mp (pivots_solve (homogeneous M) x (fun _ => rfl)
    (fun j hj => (he j).mpr (h j hj)) i)
end Quad.Eliminate
end SourceV15RestoreHeld
section SourceV15RestoreColumns
namespace Quad.Eliminate
open Finset Tasks.Inner.Physical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000
variable {E K₁:Type} [Field E] [DecidableEq E] [Fintype E] [Field K₁] [Algebra E K₁]
  {k n d:Nat}
theorem nonbasis_card (M:Matrix E k n) (hM:Function.Injective M) :
    (basisSet M)ᶜ.card=n-k:=by
  rw [card_compl,Fintype.card_fin,basis_size M hM]
def nonbasis (M:Matrix E k n) (hM:Function.Injective M) :
    Fin (n-k) ↪o Fin n :=
  (basisSet M)ᶜ.orderEmbOfFin (nonbasis_card M hM)
theorem nonbasis_notMem (M:Matrix E k n) (hM:Function.Injective M) (i:Fin (n-k)) :
    nonbasis M hM i∉basisSet M :=
  mem_compl.mp ((basisSet M)ᶜ.orderEmbOfFin_mem _ _)
theorem exists_nonbasis (M:Matrix E k n) (hM:Function.Injective M)
    (hd:n-k≤2^d) (j:Fin n) (hj : ∀ i,(plan M hM hd).row i≠j) :
    ∃ i,nonbasis M hM i=j:=by
  have he:j∉basisSet M:=by
    intro hm
    obtain ⟨i,hi⟩:=(rowMap M hM).surjective ⟨j,hm⟩
    exact hj i (congrArg Subtype.val hi)
  obtain ⟨i,hi⟩:=((basisSet M)ᶜ.orderIsoOfFin (nonbasis_card M hM)).surjective
    ⟨j,mem_compl.mpr he⟩
  exact ⟨i,congrArg Subtype.val hi⟩
theorem slot_order (S:Finset (Fin n)) {c:Nat} (hc:Sᶜ.card=c)
    (hd:c≤2^d) (i:Fin c) (b:Fin d→Bool) :
    slot S b=some (Sᶜ.orderEmbOfFin hc i)↔b=Bit.index d (Fin.castLE hd i):=by
  subst c
  unfold slot
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i hi
      have hu:=(Sᶜ.orderEmbOfFin rfl).injective (Option.some.inj h)
      apply (Bit.index d).symm.injective
      rw [Equiv.symm_apply_apply]
      have he:=congrArg Fin.val hu; exact Fin.ext he
    · contradiction
  · rintro rfl
    simp only [Equiv.symm_apply_apply,Fin.val_castLE,dite_eq_left i.isLt]
theorem residual_nonbasis (M:Matrix E k n) (hM:Function.Injective M)
    (hd:n-k≤2^d) (i:Fin (n-k)) (b:Fin d→Bool) :
    Parity.residual (plan M hM hd) (Pi.single (nonbasis M hM i) 1) b =
      if b=Bit.index d (Fin.castLE hd i) then 1 else 0:=by
  let P:=plan M hM hd
  let v:Fin n→E:=Pi.single (nonbasis M hM i) 1
  have h0:(fun j => v (P.row j))=(0:Fin k→E):=by
    funext j
    have he:P.row j≠nonbasis M hM i :=
      fun eq => nonbasis_notMem M hM i (eq ▸ (show P.row j∈basisSet M from (rowMap M hM j).property))
    simp [v,he]
  have h₁:Parity.unpack P v=0:=by rw [Parity.unpack,h0,map_zero]
  have hs:P.slot b=some (nonbasis M hM i)↔b=Bit.index d (Fin.castLE hd i) :=
    slot_order _ (nonbasis_card M hM) hd i b
  change Parity.residual P v b=_
  simp only [Parity.residual,LinearMap.coe_mk,AddHom.coe_mk,h₁,map_zero,Pi.zero_apply,sub_zero]
  cases ho:P.slot b with
  | none => simp [← hs,ho]
  | some j => simp [← hs,ho,v,Pi.single_apply]
theorem columns_nonbasis (M:Matrix E k n) (hM:Function.Injective M)
    (hd:n-k≤2^d) (i:Fin (n-k)) :
    (Parity.columns (plan M hM hd) (nonbasis M hM i):Probe.Table K₁ d) =
      fun b => if b=Bit.index d (Fin.castLE hd i) then 1 else 0:=by
  funext b
  rw [Parity.columns,residual_nonbasis]
  split <;> simp
end
end Quad.Eliminate
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Probes
open Quad Quad.Tasks.Inner.Physical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000
attribute [local instance] tower
local instance:Module H F:=tower.toModule
variable (M:Eliminate.Matrix H 65536 84186) (hM:Function.Injective M)
def nonbasis:Fin 18650 ↪o Fin 84186:=Eliminate.nonbasis M hM
theorem columns_nonbasis (i:Fin 18650) :
    (Parity.columns (Eliminate.plan M hM (by decide:84186-65536≤2^20))
      (nonbasis M hM i):Probe.Table F 20)=cells i :=
  Eliminate.columns_nonbasis M hM _ i
theorem checks_nonbasis (z:Probe.Triple F 20) (i:Fin 18650) :
    Compress.checks split (Parity.columns (Eliminate.plan M hM (by decide:84186-65536≤2^20)))
      z (nonbasis M hM i)=weights z i:=by
  simp only [weights,Compress.checks,Compress.value,columns_nonbasis]
theorem syn_eq (z:Probe.Triple F 20)
    (D:Fin 84186→Outer.Col H 12)
    (hD : ∀ x,Outer.syn D (M x)=0)
    (hw : ∀ i,D (nonbasis M hM i)=weights z i) (v:Fin 84186→H) :
    Outer.syn D v =
      Outer.syn (Compress.checks split (Parity.columns (Eliminate.plan M hM
        (by decide:84186-65536≤2^20))) z) v:=by
  let P:=Eliminate.plan M hM (by decide:84186-65536≤2^20)
  refine parity_unique P hD (Parity.check_code P split z) ?_ v
  intro j hj
  obtain ⟨i,rfl⟩:=Eliminate.exists_nonbasis M hM _ j hj
  exact (hw i).trans (checks_nonbasis M hM z i).symm
theorem checks_eq (z:Probe.Triple F 20)
    (D:Fin 84186→Outer.Col H 12)
    (hD : ∀ x,Outer.syn D (M x)=0)
    (hw : ∀ i,D (nonbasis M hM i)=weights z i) :
    D=Compress.checks split (Parity.columns (Eliminate.plan M hM
      (by decide:84186-65536≤2^20))) z:=by
  funext j c
  have h:=congrFun (syn_eq M hM z D hD hw (Pi.single j 1)) c
  simpa [Outer.syn,Pi.single_apply] using h
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Probes
end SourceV15RestoreColumns
section SourceV15RestoreRank
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open Quad Quad.Eliminate Quad.Tasks.Inner.Physical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6000
theorem defect_lt {E:Type} [Field E] [DecidableEq E] {n k r:Nat}
    (M:Eliminate.Matrix E k n)
    (h : ¬∃ d:Fin r→(Fin k→E),LinearIndependent E d ∧ ∀ i j,M (d i) j=0) :
    k < (basisSet M).card + r:=by
  let f:=Basis.cut M (basisSet M)
  have hd:=f.finrank_range_add_finrank_ker
  have hu:=f.range.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hd
  rw [Module.finrank_pi,Fintype.card_coe] at hu
  by_contra hbad
  have hk:r≤Module.finrank E f.ker:=by omega
  let J:=Fin.castLEEmb hk
  let B:=Module.finBasis E f.ker
  have hi:=(B.linearIndependent.comp J J.injective).map' f.ker.subtype
    (LinearMap.ker_eq_bot.mpr f.ker.injective_subtype)
  apply h
  refine ⟨_,hi,fun i => (basisSet_kernel M _).mpr ?_⟩
  intro j hj
  have hz:f (B (J i))=0:=LinearMap.mem_ker.mp (B (J i)).property
  exact congrFun hz ⟨j,hj⟩
theorem defect_le_six (M:Eliminate.Matrix H 65536 68090)
    (h : ¬∃ d:Fin 7→(Fin 65536→H),LinearIndependent H d ∧ ∀ i j,M (d i) j=0) :
    65536≤(basisSet M).card + 6:=by
  have:=defect_lt M h
  omega
end Lvm6.Hybrid.Decoder.Walk.Dense
namespace Lvm6.Hybrid.Decoder.Walk.Branch
open Quad Quad.Tasks.Inner.Physical
noncomputable section
def topMat (M:Eliminate.Matrix H 65536 84186):Eliminate.Matrix H 65536 68090 :=
  LinearMap.pi fun i => (LinearMap.proj (Fin.castLE (by decide:68090≤84186) i)).comp M
end
end Lvm6.Hybrid.Decoder.Walk.Branch
end SourceV15RestoreRank
section SourceBranchDense
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X Quad Quad.Tasks.Inner.Physical
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
attribute [local instance] tower
local instance:Module H F:=tower.toModule
def fixedChecks (M:Eliminate.Matrix H 65536 84186) (hM:Function.Injective M)
    (z:Probe.Triple F 20):Fin 84186→Outer.Col H 12 :=
  Compress.checks split (Parity.columns (Eliminate.plan M hM (by decide:84186-65536≤2^20))) z
def SolverSpec:Prop :=
  ∀ (I:Array Word) (s:St) (M:Eliminate.Matrix H 65536 84186)
    (hM:Function.Injective M) (z:Probe.Triple F 20)
    (m:Fin 75→Fin 65536→H) (y:Fin 75→Fin 84186→H),
    Inv s.M→2^34≤s.M.size→65536≤(Eliminate.basisSet (Branch.topMat M)).card + 6 →
    Outer.separates (fixedChecks M hM z) →
    (∃ e:Finset (Fin 84186),e.card≤2 ∧ ∀ l i,i∉e→y l i=M (m l) i) →
    Source s.M (fun i j => M (Pi.single j 1) i) y (Probes.weights z) →
    Result (semXIR I coreIR s).M m
end
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceBranchDense
section SourceHybridDecoderPacked
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {M:Mem} {s:St} {I:Array Word} {j a d i:Nat}
def packed (lo hi:Word):=(hi <<< 32) ^^^ lo
def dotValue (M:Mem) (j:Nat):=reduce32 (accum M j 63)
def packedValue (M:Mem) (j:Nat):=packed (dotValue M (2*j)) (dotValue M (2*j+1))
attribute [local irreducible] tailDot
theorem dot_frame (hi:i≠d) (ht:i≠19) :
    rd (semXIR I (dot d j) s).M i=rd s.M i:=by
  rw [dot,semXIR]
  exact rd_runPrims_of_not_writes (fun p hp => by
    rw [List.mem_append] at hp
    rcases hp with h|h
    · have:=tail_dst d j 63 p h;lia
    · simp [reduction] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Prim.dst,Ne.symm hi,Ne.symm ht]) s.M
theorem prep_after_dot (h:Prepared s.M) (hd:d=18∨d=21) :
    Prepared (semXIR I (dot d j) s).M:=by
  unfold Prepared
  simp (disch:=omega) only [size_sem,dot_frame]
  exact h
theorem unchanged_accum {k n:Nat} (hd:d=18∨d=21) :
    accum (semXIR I (dot d j) s).M k n=accum s.M k n:=by
  have hh (i:Nat):term (semXIR I (dot d j) s).M k i=term s.M k i:=by
    simp (disch:=omega) only [term,Areg,Breg,dot_frame]
  induction n with
  | zero => exact hh 0
  | succ n ih => rw [accum,ih,hh,accum]
def markPair:XIR := .seq (.load 19 20)
  (.blk [.op .shl 18 18 16,.op .xor 18 18 21,.op .xor 19 19 18])
theorem mark_ok (h:Inv s.M) (h16:rd s.M 16=32)
    (ha:rd s.M 20=toWord a) (hb:a < 2^64) :
    let t:=semXIR I markPair s
    rd t.M 19=rd s.M a ^^^ packed (rd s.M 21) (rd s.M 18) ∧
    (∀ i,i≠18→i≠19→ rd t.M i=rd s.M i):=by
  have hm:256≤s.M.size:=h.1
  simp only [markPair,semXIR,runPrims_cons,runPrims_nil,Prim.run,ha,toNat_toWord hb]
  constructor
  · simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [rd_set_self,rd_set_ne,h16]
    rfl
  · intro i hi hj
    simp (disch:=omega) only [rd_set_ne]
theorem add_ok (h:Inv s.M) (h16:rd s.M 16=32)
    (ha:rd s.M 20=toWord a) (hb:a < 2^64) (hc:a < s.M.size) (hr:regs≤a) :
    let t:=semXIR I addPair s
    rd t.M 20=toWord (a+1) ∧
    (∀ i,i≠18→i≠19→i≠20→i≠cTmp →
      rd t.M i=if i=a then rd s.M a ^^^ packed (rd s.M 21) (rd s.M 18) else rd s.M i):=by
  have hm:256≤s.M.size:=h.1
  let u:=semXIR I markPair s
  have hu:Inv u.M:=inv_sem I (by simp +decide [WF,markPair]) h
  have hf:=mark_ok (I:=I) h h16 ha hb
  have hp:rd u.M 20=toWord a:=(hf.2 _ (by decide) (by decide)).trans ha
  have hv:=fun {i:Nat} (hi:i≠cTmp) => rd_storeM hu (v:=19) hp hr hb
    (by unfold u; rw [size_sem];exact hc) (by decide) (by decide) hi
  have hz:rd u.M cOne=1:=hu.2 _ (by decide)
  simp only [addPair,semXIR_seq]
  change rd (semXIR I (.blk [.op .add 20 20 cOne]) (semXIR I (.store 20 19) u)).M 20=_∧_
  have hr':256≤a:=hr
  constructor
  · rw [semXIR,runPrims_cons,runPrims_nil,Prim.run]
    dsimp only
    rw [rd_set_self (by rw [size_sem];have:256≤u.M.size:=hu.1; lia),semXIR,
        hv (by decide:20≠cTmp),hv (by decide:cOne≠cTmp)]
    simp [hp,hz,show 20≠a by lia,show cOne≠a by unfold cOne;lia,XOp.eval]
    exact toWord_add a 1
  · intro i h1 h2 h3 h4
    change rd (semXIR I (.blk [.op .add 20 20 cOne]) (semXIR I (.store 20 19) u)).M i=_
    rw [semXIR,runPrims_cons,runPrims_nil,Prim.run]
    dsimp only
    rw [rd_set_ne (Ne.symm h3),semXIR,hv h4]
    exact congrArg₂ (fun x y => if i=a then x else y) hf.1 (hf.2 _ h1 h2)
attribute [local irreducible] semXIR dot accum addPair
theorem pair_ok (h:Inv s.M) (hs:Prepared s.M) (h16:rd s.M 16=32)
    (ha:rd s.M 20=toWord a) (hb:a < 2^64) (hc:a < s.M.size) (hr:regs≤a) :
    let t:=semXIR I (pair j) s
    rd t.M 20=toWord (a+1) ∧
    (∀ i,i≠18→i≠19→i≠20→i≠21→i≠cTmp →
      rd t.M i=if i=a then rd s.M a ^^^ packedValue s.M j else rd s.M i):=by
  let u:=semXIR I (dot 21 (2*j)) s
  let v:=semXIR I (dot 18 (2*j+1)) u
  have hu:Inv u.M:=inv_sem I (dot_kernel (dst:=21) (by decide) (by decide)).wf h
  have hv:Inv v.M:=inv_sem I (dot_kernel (dst:=18) (by decide) (by decide)).wf hu
  have hh (i:Nat) (h1:i≠18) (h2:i≠19) (h3:i≠21) :
      rd v.M i=rd s.M i:=(dot_frame h1 h2).trans (dot_frame h3 h2)
  have hd:=add_ok (I:=I) hv ((hh _ (by decide) (by decide) (by decide)).trans h16)
    ((hh _ (by decide) (by decide) (by decide)).trans ha) hb
    (by unfold v u;rw [size_sem,size_sem];exact hc) hr
  have hv21:rd v.M 21=dotValue s.M (2*j) :=
    (dot_frame (by decide) (by decide)).trans (dot_run I hs (Or.inr rfl))
  have hv18:rd v.M 18=dotValue s.M (2*j+1) :=
    (dot_run I (prep_after_dot hs (Or.inr rfl)) (Or.inl rfl)).trans
      (congrArg reduce32 (unchanged_accum (Or.inr rfl)))
  have hr':256≤a:=hr
  rw [pair,semXIR_seq,semXIR_seq]
  refine ⟨hd.1,fun i h1 h2 h3 h4 h5 => (hd.2 i h1 h2 h3 h5).trans ?_⟩
  rw [hh _ h1 h2 h4,hh a (by lia) (by lia) (by lia),hv18,hv21]
  rfl
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderPacked
section SourceSeparateFetch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
variable {M:Mem} {s:St} {I:Array Word} {j n a b r:Nat}
def half (z:Word) (i:Nat):=z >>> (32*i) &&& 0xffffffff
theorem half_lt (z:Word) (i:Nat):(half z i).toNat < 2^32:=by
  rw [half,BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)
theorem top_eq (z:Word):XOp.shr.eval z 32=half z 1:=by
  change (z >>> 32)=(z >>> 32) &&& 0xffffffff
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt]
  have:=z.isLt; lia
theorem bottom_eq (z:Word):XOp.and.eval z 0xffffffff=half z 0:=by
  change z &&& 0xffffffff=(z >>> (0:Nat)) &&& 0xffffffff
  simp
theorem lane_even (M:Mem) (a i:Nat):lane M a (2*i)=half (rd M (a+i)) 0:=by
  simp only [lane,show 2*i/2=i by lia,show 2*i%2=0 by lia,half]
theorem lane_odd (M:Mem) (a i:Nat):lane M a (2*i+1)=half (rd M (a+i)) 1:=by
  simp only [lane,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega,half]
theorem unpack_spec (I:Array Word) (hi:Inv s.M) (h16:rd s.M 16=32)
    (h17:rd s.M 17=0xffffffff) (h20:rd s.M 20=toWord a)
    (ha:a < 2^64) (hb:64≤b) (he:b+1 < s.M.size) :
    let t:=semXIR I (unpack b) s
    rd t.M b=half (rd s.M a) 0∧rd t.M (b+1)=half (rd s.M a) 1 ∧
    rd t.M 20=toWord (a+1) ∧
    (∀ v,v≠19→v≠20→v≠b→v≠b+1→ rd t.M v=rd s.M v):=by
  have hm:256≤s.M.size:=hi.1
  have ho:rd s.M cOne=toWord 1:=hi.2 0 (by decide)
  simp only [unpack,semXIR,runPrims_cons,runPrims_nil,Prim.run,h20,toNat_toWord ha]
  refine ⟨?_,?_,?_,fun v h₁ h₂ h₃ h₄ => ?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [rd_set_self,rd_set_ne,h17,bottom_eq]
  · simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [rd_set_self,rd_set_ne,h16,top_eq]
  · simp (disch:=first | decide | ((try simp only [size_set,cOne]);omega))
      only [rd_set_self,rd_set_ne,h20,ho]
    exact toWord_add a 1
  · simp (disch:=omega) only [rd_set_ne]
def gather (b n:Nat):=serial (fun i => unpack (b+2*i)) n
theorem gather_wf (hb:64≤b) (n:Nat):WF (gather b n):=by
  induction n with
  | zero => simp [gather,serial,WF]
  | succ i ih =>
    exact ⟨ih,by simp [unpack,WF,Prim.dst];lia⟩
theorem gather_spec (I:Array Word) (hi:Inv s.M) (h16:rd s.M 16=32)
    (h17:rd s.M 17=0xffffffff) (h20:rd s.M 20=toWord a)
    (ha:2560≤a) (hu:a+n≤2^64) (hb:64≤b)
    (he:b+2*n≤2560) (hm:2560≤s.M.size) :
    let t:=semXIR I (gather b n) s
    rd t.M 20=toWord (a+n) ∧
    (∀ i,i < 2*n→ rd t.M (b+i)=lane s.M a i) ∧
    (∀ v,v≠19→v≠20→(v < b∨b+2*n≤v)→ rd t.M v=rd s.M v):=by
  induction n with
  | zero =>
    exact ⟨h20,fun i h => False.elim (by lia),fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let q:=semXIR I (gather b n) s
    obtain ⟨hw,hl,hf⟩:=ih (by lia) (by lia)
    have hq:Inv q.M:=inv_sem I (P:=gather b n) (s:=s) (gather_wf hb n) hi
    have hq16:rd q.M 16=32:=(hf _ (by decide) (by decide) (by lia)).trans h16
    have hq17:rd q.M 17=0xffffffff:=(hf _ (by decide) (by decide) (by lia)).trans h17
    have hs:b+2*n+1 < q.M.size:=by simp only [q,size_sem];lia
    obtain ⟨hx,hy,hz,ht⟩:=unpack_spec (b:=b+2*n) (a:=a+n) (s:=q) I hq hq16 hq17 hw
      (by lia) (by lia) hs
    have hr:rd q.M (a+n)=rd s.M (a+n):=hf _ (by lia) (by lia) (by lia)
    rw [hr] at hx hy
    rw [show gather b (n+1) = .seq (gather b n) (unpack (b+2*n)) from rfl,semXIR_seq]
    refine ⟨hz,?_,?_⟩
    · intro i h
      rcases lt_trichotomy i (2*n) with hlt|heq|hgt
      · exact (ht _ (by lia) (by lia) (by lia) (by lia)).trans (hl i hlt)
      · subst i; exact hx.trans (lane_even ..).symm
      · rw [show i=2*n+1 by lia,← Nat.add_assoc,lane_odd]; exact hy
    · intro v h₁ h₂ h₃
      exact (ht v h₁ h₂ (by lia) (by lia)).trans (hf v h₁ h₂ (by lia))
theorem unpackRow_spec (I:Array Word) (hi:Inv s.M) (h16:rd s.M 16=32)
    (h17:rd s.M 17=0xffffffff) (hr:r=6∨r=7)
    (hbase:rd s.M r=toWord a) (hstep:rd s.M (r+3)=toWord j)
    (ha:2560≤a) (hu:a+n≤2^64) (hb:64≤b)
    (he:b+2*n≤2560) (hm:2560≤s.M.size) :
    let t:=semXIR I (unpackRow r (r+3) b n) s
    rd t.M r=toWord (a+j) ∧
    (∀ i,i < 2*n→ rd t.M (b+i)=lane s.M a i) ∧
    (∀ v,v≠r→v≠19→v≠20→(v < b∨b+2*n≤v)→ rd t.M v=rd s.M v):=by
  let q:=semXIR I (.blk [.op .or 20 r r]) s
  have hq:Inv q.M:=inv_sem I (P:=.blk [.op .or 20 r r]) (s:=s)
    (by simp [WF,Prim.dst]) hi
  have hqF (v:Nat) (h:v≠20):rd q.M v=rd s.M v:=rd_set_ne (Ne.symm h)
  have hq20:rd q.M 20=toWord a:=by
    simp [q,semXIR,runPrims,Prim.run,XOp.eval,hbase,show 20 < s.M.size by lia]
  obtain ⟨hp,hl,hf⟩:=gather_spec (b:=b) (n:=n) (s:=q) I hq
    ((hqF _ (by decide)).trans h16) ((hqF _ (by decide)).trans h17) hq20 ha hu hb he
    (by simp only [q,size_sem];exact hm)
  let z:=semXIR I (gather b n) q
  have hz (v:Nat) (h₁:v≠19) (h₂:v≠20) (h₃:v < b∨b+2*n≤v) :
      rd z.M v=rd s.M v:=(hf v h₁ h₂ h₃).trans (hqF _ h₂)
  have hsz:r < z.M.size:=by simp only [z,q,size_sem];lia
  rw [unpackRow,semXIR_seq,semXIR_seq]
  change rd (z.M.setIfInBounds r (rd z.M r + rd z.M (r+3))) r=_∧_
  refine ⟨?_,?_,?_⟩
  · rw [rd_set_self hsz,hz r (by lia) (by lia) (by lia),
      hz (r+3) (by lia) (by lia) (by lia),hbase,hstep,toWord_add]
  · intro i h
    have heq:lane q.M a i=lane s.M a i:=by unfold lane; rw [hqF _ (by lia)]
    exact (rd_set_ne (show r≠b+i by lia)).trans ((hl i h).trans heq)
  · intro v h₀ h₁ h₂ h₃
    exact (rd_set_ne (Ne.symm h₀)).trans (hz _ h₁ h₂ h₃)
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateFetch
section SourceSeparateWide
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
noncomputable section
variable {M N:Mem} {s:St} {I:Array Word} {j n a b c r:Nat}
theorem half_xor (a b:Word) (i:Nat):half (a ^^^ b) i=half a i ^^^ half b i:=by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [half,BitVec.toNat_and,BitVec.toNat_xor,BitVec.toNat_ushiftRight,
    Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor]
  cases (0xffffffff:Word).toNat.testBit j <;> simp
theorem half_low (z:Word) (hz:z.toNat < 2^32):half z 0=z∧half z 1=0:=by
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [half,BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  · simp;exact hz
  · rw [Nat.div_eq_of_lt hz];rfl
theorem half_high (z:Word) (hz:z.toNat < 2^32) :
    half (z <<< 32) 0=0∧half (z <<< 32) 1=z:=by
  have hu:z.toNat * 2^32 < 2^64:=Nat.mul_lt_mul_of_pos_right hz (by decide:0 < 2^32)
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [half,BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hu]
  · simp
  · rw [Nat.mul_div_cancel _ (by decide),Nat.mod_eq_of_lt hz]
theorem packed_halves {x y:Word} (hx:x.toNat < 2^32) (hy:y.toNat < 2^32) :
    half (packed x y) 0=x∧half (packed x y) 1=y:=by
  simp only [packed,half_xor,(half_low x hx).1,(half_low x hx).2,(half_high y hy).1,
    (half_high y hy).2]
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp
def Loaded (M:Mem) (B:Nat→Nat→K):Prop :=
  ∀ i < 64,∀ j < 32,(rd M (Breg i j)).toNat < 2^32∧eval32 (rd M (Breg i j))=B i j
def Left (M:Mem) (A:Nat→K):Prop :=
  ∀ i < 64,(rd M (Areg i)).toNat < 2^32∧eval32 (rd M (Areg i))=A i
def Settings (M:Mem):Prop:=Prepared M∧rd M 16=32∧rd M 17=0xffffffff
def product (A:Nat→K) (B:Nat→Nat→K) (j:Nat) :=
  ∑ i:Fin 64,A i.val * B i.val j
variable {A:Nat→K} {B:Nat→Nat→K}
theorem Settings.move (h:Settings M) (hz:N.size=M.size)
    (hc : ∀ v,12≤v→v≤17→ rd N v=rd M v):Settings N:=by
  unfold Settings Prepared
  simp only [hz,hc 12 (by decide) (by decide),hc 13 (by decide) (by decide),
    hc 14 (by decide) (by decide),hc 15 (by decide) (by decide),
    hc 16 (by decide) (by decide),hc 17 (by decide) (by decide)]
  exact h
theorem Loaded.move (h:Loaded M B)
    (hc : ∀ v,512≤v→v < 2560→ rd N v=rd M v):Loaded N B:=by
  intro i hi j hj
  rw [hc _ (by unfold Breg;lia) (by unfold Breg;lia)]
  exact h _ hi _ hj
theorem Left.move (h:Left M A)
    (hc : ∀ v,64≤v→v < 128→ rd N v=rd M v):Left N A:=by
  intro i hi
  rw [hc _ (by unfold Areg;lia) (by unfold Areg;lia)]
  exact h _ hi
theorem dot_spec (ha:Left M A) (hb:Loaded M B) (hj:j < 32) :
    (dotValue M j).toNat < 2^32∧eval32 (dotValue M j)=product A B j:=by
  have hf:Fits M j 63:=fun i hi =>
    ⟨(ha i (by lia)).1,(hb i (by lia) j hj).1⟩
  obtain ⟨hr,he⟩:=accum_correct hf
  refine ⟨reduced_bound hr,?_⟩
  rw [dotValue,reduce_value,he,product]
  exact Finset.sum_congr rfl (fun i _ => congrArg₂ (· * ·)
    (ha i.val i.isLt).2 (hb i.val i.isLt j hj).2)
theorem packed_spec (ha:Left M A) (hb:Loaded M B) (hj:j < 16) :
    eval32 (half (packedValue M j) 0)=product A B (2*j) ∧
    eval32 (half (packedValue M j) 1)=product A B (2*j+1):=by
  have hl:=dot_spec ha hb (show 2*j < 32 by lia)
  have hh:=dot_spec ha hb (show 2*j+1 < 32 by lia)
  obtain ⟨h₀,h₁⟩:=packed_halves hl.1 hh.1
  rw [packedValue,h₀,h₁]
  exact ⟨hl.2,hh.2⟩
def Updated (M N:Mem) (c:Nat) (A:Nat→K) (B:Nat→Nat→K) (len:Nat) :=
  ∀ j < len,eval32 (lane N c j)=eval32 (lane M c j) + product A B j
theorem add_two (ha:Left M A) (hb:Loaded M B) (hj:j < 16)
    (ht:rd N (c+j)=rd M (c+j) ^^^ packedValue M j) :
    (eval32 (lane N c (2*j))=eval32 (lane M c (2*j)) + product A B (2*j)) ∧
    (eval32 (lane N c (2*j+1))=eval32 (lane M c (2*j+1)) + product A B (2*j+1)):=by
  obtain ⟨h₀,h₁⟩:=packed_spec ha hb hj
  rw [lane_even,lane_even,lane_odd,lane_odd,ht,half_xor,half_xor,eval32_xor,eval32_xor,h₀,h₁]
  exact ⟨rfl,rfl⟩
def Untouched (M N:Mem) (c n:Nat):Prop :=
  ∀ v,v≠cTmp→(v < 18∨21 < v)→(v < c∨c+n≤v)→ rd N v=rd M v
attribute [local irreducible] pair packedValue product accum
theorem serial_pair (I:Array Word) (hi:Inv s.M)
    (hs:Settings s.M) (hl:Left s.M A) (hr:Loaded s.M B)
    (hc:rd s.M 20=toWord c) (hlo:2560≤c) (hhi:c+n≤s.M.size)
    (h64:c+n≤2^64) (hn:n≤16) :
    let t:=semXIR I (serial pair n) s
    rd t.M 20=toWord (c+n)∧Untouched s.M t.M c n∧Updated s.M t.M c A B (2*n):=by
  induction n with
  | zero =>
    exact ⟨hc,fun _ _ _ _ => rfl,fun i h => False.elim (by lia)⟩
  | succ n ih =>
    obtain ⟨hq20,hf,hprev⟩:=ih (by lia) (by lia) (by lia)
    let q:=semXIR I (serial pair n) s
    have hmw:WF (serial pair n) :=
      (serial_kernel (n:=n) (fun j _ => pair_kernel j)).wf
    have hqi:Inv q.M:=inv_sem I (P:=serial pair n) (s:=s) hmw hi
    have hqz:q.M.size=s.M.size:=size_sem I _ _
    have hqs:=hs.move (N:=q.M) hqz (fun v hv hu => hf v (by unfold cTmp;lia) (by lia) (by lia))
    have hqa:=hl.move (N:=q.M) (fun v hv hu => hf v (by unfold cTmp;lia) (by lia) (by lia))
    have hqb:=hr.move (N:=q.M) (fun v hv hu => hf v (by unfold cTmp;lia) (by lia) (by lia))
    let t:=semXIR I (pair n) q
    obtain ⟨h20,he⟩:=pair_ok (I:=I) (s:=q) (a:=c+n) (j:=n) hqi hqs.1 hqs.2.1 hq20
      (by lia) (by lia) (by unfold regs;lia)
    have hhere:rd t.M (c+n)=rd q.M (c+n) ^^^ packedValue q.M n :=
      (he _ (by lia) (by lia) (by lia) (by lia) (by unfold cTmp;lia)).trans (ite_eq_left rfl)
    have hkeep (v:Nat) (hv:v≠cTmp) (hu:v < 18∨21 < v) (hneq:v≠c+n) :
        rd t.M v=rd q.M v :=
      (he v (by lia) (by lia) (by lia) (by lia) hv).trans (ite_eq_right hneq)
    rw [serial,semXIR_seq]
    refine ⟨h20,fun v hv hu hb => (hkeep v hv hu (by lia)).trans (hf _ hv hu (by lia)),?_⟩
    intro j hj
    by_cases ha:j < 2*n
    · have hL:lane t.M c j=lane q.M c j:=by
        unfold lane; rw [hkeep _ (by unfold cTmp;lia) (by lia) (by lia)]
      exact (congrArg eval32 hL).trans (hprev j ha)
    have hqL:lane q.M c j=lane s.M c j:=by
      unfold lane; rw [hf _ (by unfold cTmp;lia) (by lia) (by lia)]
    have hnew:=add_two (M:=q.M) (N:=t.M) (c:=c) (j:=n) hqa hqb (by lia) hhere
    rw [← hqL]
    rcases (show j=2*n∨j=2*n+1 by lia) with rfl|rfl
    · exact hnew.1
    · exact hnew.2
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateWide
section SourceHybridDecoderCopies
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Copies
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
variable {s t:St} {I:Array Word} {a b i j n:Nat} {M N:Mem}
def hold:=7519461376
def backup:=9667870720
def length:=772608
structure Shape (M:Mem) (a b:Nat):Prop where
  room:2^34≤M.size
  src:65536≤a
  dst:65536≤b
  srcmax:a+length≤2^34
  dstmax:b+length≤2^34
  apart:a+length≤b∨b+length≤a
def outside (i:Nat):=i≠4∧i≠201∧i≠5311∧i≠5316∧i≠5317∧i≠6052
theorem high (hi:65536≤ i):outside i:=by unfold outside;omega
structure Moving (M N:Mem) (a b n:Nat):Prop where
  inv:Inv N
  size:N.size=M.size
  one:rd N 3006=1
  src:rd N 5316=toWord (a+n)
  dst:rd N 5317=toWord (b+n)
  frame : ∀ i,outside i→(i < b∨b+n≤ i)→ rd N i=rd M i
  data : ∀ j,j < n→ rd N (b+j)=rd M (a+j)
attribute [local irreducible] semXIR entryK
theorem step (I:Array Word) (hl:Shape M a b) (hn:n < length)
    (h:Moving M s.M a b n) :
    Moving M (decS 201 (semXIR I Save.z0.ir s)).M a b (n+1):=by
  obtain ⟨hm,ha,hb,hu,hv,hdis⟩:=hl
  let u:=semXIR I (.load 6052 5316) s
  let v:=semXIR I (.store 5317 6052) u
  let w:=semXIR I (.blk [.op .add 5316 5316 3006,.op .add 5317 5317 3006]) v
  let y:=decS 201 w
  have hh:=h.size
  have hu':Inv u.M:=inv_sem I (by simp +decide [WF]) h.inv
  have hv':Inv v.M:=inv_sem I (by simp +decide [WF]) hu'
  have hw':Inv w.M:=inv_sem I (by simp +decide [WF]) hv'
  have hs:u.M.size=M.size:=(size_sem ..).trans h.size
  have hm':v.M.size=M.size:=(size_sem ..).trans hs
  have hval:rd u.M 6052=rd M (a+n):=by
    unfold u
    rw [semXIR]
    dsimp only
    rw [rd_set_self (by lia),h.src,toNat_toWord (by lia)]
    exact h.frame _ (high (by lia)) (by lia)
  have hup {i:Nat} (hi:i≠6052):rd u.M i=rd s.M i:=by
    unfold u;rw [semXIR];exact rd_set_ne (Ne.symm hi)
  have hu5:rd u.M 5317=toWord (b+n):=(hup (by decide)).trans h.dst
  have hw {i:Nat} (hi:i≠4) (hj:i≠6052) :
      rd v.M i=if i=b+n then rd M (a+n) else rd s.M i:=by
    unfold v;rw [semXIR]
    exact (rd_storeM hu' (v:=6052) hu5 (by unfold regs;lia) (by lia) (by lia)
      (by decide) (by decide) hi).trans
        (congrArg₂ (fun z t => if i=b+n then z else t) hval (hup hj))
  have h6:rd v.M 5316=toWord (a+n):=by rw [hw (by decide) (by decide),ite_eq_right (by lia),h.src]
  have h7:rd v.M 5317=toWord (b+n):=by rw [hw (by decide) (by decide),ite_eq_right (by lia),h.dst]
  have h1:rd v.M 3006=1:=by rw [hw (by decide) (by decide),ite_eq_right (by lia),h.one]
  have hx {i:Nat} (hi:outside i):rd y.M i=rd v.M i:=by
    obtain ⟨_,h2,_,h3,h4,_⟩:=hi
    unfold y w
    rw [rd_decS (Ne.symm h2),semXIR]
    simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h3),rd_set_ne (Ne.symm h4)]
  simp only [Save.z0,Op.ir,semXIR_seq]
  change Moving M y.M _ _ _
  refine ⟨Lvm.X.inv_decS hw' (by decide),(size_decS ..).trans ((size_sem ..).trans hm'),
    (hx (by simp +decide [outside])).trans h1,?_,?_,?_,?_⟩
  · unfold y w;rw [rd_decS (by decide),semXIR]
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h6,h1,XOp.eval]
    exact toWord_add (a+n) 1
  · unfold y w;rw [rd_decS (by decide),semXIR]
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h7,h1,XOp.eval]
    exact toWord_add (b+n) 1
  · intro i hi hj
    rw [hx hi,hw hi.1 hi.2.2.2.2.2,ite_eq_right (by lia)]
    exact h.frame i hi (by lia)
  · intro j hj
    have hi:=high (show 65536≤b+j by lia)
    rw [hx hi,hw hi.1 hi.2.2.2.2.2]
    by_cases hj':j=n
    · subst j; rw [ite_eq_left rfl]
    rw [ite_eq_right (by lia)]
    exact h.data j (by lia)
def registers (a b:Nat) (set:Bool) :=
  (if set then [Prim.const 3006 1] else []) ++
    [Prim.const 5316 (toWord a),.const 5317 (toWord b),.const 5311 (toWord length)]
def copy (a b:Nat) (set:Bool):=Op.seq (.block (registers a b set)) (.repeatK 201 5311 length Save.z0)
theorem run (I:Array Word) (hl:Shape s.M a b) (hi:Inv s.M)
    (set:Bool) (h1:set=false→ rd s.M 3006=1) :
    let u:=semXIR I (copy a b set).ir s
    u.M.size=s.M.size∧Inv u.M ∧
    (∀ i,outside i→(set=true→i≠3006)→(i < b∨b+length≤ i)→ rd u.M i=rd s.M i) ∧
    (∀ j,j < length→ rd u.M (b+j)=rd s.M (a+j)):=by
  let x:=if set then semXIR I (.blk [.const 3006 1]) s else s
  let t:=semXIR I (.blk [.const 5316 (toWord a),.const 5317 (toWord b),.const 5311 (toWord length)]) x
  let v:=entryK 201 5311 (toWord length) t.M
  have hm:=hl.room
  have hs:x.M.size=s.M.size:=by unfold x;split;exact size_sem ..;rfl
  have hx:Inv x.M:=by unfold x;split;exact inv_sem _ (by simp +decide [WF]) hi;exact hi
  have hx1:rd x.M 3006=1:=by
    cases set
    · exact h1 rfl
    simp only [x,ite_true,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by lia:3006 < s.M.size)]
  have hfx (i:Nat) (he:i≠3006):rd x.M i=rd s.M i:=by
    unfold x
    split
    · rw [semXIR,runPrims_cons,runPrims_nil,Prim.run]
      exact rd_set_ne (Ne.symm he)
    · rfl
  have ht:Inv t.M:=inv_sem _ (by simp +decide [WF,Prim.dst]) hx
  have hct:rd t.M 5311=toWord length:=by
    unfold t
    simp (disch:=first | decide | ((try simp only [size_set]);omega))
      only [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
  have hf (i:Nat) (ho:outside i):rd v i=rd x.M i:=by
    obtain ⟨h4,h2,h3,h6,h7,_⟩:=ho
    unfold v t
    rw [entryK_frame _ (Ne.symm h2) (Ne.symm h4),semXIR]
    simp only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h3),rd_set_ne (Ne.symm h6),rd_set_ne (Ne.symm h7)]
  have hi0:Moving x.M v a b 0:=by
    refine ⟨Lvm.X.inv_entryK ht (by decide),(size_entryK ..).trans (size_sem ..),
      (hf _ (by simp +decide [outside])).trans hx1,?_,?_,fun i hi _ => hf i hi,by simp⟩
    all_goals
      unfold v t
      rw [entryK_frame _ (by decide) (by decide),semXIR]
      simp (disch:=first | decide | ((try simp only [size_set]);omega))
        only [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,Nat.add_zero]
  have hlx:Shape x.M a b:=⟨hs.symm ▸ hm,hl.src,hl.dst,hl.srcmax,hl.dstmax,hl.apart⟩
  have hh:=Lvm.X.loopK_run I (c:=201) Save.z0.ir (fun n s => Moving x.M s.M a b n)
    t ht (by decide) (by decide) (by decide) hct (by decide) hi0 (fun j s hj h => step I hlx hj h)
  have he:semXIR I (XIR.blk (registers a b set)) s=t:=by
    cases set <;> simp only [registers,t,x,semXIR,List.cons_append,List.nil_append,
      runPrims_cons,runPrims_nil,Bool.false_eq_true,ite_true,ite_false]
  simp only [copy,Op.ir,semXIR_seq,he]
  refine ⟨hh.size.trans hs,hh.inv,fun i ho he hj => (hh.frame i ho hj).trans (by by_cases ht:set=true; exact hfx i (he ht); simp [x,ht]),?_⟩
  intro j hj
  exact (hh.data j hj).trans (hfx _ (by have:=hl.src;lia))
theorem save (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) :
    let u:=semXIR I Save.saveHeld.ir s
    Inv u.M∧(∀ i,65536≤ i→(i < backup∨backup+length≤ i)→ rd u.M i=rd s.M i) ∧
      ∀ j,j < length→ rd u.M (backup+j)=rd s.M (hold+j):=by
  have h:=run I (a:=hold) (b:=backup) ⟨hs,by decide,by decide,by decide,by decide,by decide⟩ hi true
    (by simp)
  exact ⟨h.2.1,fun i h1 h2 => h.2.2.1 _ (high h1) (by intro;omega) h2,h.2.2.2⟩
theorem restore (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size) (h1:rd s.M 3006=1) :
    let u:=semXIR I (copy backup hold false).ir s
    Inv u.M∧(∀ i,outside i→(i < hold∨hold+length≤ i)→ rd u.M i=rd s.M i) ∧
      ∀ j,j < length→ rd u.M (hold+j)=rd s.M (backup+j):=by
  have h:=run I (a:=backup) (b:=hold) ⟨hs,by decide,by decide,by decide,by decide,by decide⟩ hi false
    (fun _ => h1)
  refine ⟨h.2.1,?_,h.2.2.2⟩
  intro i hi hj
  exact h.2.2.1 _ hi (by simp) hj
end Lvm6.Hybrid.Decoder.Walk.Dense.Copies
end SourceHybridDecoderCopies
section SourceHybridDecoderSegments
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
variable {M N:Mem} {s:St}
variable {A:Fin 84186→Fin 65536→H} {y:Fin 75→Fin 84186→H} {w:Fin 18650→Fin 12→H}
theorem positions (i:Fin 84186) :
    atRow i < 68090∨68096≤atRow i∧atRow i < 84192:=by unfold atRow;split <;> omega
def Active (i:Nat):Prop :=
    (matrixBase≤ i∧i < matrixBase+84192*32768) ∨
    (rhsBase≤ i∧i < rhsBase+84192*48) ∨
    (probeBase≤ i∧i < probeBase+18650*12)
theorem Active.bounded {i:Nat} (h:Active i):65536≤ i∧i < Copies.backup:=by
  unfold Active rhsBase matrixBase probeBase at h
  unfold Copies.backup
  omega
theorem Source.restrict (h:Source M A y w)
    (hf : ∀ i,Active i→ rd N i=rd M i):Source N A y w:=by
  refine ⟨?_,?_,?_⟩
  · intro i j
    refine Eq.trans ?_ (h.1 i j)
    have hi:=positions i
    unfold lane
    rw [hf _ (Or.inl (by lia))]
  · intro l i
    refine Eq.trans ?_ (h.2.1 l i)
    have hi:=positions i
    unfold lane
    rw [hf _ (Or.inr (Or.inl (by lia)))]
  · intro i j
    rw [hf _ (Or.inr (Or.inr (by lia)))]
    exact h.2.2 i j
def Backed (M:Mem) (y:Fin 75→Fin 84186→H):Prop :=
  ∀ (l:Fin 75) (i:Fin 84186),68090≤ i.val →
    eval32 (lane M (Copies.backup + 48*(i.val-68090)) l.val)=embed (y l i)
theorem save_source (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h:Source s.M A y w) :
    let u:=semXIR I Save.saveHeld.ir s
    Inv u.M∧2^34≤u.M.size∧Source u.M A y w∧Backed u.M y:=by
  have hm:=Copies.save I hi hs
  refine ⟨hm.1,(size_sem ..).symm ▸ hs,
    h.restrict (fun i ha => hm.2.1 i ha.bounded.1 (Or.inl ha.bounded.2)),?_⟩
  intro l i hle
  refine Eq.trans ?_ (h.2.1 l i)
  have hg:=hm.2.2 (48*(i.val-68090)+l.val/2) (by unfold Copies.length;lia)
  unfold lane
  rw [Nat.add_assoc,hg,show Copies.hold + (48 * (i.val - 68090) + l.val / 2) =
    rhsBase + 48 * atRow i + l.val / 2 by unfold Copies.hold rhsBase atRow;split <;> lia]
theorem restore_source (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (h1:rd s.M 3006=1) (hb:Backed s.M y)
    (ht : ∀ (l:Fin 75) (i:Fin 84186),i.val < 68090 →
      eval32 (lane s.M (rhsBase + 48*atRow i) l.val)=embed (y l i)) :
    let u:=semXIR I (Copies.copy Copies.backup Copies.hold false).ir s
    ∀ (l:Fin 75) (i:Fin 84186),
      eval32 (lane u.M (rhsBase + 48*atRow i) l.val)=embed (y l i):=by
  have hm:=Copies.restore I hi hs h1
  dsimp only
  intro l i
  by_cases hle:68090≤ i.val
  · refine Eq.trans ?_ (hb l i hle)
    have hg:=hm.2.2 (48*(i.val-68090)+l.val/2) (by unfold Copies.length;lia)
    unfold lane
    rw [show rhsBase + 48 * atRow i + l.val / 2 =
      Copies.hold + (48 * (i.val - 68090) + l.val / 2) by unfold Copies.hold rhsBase atRow;split <;> lia,
      hg,Nat.add_assoc]
  · refine Eq.trans ?_ (ht l i (by lia))
    unfold lane
    rw [hm.2.1 _ (Copies.high (by unfold rhsBase;lia)) (Or.inl (by unfold Copies.hold rhsBase atRow;split <;> lia))]
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderSegments
section SourceHybridDecoderFills
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Fills
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR entryK
variable {s t:St} {M N:Mem} {I:Array Word} {b n a c k j i:Nat}
structure Stage (M:Mem) (P:Mem→Nat→Prop) (ok:Nat→Prop)
    (f:Nat→Word) (b n:Nat) (N:Mem):Prop where
  inv:Inv N
  size:N.size=M.size
  step:P N n
  frame : ∀ i,ok i→(i < b∨b+n≤ i)→ rd N i=rd M i
  data : ∀ j,j < n→ rd N (b+j)=f j
def Changes (M N:Mem) (ok:Nat→Prop) (a:Nat) (v:Word):Prop :=
    ∀ i,ok i→ rd N i=if i=a then v else rd M i
theorem transfer (I:Array Word) (p:Op)
    (P:Mem→Nat→Prop) (ok:Nat→Prop) (f:Nat→Word)
    (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hlo:65536≤b) (_hhi:b+n≤2^34)
    (hc:4 < c) (hr:c < regs) (ha:a≠c) (ha4:a≠4)
    (hn:rd s.M a=toWord n) (hk:n≤k) (hk':k < 2^64)
    (ho : ∀ i,ok i→i≠4∧i≠c)
    (hh : ∀ i,65536≤ i→ ok i)
    (init:P s.M 0)
    (pres : ∀ {M N:Mem} {j},(∀ i,i≠4→i≠c→ rd N i=rd M i)→P M j→P N j)
    (body : ∀ {t:St} {j},j < n→Inv t.M→2^34≤t.M.size→P t.M j →
       let u:=semXIR I p.ir t
       Inv u.M∧P u.M (j+1)∧Changes t.M u.M ok (b+j) (f j)) :
    let u:=semXIR I (.loopK c a (toWord k) p.ir) s
    Stage s.M P ok f b n u.M:=by
  apply loopK_runLe I p.ir (fun j u => Stage s.M P ok f b j u.M) s hi hc hr ha ha4 hn hk hk'
  · refine ⟨inv_entryK hi hc,size_entryK ..,pres ?_ init,?_,by simp⟩
    · intro i h4 he
      exact entryK_frame _ (Ne.symm he) (Ne.symm h4)
    · intro i ho' _
      exact entryK_frame _ (Ne.symm (ho i ho').2) (Ne.symm (ho i ho').1)
  · intro j t hj h
    obtain ⟨hv,hp,hf⟩:=body hj h.inv (h.size.symm ▸ hs) h.step
    refine ⟨inv_decS hv hc.le,(size_decS ..).trans ((size_sem ..).trans h.size),pres ?_ hp,?_,?_⟩
    · intro i _ he
      exact rd_decS (Ne.symm he) _
    · intro i h' h1
      rw [rd_decS (Ne.symm (ho i h').2),hf i h',ite_eq_right (by lia)]
      exact h.frame i h' (by lia)
    · intro i h'
      have hg:=hh (b+i) (by lia)
      rw [rd_decS (Ne.symm (ho _ hg).2),hf _ hg]
      by_cases h':i=j
      · subst i; rw [ite_eq_left rfl]
      rw [ite_eq_right (by lia)]
      exact h.data i (by lia)
def InitID (M:Mem) (j:Nat):=rd M 6027=toWord (9672065024+j)∧rd M 6080=toWord j∧rd M 3006=1
def IDok (i:Nat):=i≠4∧i≠201∧i≠6027∧i≠6080∧i≠6085
theorem ids (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hn:rd s.M 6085=toWord 68096) (hj:InitID s.M 0) :
    let u:=semXIR I (.loopK 201 6085 (toWord 68096) Solve.z0.ir) s
    Stage s.M InitID IDok toWord 9672065024 68096 u.M:=by
  apply transfer I Solve.z0 InitID IDok toWord hi hs (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hn (by decide) (by decide)
    (fun i h => ⟨h.1,h.2.1⟩) (fun i he => by unfold IDok;lia) hj
  · intro M N j hf hp
    unfold InitID
    simp only [hf 6027 (by decide) (by decide),hf 6080 (by decide) (by decide),hf 3006 (by decide) (by decide)]
    exact hp
  · intro t j hj hi hs h
    let x:=semXIR I (.store 6027 6080) t
    have hx:Inv x.M:=inv_sem I (by simp +decide [WF]) hi
    have hsize:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
    have hw (i:Nat) (he:i≠4) :
        rd x.M i=if i=9672065024+j then toWord j else rd t.M i:=by
      unfold x;rw [semXIR]
      exact (rd_storeM hi (v:=6080) h.1 (by unfold regs;lia) (by lia) (by lia)
        (by decide) (by decide) he).trans
          (congrArg (fun v => if i=9672065024+j then v else rd t.M i) h.2.1)
    have hh:InitID x.M j:=by
      unfold InitID
      rw [hw 6027 (by decide),ite_eq_right (by lia),hw 6080 (by decide),ite_eq_right (by lia),
        hw 3006 (by decide),ite_eq_right (by lia)]
      exact h
    rw [Solve.z0,Op.ir,semXIR_seq]
    refine ⟨inv_sem I (by simp +decide [Op.ir,WF]) hx,?_,?_⟩
    · change InitID (semXIR I (.blk _) x).M _
      unfold InitID
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,XOp.eval,hh.1,hh.2.1,hh.2.2]
      exact ⟨toWord_add _ 1,toWord_add _ 1,trivial⟩
    · intro i hg
      obtain ⟨h4,_,ha,hb,hc⟩:=hg
      simp only [Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
        rd_set_ne (Ne.symm ha),rd_set_ne (Ne.symm hb),rd_set_ne (Ne.symm hc)]
      simpa only [x,semXIR] using hw i h4
def Zero (a:Nat) (M:Mem) (j:Nat):=rd M 6322=toWord (a+j)∧rd M 3015=0∧rd M 3006=1
def ZeroOK (i:Nat):=i≠4∧i≠201∧i≠6322∧i≠6323
theorem clear (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ha:65536≤a) (hu:a+n≤2^34) (hbound:n≤196608)
    (hn:rd s.M 6323=toWord n) (hj:Zero a s.M 0) :
    let u:=semXIR I (.loopK 201 6323 (toWord 196608) Solve.z3.ir) s
    Stage s.M (Zero a) ZeroOK (fun _ => 0) a n u.M:=by
  apply transfer I Solve.z3 (Zero a) ZeroOK (fun _ => 0) hi hs ha hu
    (by decide) (by decide) (by decide) (by decide) hn hbound (by decide)
    (fun i h => ⟨h.1,h.2.1⟩) (fun i he => by unfold ZeroOK;lia) hj
  · intro M N j hf hp
    unfold Zero
    simp only [hf 6322 (by decide) (by decide),hf 3015 (by decide) (by decide),hf 3006 (by decide) (by decide)]
    exact hp
  · intro t j hj hi hs h
    let x:=semXIR I (.store 6322 3015) t
    have hx:Inv x.M:=inv_sem I (by simp +decide [WF]) hi
    have hsize:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
    have hw (i:Nat) (he:i≠4) :
        rd x.M i=if i=a+j then 0 else rd t.M i:=by
      unfold x;rw [semXIR]
      exact (rd_storeM hi (v:=3015) h.1 (by unfold regs;lia) (by lia) (by lia)
        (by decide) (by decide) he).trans
          (congrArg (fun v => if i=a+j then v else rd t.M i) h.2.1)
    have hh:Zero a x.M j:=by
      unfold Zero
      rw [hw 6322 (by decide),ite_eq_right (by lia),hw 3015 (by decide),ite_eq_right (by lia),
        hw 3006 (by decide),ite_eq_right (by lia)]
      exact h
    rw [Solve.z3,Op.ir,semXIR_seq]
    refine ⟨inv_sem I (by simp +decide [Op.ir,WF]) hx,?_,?_⟩
    · change Zero a (semXIR I (.blk _) x).M _
      unfold Zero
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,XOp.eval,hh.1,hh.2.1,hh.2.2]
      exact ⟨toWord_add _ 1,trivial,trivial⟩
    · intro i hg
      obtain ⟨h4,_,ha,hb⟩:=hg
      simp only [Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm ha),rd_set_ne (Ne.symm hb)]
      simpa only [x,semXIR] using hw i h4
def Pad (a:Nat) (M:Mem) (j:Nat):=rd M 6326=toWord (a+j)∧rd M 3015=0∧rd M 3006=1
def PadOK (i:Nat):=i≠4∧i≠202∧i≠6326∧i≠6321
theorem pad (I:Array Word) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (ha:65536≤a) (hu:a+11≤2^34)
    (hn:rd s.M 6321=toWord 10) (hj:Pad a s.M 0) :
    let u:=semXIR I (.loopK 202 6321 (toWord 10) Solve.z1.ir) s
    Stage s.M (Pad a) PadOK (fun _ => 0) (a+1) 10 u.M:=by
  apply transfer (b:=a+1) (n:=10) I Solve.z1 (Pad a) PadOK (fun _ => 0) hi hs (by lia) hu
    (by decide) (by decide) (by decide) (by decide) hn (by decide) (by decide)
    (fun i h => ⟨h.1,h.2.1⟩) (fun i he => by unfold PadOK;lia) hj
  · intro M N j hf hp
    unfold Pad
    simp only [hf 6326 (by decide) (by decide),hf 3015 (by decide) (by decide),hf 3006 (by decide) (by decide)]
    exact hp
  · intro t j hj hi hs h
    let x:=semXIR I (.blk [.op .add 6326 6326 3006]) t
    let v:=semXIR I (.store 6326 3015) x
    have hx:Inv x.M:=inv_sem I (by simp +decide [WF]) hi
    have hv:Inv v.M:=inv_sem I (by simp +decide [WF]) hx
    have hsize:2^34≤x.M.size:=(size_sem ..).symm ▸ hs
    have hp:rd x.M 6326=toWord (a+1+j):=by
      unfold x
      simp only [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self (by lia:6326 < t.M.size),
        XOp.eval,h.1,h.2.2]
      rw [show a+1+j=a+j+1 by lia]
      exact toWord_add _ 1
    have hfx (i:Nat) (he:i≠6326):rd x.M i=rd t.M i:=by
      unfold x
      simp only [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm he)]
    have hw (i:Nat) (he:i≠4) :
        rd v.M i=if i=a+1+j then 0 else rd x.M i:=by
      unfold v;rw [semXIR]
      exact (rd_storeM hx (v:=3015) hp (by unfold regs;lia) (by lia) (by lia)
        (by decide) (by decide) he).trans
          (congrArg (fun v => if i=a+1+j then v else rd x.M i) ((hfx 3015 (by decide)).trans h.2.1))
    have hh:Pad a v.M (j+1):=by
      unfold Pad
      rw [hw 6326 (by decide),ite_eq_right (by lia),hw 3015 (by decide),ite_eq_right (by lia),
        hw 3006 (by decide),ite_eq_right (by lia),hp,hfx 3015 (by decide),hfx 3006 (by decide)]
      exact ⟨by rw [show a+1+j=a+(j+1) by lia],h.2⟩
    simp only [Solve.z1,Op.ir,semXIR_seq]
    refine ⟨inv_sem I (by simp +decide [WF]) hv,?_,?_⟩
    · change Pad a (semXIR I (.blk _) v).M _
      unfold Pad
      simp (disch:=decide) only [semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
      exact hh
    · intro i hg
      obtain ⟨h4,_,h6,h1⟩:=hg
      have ht:=hw i h4
      rw [hfx i h6] at ht
      simpa only [Op.ir,v,x,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h1)] using ht
end Lvm6.Hybrid.Decoder.Walk.Dense.Fills
end SourceHybridDecoderFills
section SourceHybridDecoderCounted
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
theorem entry_limit {c n m k:Nat} {M:Mem} (hi:Inv M)
    (hc:4 < c) (hr:c < regs) (hn:n≠c) (h4:n≠4) (hN:rd M n=toWord m)
    (hm:m < 2^64) (hk:k < 2^64) :
    rd (entryK c n (toWord k) M) c=toWord (min m k):=by
  by_cases h:m≤k
  · rw [min_eq_left h]
    exact entryK_min hi hc hr hn h4 hN h hk
  rw [min_eq_right (by lia)]
  have hs:=hi.1
  unfold entryK
  dsimp only
  have h1:rd (M.setIfInBounds c (toWord k)) n=toWord m :=
    (rd_set_ne (Ne.symm hn)).trans hN
  have h2:rd (M.setIfInBounds c (toWord k)) c=toWord k :=
    rd_set_self (by lia)
  have hl:XOp.ltu.eval (toWord m) (toWord k)=0:=by
    simp only [XOp.eval,(toWord_lt_toWord hm hk)]
    exact ite_eq_right (by lia)
  have h3:rd ((M.setIfInBounds c (toWord k)).setIfInBounds cTmp 0) cTmp=0 :=
    rd_set_self (by simp only [cTmp,size_set];unfold regs at hs;lia)
  rw [h1,h2,hl,h3,ite_eq_left rfl,rd_set_ne (by unfold cTmp;lia),h2]
theorem count_limit (I:Array Word) {c n m k:Nat} (b:XIR) (P:Nat→St→Prop) (s:St)
    (hi:Inv s.M) (hc:4 < c) (hr:c < regs) (hn:n≠c) (h4:n≠4)
    (hN:rd s.M n=toWord m) (hm:m < 2^64) (hk:k < 2^64)
    (h0:P 0 ⟨entryK c n (toWord k) s.M,s.o⟩)
    (hs : ∀ j t,j < min m k→P j t→P (j+1) (decS c (semXIR I b t))) :
    P (min m k) (semXIR I (.loopK c n (toWord k) b) s):=by
  have e:semXIR I (.loopK c n (toWord k) b) s =
      iterL (semXIR I b) c (min m k) ⟨entryK c n (toWord k) s.M,s.o⟩:=by
    simp only [semXIR,entry_limit hi hc hr hn h4 hN hm hk,toNat_toWord (lt_of_le_of_lt (min_le_right m k) hk)]
  rw [e]
  simpa using iterL_ind P hs (min m k) 0 _ (by lia) h0
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderCounted
