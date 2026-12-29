import Lvm6XExt
import LvmVEqCodec
import Lvm6WhirBack
import Lvm6XDescProg
import Lvm6AsmSpec
import LvmCertSGood

-- Lvm6XFront.lean
section
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm Lvm.X Lvm.FS
theorem length_lensD:lensD.length=P17.qS - 1:=by
  rw [lensD_blocks]; decide +kernel
theorem walk_snd_mem : ∀ (u:ℕ) (l:List ℕ),∀ x∈walk u l,x.2∈l
  | _,[],_,hx => by cases hx
  | u,len :: r,x,hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (walk_snd_mem _ r x hx)
theorem childFits6 (q:Stack):(child6 q).Fits:=by
  unfold child6 leftOf6 Signed.Fits
  refine ⟨?_,?_,?_,(stW q _).isLt,by simp [sigOf],by simp [sigOf]⟩
  · show (reassemble6 leafLsD (readTrace6 lensD fun u => stW q (45 * 2 ^ 16 + u))).data.size < 2 ^ 64
    rw [← Array.length_toList,reassemble6_words _ leafLsD lensD (fun l h => (lensOK l h).1),
      wordsBytes_length,segOut_length,pLen]
    norm_num
  · simp only [readTrace6,List.length_cons,List.length_map,length_walk,length_lensD,P17]
    norm_num
  · intro e he
    simp only [readTrace6,List.mem_cons,List.mem_map] at he
    rcases he with rfl | ⟨x,hx,rfl⟩
    · simp only [q0Ent,bArr_size,List.length_drop,wordBytes,enc64_length]
      norm_num
    · have:=(lensOK _ (walk_snd_mem _ _ x hx)).2
      simp only [entAt,bArr_size,wordsBytes_length,length_wsAt]
      omega
theorem ofLE_take (l:List UInt8) : ∀ n,ofLE (l.take n) = ∑ i∈Finset.range n,(l.getD i 0).toNat * 256 ^ i:=by
  induction l with
  | nil => intro n; simp [ofLE]
  | cons a r ih =>
    intro n
    cases n with
    | zero => simp [ofLE]
    | succ n =>
      rw [List.take_succ_cons,Finset.sum_range_succ',ofLE,List.foldr_cons,← ofLE,ih n,Finset.mul_sum]
      simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,mul_one,pow_succ]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
theorem getD_drop' (l:List UInt8) (m k:ℕ):(l.drop m).getD k 0=l.getD (m + k) 0:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
theorem getD_take' (l:List UInt8) {n k:ℕ} (h:k < n):(l.take n).getD k 0=l.getD k 0:=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,h,ite_true]
theorem packBytes_getElem (l:List UInt8) (j:ℕ) (hj:j < (packBytes l).length) :
    (packBytes l)[j]=toWord (∑ i∈Finset.range 8,(l.getD (8 * j + i) 0).toNat * 256 ^ i):=by
  simp only [packBytes,List.getElem_map,List.getElem_range,ofLE_take,getD_drop']
theorem toNat_rdU64' (x:List UInt8) (o:ℕ) :
    (rdU64 x o).toNat = ∑ i∈Finset.range 8,(x.getD (o + i) 0).toNat * 256 ^ i:=by
  show (Lvm.FS.kOfBytes (x.drop o)).toBitVec.toNat=_
  rw [Lvm.VEq.toNat_kOfBytes,Fin.sum_univ_eq_sum_range (fun i => ((x.drop o).getD i 0).toNat * 256 ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [getD_drop']
section Tape
variable {c:Digest} {π:Proof} {L:Log} {H j:ℕ}
theorem tape_word (hH:8 * (j + 1)≤π.size) :
    (extractorInput c π L).toArray.getD (5 + j) 0 =
      toWord (∑ i∈Finset.range 8,(π.data.toList.getD (8 * j + i) 0).toNat * 256 ^ i):=by
  have hj:j < (π.size + 7) / 8:=by omega
  rw [getD_toArray,tape_getD_proof c π L hj,packBytes_getElem]
theorem tape_u64 {o:ℕ} (ho:o % 8=0) (hoH:o + 8≤H) (hH:H≤π.size) :
    (extractorInput c π L).toArray.getD (5 + o / 8) 0=toWord (rdU64 (π.data.toList.take H) o).toNat:=by
  rw [tape_word (by omega),toNat_rdU64']
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getD_take' _ (by omega),show 8 * (o / 8) + i=o + i by omega]
theorem getD_rdD (x:List UInt8) (o:ℕ) {k:ℕ} (hk:k < 32):(rdD x o).toList.getD k 0=x.getD (o + k) 0:=by
  rw [rdD,Lvm.FS.dg,Vector.toList_ofFn,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp only [hk,dite_true,Option.getD_some]
  rw [getD_drop']
theorem tape_digest {o:ℕ} (ho:o % 8=0) (hoH:o + 32≤H) (hH:H≤π.size) {i:ℕ} (hi:i < 4) :
    (extractorInput c π L).toArray.getD (5 + o / 8 + i) 0 =
      (packBytes (rdD (π.data.toList.take H) o).toList).getD i 0:=by
  have hl:(rdD (π.data.toList.take H) o).toList.length=32:=by simp
  have hp:i < (packBytes (rdD (π.data.toList.take H) o).toList).length:=by rw [packBytes_length,hl]; omega
  rw [List.getD_eq_getElem _ _ hp,packBytes_getElem,show 5 + o / 8 + i=5 + (o / 8 + i) by omega,
    tape_word (by omega)]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [getD_rdD _ _ (by omega),getD_take' _ (by omega),show 8 * (o / 8 + i) + k=o + (8 * i + k) by omega]
end Tape
theorem Ex_hdr {prog:Shape→Digest→List UInt8→LeanVM.Protocol.Compile.VerifierProgram Bool} {vk:Digest}
    {c:Digest} {π:Proof} {L:Log} {x:List UInt8} {h:List LeanVM.Protocol.Compile.Ev}
    (hE:(schemeOf prog P17 vk).Ex (fun _ x h => (x,h)) c π L=some (x,h)) :
    x=π.data.toList.take (V.hdrLen (toV P17))∧V.hdrLen (toV P17)≤π.size:=by
  unfold Scheme.Ex at hE
  have hh:(schemeOf prog P17 vk).hdr π=V.hdr6 (toV P17) π:=rfl
  rw [hh] at hE
  by_cases hs:V.hdrLen (toV P17)≤π.size
  · rw [V.hdr6,if_pos hs] at hE
    refine ⟨?_,hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀,-,hE⟩:=Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁,-,hE⟩:=Option.bind_eq_some_iff.mp hE
    obtain ⟨r,-,hr⟩:=Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6,if_neg hs] at hE
    cases hE
theorem hdrTape6 {prog:Shape→Digest→List UInt8→LeanVM.Protocol.Compile.VerifierProgram Bool} {vk:Digest}
    (c:Digest) (π:Proof) (L:Log) (x:List UInt8) (h:List LeanVM.Protocol.Compile.Ev)
    (hE:(schemeOf prog P17 vk).Ex (fun _ x h => (x,h)) c π L=some (x,h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17 x):=by
  obtain ⟨rfl,hH⟩:=Ex_hdr hE
  have h136:136≤V.hdrLen (toV P17):=by simp only [V.hdrLen]; omega
  refine ⟨?_,?_,fun i hi => ?_,?_⟩
  · exact tape_u64 (o:=8) (by norm_num) (by omega) hH
  · exact tape_u64 (o:=16) (by norm_num) (by omega) hH
  · exact tape_digest (o:=24) (by norm_num) (by omega) hH hi
  · have hl:(packBytes (hdrView P17 (π.data.toList.take (V.hdrLen (toV P17)))).c'.toList).length=4:=by
      rw [packBytes_length,Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map,List.length_range,hl]) fun i h1 h2 => ?_
    rw [List.getElem_map,List.getElem_range,← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o:=56) (by norm_num) (by omega) hH (by simpa using h1)
theorem SFront6.ofOpen {prog:Shape→Digest→List UInt8→LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk:Digest} {R:Digest→Wit→Prop} {K:KCert (schemeOf prog P17 vk) R} {I:OpeningIface} {descX:XIR}
    {G:List UInt8→List LeanVM.Protocol.Compile.Ev→Prop}
    (len : ∀ c π L,Avail K c π L→π.size=pz6)
    (goodL : ∀ c π L,Avail K c π L → ∀ x h,(schemeOf prog P17 vk).Ex (fun _ x h => (x,h)) c π L=some (x,h) →
      G x h)
    (descends : ∀ c π L x h,(schemeOf prog P17 vk).Ex (fun _ x h => (x,h)) c π L=some (x,h) →
      π.size=pz6→G x h→Inv (preOut6 descX (extractorInput c π L)).M ∧
        (preOut6 descX (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 I h)) :
    SFront6 K I descX G :=
  ⟨len,fun c π L x h hE => hdrTape6 c π L x h hE,childFits6,goodL,descends⟩
end Lvm6.X
end

-- Lvm6XCorrect.lean
section
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open LeanVM.Protocol.Compile (Ev Spec)
open LeanVM.Parameters (E2)
open LeanVM.Protocol.Whir.AffineCombiner (DegLE agree)
open scoped NNReal ENNReal
theorem goodLv_goodL {F:Type} [Field F] [Fintype F] [DecidableEq F] [Algebra BF64 F] {ℓ m d:ℕ}
    (dom:Fin (2 ^ ℓ) ↪ F) : ∀ (j:ℕ) (rs:List (Whir.Rnd F)) (Q:Whir.Wd F (2 ^ ℓ) (m + j)) (a:ℕ),
      Whir.GoodLv dom d j rs Q a→GoodL d dom j (rs.map fun r ↦ (r.α,r.β)) Q a
  | 0,_,_,_,_ => trivial
  | j + 1,rs,Q,a,h => by
    obtain ⟨h1,h2⟩:=h
    cases rs with
    | nil => exact ⟨goodLv_goodL dom j [] _ a h1,h2⟩
    | cons r rs => exact ⟨goodLv_goodL dom j rs _ a h1,h2⟩
theorem ext_of_avail {prog:Shape→Digest→List UInt8→LeanVM.Protocol.Compile.VerifierProgram Bool}
    {sh:Shape} {vk:Digest} {R:Digest→Wit→Prop} {Ext:List UInt8→List Ev→Prop} {L':ℝ≥0∞}
    {SI : ∀ x,Spec ((schemeOf prog sh vk).P x) (fun h ↦ h=[]) (fun b h ↦ b=true→Ext x h)
      (εI6:ℝ≥0∞) L' 0}
    {hL:L'≤εI6} {hng : ∀ x,(prog sh vk x).NoGrind} {X:Ext6 (schemeOf prog sh vk) R Ext}
    {c:Digest} {π:Proof} {L:Log} {x:List UInt8} {h:List Ev}
    (hA:Avail (kcert6 prog sh vk SI hL hng X) c π L)
    (hE:(schemeOf prog sh vk).Ex (fun _ x h ↦ (x,h)) c π L=some (x,h)):Ext x h:=by
  obtain ⟨-,-,hμ,hacc⟩:=hA
  obtain ⟨x',h',-,hr,ha,hB,-,-,hEx⟩:=Scheme.final_good _ L c π hμ hacc
  rw [hEx] at hE
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj hE)
  have hD:(SI x').D [] h':=by
    by_contra hD
    exact hB (Or.inl hD)
  exact (SI x').post (LeanVM.Protocol.Compile.VerifierProgram.reach_nil_iff.2 hr) ha hD rfl
def G6 (SGood TGood:Hdr→Stack→Prop) (x:List UInt8) (h:List Ev):Prop :=
  ExtAll Whir.I6 SGood TGood P17 x h∧RG Whir.I6 Whir.GWDc P17 h
section Seam
variable {Φ:Phases} {SGood TGood:Hdr→Stack→Prop} (H:PhaseSpecs Φ Whir.I6 SGood TGood)
  (HG:Stmt.openGoodC Whir.GWDc Φ.whir) (hF:PhasesFollow Φ P17)
theorem goodL6 (vk:Digest) {R:Digest→Wit→Prop}
    (X:Ext6 (schemeOf (prog6 Φ) P17 vk) R (G6 SGood TGood)) (c:Digest) (π:Proof) (L:Log)
    (hA:Avail (kcertAsmG H HG hF vk X) c π L) (x:List UInt8) (h:List Ev)
    (hE:(schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h ↦ (x,h)) c π L=some (x,h)):G6 SGood TGood x h :=
  ext_of_avail hA hE
end Seam
/-- W1's seam at the deployed shape `P17` (the name is `P18`'s until the port's rename). -/
theorem I6_P:Whir.I6 P17=Whir.ID:=if_pos openKey_P17
theorem pick6_eq_decD {h:List Ev} {cl:StackClaim6} {U:Whir.Tup E2 (0 + 5)}
    (hp:(Whir.I6 P17).pinned h) (ht:BatchTie Whir.I6 P17 cl h) (hU:Whir.Back cl h U) :
    pick6 (Whir.I6 P17) h=Whir.decD U:=by
  obtain ⟨hb,hcl⟩:=Whir.back_holds cl h U hU.1 hU.2.1 hU.2.2
  have hc:Whir.decD U∈(Whir.I6 P17).cands h:=ht _ (by rw [I6_P]; exact hb) hcl
  exact (Whir.I6 P17).pinned_sub h hp (pick6_mem ⟨_,hc⟩) hc
def DescProg6 (Φ:Phases) (descX:XIR):Prop :=
  ∀ vk c π L x h,(schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h ↦ (x,h)) c π L=some (x,h)→π.size=pz6 →
    ∀ cl:StackClaim6,cl.Multiaffine 22→Whir.GWDc P17 cl h →
      ∃ U,Whir.Back cl h U∧Inv (preOut6 descX (extractorInput c π L)).M ∧
        (preOut6 descX (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOut6 descX (extractorInput c π L)).M (Whir.decD U)
def Len6 (Φ:Phases):Prop :=
  ∀ vk c π L,isS π=true→((schemeOf (prog6 Φ) P17 vk).V c π).runLog L=some true→π.size=pz6
theorem descends6 {Φ:Phases} {descX:XIR} (hD:DescProg6 Φ descX) {SGood TGood:Hdr→Stack→Prop}
    (vk:Digest) (c:Digest) (π:Proof) (L:Log) (x:List UInt8) (h:List Ev)
    (hE:(schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h ↦ (x,h)) c π L=some (x,h)) (hl:π.size=pz6)
    (hG:G6 SGood TGood x h) :
    Inv (preOut6 descX (extractorInput c π L)).M∧(preOut6 descX (extractorInput c π L)).o = #[] ∧
      HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 (Whir.I6 P17) h):=by
  obtain ⟨hX,hR⟩:=hG
  obtain ⟨cl,hma,hgw,ht⟩:=RG.mem_cands hR
  obtain ⟨U,hU,hI,hO,hH⟩:=hD vk c π L x h hE hl cl hma hgw
  rw [pick6_eq_decD hX.1 ht hU]
  exact ⟨hI,hO,hH⟩
section Assembly
variable {Φ:Phases} {SGood TGood:Hdr→Stack→Prop} (H:PhaseSpecs Φ Whir.I6 SGood TGood)
  (HG:Stmt.openGoodC Whir.GWDc Φ.whir) (hF:PhasesFollow Φ P17) {VS:Shape→SProg}
  (X : ∀ vk,Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)) (G6 SGood TGood))
theorem sfront6 {descX:XIR} (hlen:Len6 Φ) (hD:DescProg6 Φ descX) (vk:Digest) :
    SFront6 (kcertAsmG H HG hF vk (X vk)) (Whir.I6 P17) descX (G6 SGood TGood) :=
  SFront6.ofOpen (fun c π L hA ↦ hlen vk c π L hA.1 hA.2.2.2) (goodL6 H HG hF vk (X vk))
    (descends6 hD vk)
theorem ext_eq6X {descX:XIR} (hX : ∀ vk,(X vk).ext=ExtSpec6 (Whir.I6 P17)) (hlen:Len6 Φ)
    (hD:DescProg6 Φ descX) (vk:Digest):ExtEq6 (EX6 descX) (kcertAsmG H HG hF vk (X vk)) :=
  ext_eq6 _ (Whir.I6 P17) (hX vk) (sfront6 H HG hF X hlen hD vk)
include H HG hF in
theorem sound6X {descX:XIR} (hX : ∀ vk,(X vk).ext=ExtSpec6 (Whir.I6 P17)) (hlen:Len6 Φ)
    (hD:DescProg6 Φ descX) :
    ∀ vk,∃ K:KCert (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)),
      Scheme.εFS K≤(2:ℝ≥0)⁻¹ ^ 128∧ExtEq6 (EX6 descX) K :=
  sound_asmG H HG hF X (ext_eq6X H HG hF X hX hlen hD)
include H HG hF in
theorem open6X {Lv:ℕ→LevelX} {fin:XIR} (hX : ∀ vk,(X vk).ext=ExtSpec6 (Whir.I6 P17))
    (hlen:Len6 Φ) (hD:DescProg6 Φ (descX6 Lv fin)) (hL : ∀ i < 3,LevelOk i (Lv i))
    (hf:PartOk fin finCap) (hS : ∀ i < 3,LevelSz i (Lv i)) (hfs:sizeIR fin≤finSz) :
    (∀ vk,∃ K:KCert (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)),
      Scheme.εFS K≤(2:ℝ≥0)⁻¹ ^ 128∧ExtEq6 (EX6 (descX6 Lv fin)) K) ∧
    (∀ c π L,isS π=false→EX6 (descX6 Lv fin) c π L=RecursionFast.WitnessSending.decode π) ∧
    Computes (extX6 (descX6 Lv fin)) (EX6 (descX6 Lv fin)) fuel6 ∧
    (extX6 (descX6 Lv fin)).body.size≤progCap :=
  ⟨sound6X H HG hF X hX hlen hD,wBranch6 _,computes6_descX6 hL hf,size_extX6 (sizeIR_descX6_le hS hfs)⟩
end Assembly
theorem openGoodC_W1:Stmt.openGoodC Whir.GWDc (whirAt Whir.whirP):=Whir.openGood_W1C
end Lvm6.X
end
