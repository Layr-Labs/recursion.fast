import PrivateLater
import PrivateQuota
/-! ## SwitchPost -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Finset
variable {L t : Log} {v π front : Proof} {n o p : Nat} {s : Digest} {q : ByteArray}
  {k l : Fin 3} {st z : Reader.PartialOpening} {i j c w : Cursor} {e : Early}
  {u : Assignment JointDomain.keys}
theorem auth_piece {r : Request} {root : Digest} {b : BEEP.Block} {last : Cursor}
    {poly : Array FE2} {rows : Array Packed674.Sample}
    (clean : ¬FullBad L) (a : At L v (p+30+1) r.state)
    (auth : Trial.AuthAt L (tree k) root b.challenges poly r rows last) :
    piece v (span (p+30)) = r.cursor.pending := by
  obtain ⟨z,_,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem auth.mem rfl)
  change target v (p+30) z = digestBytes r.cursor.st ++ r.cursor.pending at eq
  rw [target,ite_eq_right (by omega)] at eq
  exact (previous_eq eq).2

theorem Trail.after_seed (h : Trail L v t n s) (clean : ¬FullBad L) (hi : p+30 < n)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (a : At L v (p+30) e.request.cursor.st) (b : At L v (p+30+1) e.request.state) :
    Machine.Chain.samplesAt t p = z.next.2 := by
  obtain ⟨_,_,_,_,seed⟩ := run.link
  refine h.samplesAt clean hi seed a ?_
  rw [auth_piece (b := e.block) (k := k) clean b run.auth,
    ← (BEEP.TrialProof.seed_run seed.source.1 seed.source.2).2.2.2,ByteArray.extract_zero_size]

theorem Trail.earlyPolyAt (h : Trail L v t n s) (clean : ¬FullBad L) (hi : JointDomain.seedAt l+30 < n)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (a : At L v (JointDomain.seedAt l+30) e.request.cursor.st)
    (b : At L v (JointDomain.seedAt l+30+1) e.request.state)
    {idx : Fin L.length} (entry : TrialRoot (tree l) L z.next.1 idx) (x : JointDomain.Position l → Word)
    {pre tail : Log} (eq : L = pre ++ tail) (hist : History pre q t) :
    JointDomain.Replay.earlyPolyAt k l x pre t =
      full (Input.shift k) (interleaved l (JointDomain.Seed.select x (JointDomain.Seed.rowsBefore L l (idx.val+1) z.next.1) z.next.2.toList)) e.tail := by
  have high := h.highAt clean hi.le (z := Reader.state z) run.link a eq hist
  have samples := h.after_seed clean hi run a b
  obtain ⟨_,_,_,_,seed⟩ := run.link
  have msg := h.messageAt clean hi.le seed a eq hist entry rfl x samples
  change JointDomain.Replay.messageAt l x pre t = _ at msg
  rw [JointDomain.Replay.earlyPolyAt,msg,high]
  rfl

def switchLoss (e : Early) (W : Weight) (P : E2[X]) :=
  switchEvent (projected e.block W P - e.y.toE2) P e.samples

theorem evidence_count {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {ss out : Array Packed674.Sample}
    (ev : Trial.Evidence l root L cs poly ps c ss out) : out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => simp
  | step _ _ _ _ ih =>
    unfold collect at ih
    split at ih <;> simp only [Array.size_push,List.length_cons] at * <;> omega

theorem switch_price (run : Trial.EarlyAt L k l st z i j c w e)
    (P : E2[X]) (W : Weight) :
    (switchLoss e W P).card * 2^128 ≤ (9+Trial.queries (tree k)) * (2^128)^1 := by
  obtain ⟨_,_,fold,_⟩ := run.link
  obtain ⟨ps,y,_,len,ev⟩ := run.auth.draw
  have evidence := ev
  refine switch_count _ _ _ _ ?_
  have count := evidence_count evidence
  simp only [Array.size_empty,len] at count
  rw [Early.samples,Array.length_toList,Array.size_append,fold.size]
  omega

theorem group_bounds (run : Trial.EarlyAt L k l st z i j c w e) (early : (tree k == .last) = false) :
    (groupSeg e.groupStart w).query.size ≤ queryCap ∧
    ¬ IsMerkleSize (groupSeg e.groupStart w).query.size := by
  obtain ⟨_,auth⟩ := run.auth.run
  obtain ⟨file,pos,buf,_⟩ := counters early run.auth.anchor ⟨_,run.auth.mem,auth⟩
  have sz := (group_ok run.group).1
  have aligned : Trial.queries (tree k)*rowBytes (tree k) % 8 = 0 := by fin_cases k <;> decide
  have limit : Trial.queries (tree k)*rowBytes (tree k) ≤ 5376 := by fin_cases k <;> decide
  simp only [groupSeg,ByteArray.size_append,ByteArray.size_extract,buf,
    show (digestBytes e.groupStart.st).size = 32 from e.groupStart.st.size_toArray]
  rw [file] at sz ⊢
  constructor
  · unfold queryCap; omega
  · apply not_merkle_of_aligned; omega

attribute [local irreducible] JointDomain.Replay.route Table.complete JointDomain.coordinates switchLoss JointDomain.Replay.mixInput exactInput
  switchEvent BEEP.projected full interleaved JointDomain.Seed.select priceSwitch

theorem assigned_group {vk : Digest} {a : Assignment JointDomain.keys} {r : FE2} {price : Nat}
    (run : Success L (group price) c r w) (clean : ¬FullBad L)
    (live : (book (JointDomain.plans (JointDomain.Replay.route vk).events a (JointDomain.primary a)) L).failed = false)
    (hist : History L (groupSeg c w).query t) (len : t.length = JointDomain.mixAt l)
    (sep : ¬ IsMerkleSize (groupSeg c w).query.size)
    (bad : Finset (Fin 1 → E2)) (bound : bad.card * 2^128 ≤ price * (2^128)^1)
    (fixed : ∀ pre tail, L = pre ++ tail → History pre (groupSeg c w).query t →
      ((JointDomain.Replay.route vk).mix a (JointDomain.primary a) l pre (groupSeg c w).query t).val = Test.fields price bad bound) :
    (fun _ => r.toE2) ∉ bad := by
  obtain ⟨observed,field⟩ := group_observed run
  rw [← field]
  refine Segment.clear observed clean live ?_
  refine History.fields (n := 0) (s := groupSeg c w) hist clean
    (JointDomain.issue (JointDomain.Replay.route vk).events a (JointDomain.primary a)) price bad sep bound ?_
  intro pre tail eq
  have hp := hist.prefix clean eq
  rw [List.append_assoc] at eq
  rw [(JointDomain.Replay.route vk).hit a (JointDomain.primary a) (.mix l) (by simp) _ _ _ len]
  exact congrArg Test.run (fixed _ _ eq hp)


theorem laterMix_eq {pre : Log} {prior : Log → Weight × E2} {W : Weight} {P : E2[X]}
    (ready : JointDomain.Replay.mixInput u k l prior t q = exactInput e W)
    (result : JointDomain.Replay.earlyPolyAt k l (JointDomain.coordinates u l) pre t = P)
    (price : (switchLoss e W P).card * 2^128 ≤ (9+Trial.queries (tree k)) * (2^128)^1) :
    (JointDomain.Replay.laterMix u k l prior pre q t).val = Test.fields (9+Trial.queries (tree k)) (switchLoss e W P) price := by
  let test := fun (a : MixInput) (p : E2[X]) =>
    priceSwitch (9+Trial.queries (tree k)) (switchEvent (a.proj p - a.y) p a.samples)
  unfold exactInput at ready
  unfold switchLoss at price ⊢
  exact (congrArg₂ test ready result).trans (priceSwitch_eq _ _ price)

theorem switch_clear14 {vk : Digest} (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u) (prior : Log → Weight × E2) (W : Weight)
    (post : (JointDomain.Replay.route vk).mix (Table.complete L u) (JointDomain.primary (Table.complete L u)) l = JointDomain.Replay.laterMix (Table.complete L u) k l prior)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (early : (tree k == .last) = false) (late : JointDomain.seedAt l+30 < JointDomain.mixAt l)
    (a : At L v (JointDomain.seedAt l+30) e.request.cursor.st)
    (b : At L v (JointDomain.seedAt l+30+1) e.request.state)
    (g : At L v (JointDomain.mixAt l) e.groupStart.st)
    {idx : Fin L.length} (entry : TrialRoot (tree l) L z.next.1 idx)
    (input : ∀ t, Trail L v t (JointDomain.mixAt l) e.groupStart.st → History L (groupSeg e.groupStart w).query t →
      JointDomain.Replay.mixInput (Table.complete L u) k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    let T := JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) l) (JointDomain.Seed.rowsBefore L l (idx.val+1) z.next.1) z.next.2.toList
    (fun _ => e.r.toE2) ∉ switchLoss e W (full (Input.shift k) (interleaved l T) e.tail) := by
  intro T
  let seg := groupSeg e.groupStart w
  obtain ⟨cap,sep⟩ := group_bounds run early
  let buf := e.groupStart.pending ++ e.groupStart.pi.extract e.groupStart.k (e.groupStart.k+8)
  obtain ⟨t,hist,tr⟩ := g.trail_for (by omega) ver buf cap
  change History L seg.query t at hist
  let A := Table.complete L u
  let P := full (Input.shift k) (interleaved l T) e.tail
  have ready := input _ tr hist
  have price := switch_price run P W
  refine assigned_group (vk := vk) (l := l) run.group clean (sel.1 (JointDomain.primary A)) hist tr.len sep
    (switchLoss e W P) price ?_
  intro pre tail eq hp
  have result := tr.earlyPolyAt clean late run a b entry (JointDomain.coordinates A l) eq hp
  rw [post]
  exact laterMix_eq ready result price
end
end Packed674.Columns14.SharedChain

end

/-! ## Endpoint -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Lvm6.V Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

variable {L : Log} {i j c w : Cursor} {e : Execution} {eq : Equation}
  {goal : FE2} {initial : Digest × Array Packed674.Sample}

def weight₁ (e : Execution) (W : Weight) :=
  Columns14.transmit 8 1 e.first.block W e.first.r e.first.samples

def weight₂ (e : Execution) (W : Weight) :=
  Columns14.transmit 4 2 e.middle.block (weight₁ e W) e.middle.r e.middle.samples

theorem terms_fold (alphas poly : Array FE2) (ts : Array Term) (y : FE2) :
    (ts.foldl (fun t term => t + term.final alphas poly) y).toE2 =
      y.toE2 + finalSum alphas poly ts := by
  rw [← Array.foldl_toList,finalSum]
  generalize ts.toList = xs
  induction xs generalizing y with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons,ih,FE2.toE2_add,List.map_cons,List.sum_cons,add_assoc]

theorem pad_twice (p : Array FE2) : terminalPad (terminalPad p 101) 97 = terminalPad p 97 := by
  unfold terminalPad
  apply congrArg (Array.ofFn (n := 132))
  funext i
  split
  next h =>
    rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
    simp only [ite_eq_left (show i.val < 101 by omega)]
  next => rfl

theorem endpoint_data {token : ByteArray} (run : Trial.Run token L i j c goal initial eq e) :
    eq.alphas.toList = e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas ∧
    eq.poly = (terminalPad e.poly 97).extract 0 128 ∧
    eq.required.toE2 = e.z.2.1.toE2 + finalSum eq.alphas (terminalPad e.poly 97)
      (Columns14.mix 4 e.middle.r e.middle.tail e.middle.y
        (Columns14.mix 8 e.first.r e.first.tail e.first.y #[] e.first.samples).2.1 e.middle.samples).2.1 := by
  obtain ⟨a,b,m,n,_,_,first,middle,last⟩ := run.stages
  have ha := congrArg Reader.PartialOpening.alphas first.claim
  have hb := congrArg Reader.PartialOpening.alphas middle.claim
  have ta := congrArg Reader.PartialOpening.terms first.claim
  have tb := congrArg Reader.PartialOpening.terms middle.claim
  simp only [Reader.advanceClaim,Reader.start] at ha hb ta tb
  have alphas : (b.alphas ++ e.last.challenges.map Prod.fst).toList =
      e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas := by
    rw [hb,ha,Array.toList_append,Array.toList_append,Array.toList_append,Array.toList_empty,List.nil_append]
    simp only [Array.toList_map,BEEP.Block.challenges,List.map_cons,List.map_nil]; rfl
  rw [last.publicEq]
  simp only [Reader.equation,pad_twice,Execution.poly]
  refine ⟨alphas,trivial,?_⟩
  rw [terms_fold,tb,ta]
  rfl

theorem endpoint {token : ByteArray} {cl : FClaim} (mle : Ring.Claim.Mle 21 cl.dec)
    (run : Trial.Run token L i j c goal initial eq e) (check : project14 cl eq = eq.required) :
    projected e.last (weight₂ e (initialWeight cl eq.lambda.toE2))
      (terminalPoly (terminalPad e.poly 101)) = e.z.2.1.toE2 := by
  obtain ⟨ha,low,required⟩ := endpoint_data run
  have hp : 128 ≤ (terminalPad e.poly 97).size := by simp [terminalPad]
  have size : 97 ≤ eq.poly.size := by rw [low,Array.size_extract]; omega
  have len : eq.alphas.toList.length = 12 := by rw [ha]; simp [BEEP.Block.alphas]
  have result := project14_spec cl mle eq len size
  rw [check,ha,low] at result
  have front : projected e.first.block (initialWeight cl eq.lambda.toE2)
      (baseView e.middle.block e.last (terminalPad e.poly 97)) = eq.required.toE2 := by
    rw [result,initial_eq,projected_expand,frontWeight_apply]
    refine sum_congr rfl fun i _ => ?_
    have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
    rw [lane_view,extract_high _ hp _ hi]
  rw [weight₂,weight₁,Columns14.terminal_eq,Columns14.terminal_projection _ _ _ _ _ _
    e.first.y e.middle.y e.first.tail e.middle.tail _ _ _ _ ha,front,required,add_assoc,
    CharTwo.add_self_eq_zero,add_zero]
end
end Packed674.Columns14.SharedChain

end
