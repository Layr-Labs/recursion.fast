import LiveCertificate76
import PublicSetup76
import SingleHidden76
import ExtractOpening76Tape
import PrivateChain
import FrontBatch76Ends
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Columns14 Columns14.PublicTagged
open Opening.Trace Opening.Trace.Route
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
variable {pre : PublicChain.Prefix} {L : Log} {d : Record76 L} {t : Checked}
  {vk c : Digest} {pi : Proof} {X : Coordinates}
theorem Record76.Valid.extracts (valid : d.Valid t vk c pi)
    (laws : PrefixLaws pre) (clean : ¬FullBad L) (hs : isS pi = true) (hb : Cert.isB pi = true)
    (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (g : d.Guarded) (seen : d.Seen X)
    (rel : Rel (accV (program (some t)) vk) c (d.witness X)) :
    ∃ w, extract (some t) ExtractChild76.decoder (terminalCode pre) (project pre) c pi L = some w ∧
      Rel (accV (program (some t)) vk) c w := by
  have len := (valid.disk layout).1
  have cap : pi.size ≤ 8*outCap := by
    unfold PublicPrefix.layout at layout
    split at layout
    · contradiction
    next test =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt] at test
      have bound := test.1.2
      rw [ByteArray.size_extract] at bound
      unfold outCap
      omega
  have tv := laws.read len (PublicChain.recovered valid.prefixOk).1
  obtain ⟨e,T₁,T₂,facts⟩ := valid.public_facts pre g layout clean seen tv
  have later := valid.public_later g layout clean
  refine terminal_branch hs hb (by omega)
    ?_
    ?_
  · intro dom
    refine ⟨d.witness X,?_,rel⟩
    unfold terminalCode
    exact public_run_facts facts len clean dom rel
  · exact fun _ => ⟨d.witness X,projected laws clean len cap later facts rel,rel⟩
theorem ready_live (p : ReadyPlan) (laws : PrefixLaws pre)
    (S : Submission) (hv : S.V = Vwith (program (some p.u.template))) (hq : S.qV = qVlvm)
    (vk : Digest) (x : Lvm6.Hdr) :
    LiveRecovery (some p.u.template) (terminalCode pre) (project pre)
      (openingEvents vk x p.flag p.u.template p.u.s p.u.small) vk := by
  constructor
  intro t ht L c pi _ _ clean _ many hs hb layout ok
  cases ht
  obtain ⟨d,valid,g⟩ := guarded_record_of_accept clean hs hb ok
  have ne : L ≠ [] := by
    have hi := Nat.zero_lt_of_lt d.i.isLt
    intro h
    rw [h] at hi
    exact Nat.not_lt_zero _ hi
  obtain ⟨z,live,seen⟩ := valid.visible g
    (Opening76Domain.gridSource vk x p.flag p.u.template p.u.s p.u.small) (many ne)
  exact valid.extracts laws clean hs hb layout g seen (valid.ready_relation (p := p) S hv hq x live)
end Trial.Entry.Public
end
section
section
namespace Packed674.Columns14.PublicSeedWords
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PublicPrefix (tail59 tail_size number_le pack_at mix_limbs)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
def header := ("WHIR-P76-R14").toUTF8 ++
  ByteArray.mk #[83,108,118,109,54,0,0,3,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0]
def headNum := ofLE header.data.toList
def limb (H C W i : Nat) :=
  if i < 5 then H * 2^32 / 2^(64*i) % 2^64
  else if i < 9 then C / 2^(64*(i-5)) % 2^64
  else W % 2^32
theorem join (H C W i : Nat) (hh : H < 2^288) (hc : C < 2^256) (hi : i < 9) :
    (limb H C W i / 2^32 + limb H C W (i+1) * 2^32) % 2^64 =
      (H + 256^36 * C + 256^68 * W) / 2^(64*i) % 2^64 := by
  interval_cases i <;> norm_num [limb] <;> omega
theorem input_digest (c : Digest) (p : Proof) (L : Log) (i : Nat) (hi : i < 4) :
    (crTape c p L).getD i 0 = (packBytes (digestBytes c).data.toList).getD i 0 := by
  have n : (packBytes c.toList).length = 4 := by rw [packBytes_length,Vector.length_toList]
  rw [crTape,getD_toArray,Lvm.X.tape_eq]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simp [n]; omega :
    i < ((packBytes c.toList ++ [toWord p.size]) ++ packBytes p.data.toList).length),
    List.getElem?_append_left (by simp [n]; omega : i < (packBytes c.toList ++ [toWord p.size]).length),
    List.getElem?_append_left (by omega : i < (packBytes c.toList).length)]
  rfl
theorem packed (c : Digest) (p : Proof) (len : 19638 ≤ p.size) (i : Nat) (hi : i < 9) :
    let C := ofLE (digestBytes c).data.toList
    let W := ofLE (tail59 p).data.toList
    (limb headNum C W i / 2^32 + limb headNum C W (i+1) * 2^32) % 2^64 =
      ((packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0).toNat := by
  have hd : (digestBytes c).size = 32 := c.size_toArray
  have hh : header.size = 36 := by decide
  have lt (b : Proof) : ofLE b.data.toList < 256^b.size := by
    simpa using ofLE_lt b.data.toList
  have hiH : headNum < 2^288 := by
    have := lt header
    rw [hh] at this
    exact this
  have hiC : ofLE (digestBytes c).data.toList < 2^256 := by
    have := lt (digestBytes c)
    rw [hd] at this
    exact this
  dsimp only
  rw [join _ _ _ _ hiH hiC hi]
  change _ = ((packBytes (header ++ digestBytes c ++ tail59 p ++ ByteArray.mk #[0]).data.toList).getD i 0).toNat
  rw [pack_at _ _ (by simp only [ByteArray.size_append,hh,hd,tail_size len]; omega)]
  have pad : ofLE (ByteArray.mk #[0]).data.toList = 0 := rfl
  simp only [ByteArray.data_append,Array.toList_append,ofLE_concat,pad,mul_zero,add_zero,
    List.length_append,Array.length_toList,ByteArray.size_data,hh,hd,headNum]
end Packed674.Columns14.PublicSeedWords
end
section
namespace Packed674.Columns14.PublicSeedWords
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PublicPrefix (tail59 tail_size number_le pack_at mix_limbs)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
def fetch (d i : Nat) : XIR :=
  if i < 5 then .blk [.const d (toWord (headNum * 2^32 / 2^(64*i)))]
  else if i < 9 then .seq (.blk [.const d (toWord (i-5))]) (.input d d)
  else .seq (.blk [.const d (toWord (denseBase+2032))]) (.load d d)
theorem fetch_static (d i : Nat) (hd : d = 216 ∨ d = 217) :
    WF (fetch d i) ∧ NoLoopT (fetch d i) ∧ hasOut (fetch d i) = false ∧
    Lo (fetch d i) ∧ ¬Writes (fetch d i) (if d = 216 then 217 else 216) ∧
    sizeIR (fetch d i) ≤ 4 ∧ ∀ t, cost (fetch d i) t ≤ 4 := by
  unfold fetch
  rcases hd with rfl | rfl <;> split_ifs <;>
    simp +decide [WF,NoLoopT,hasOut,Lo,Writes,Prim.dst,regs,sizeIR,cost,blkSteps] <;> omega
theorem fetch_sem (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32))
    (d i : Nat) (hd : d = 216 ∨ d = 217) :
    (rd (semXIR (crTape c p L) (fetch d i) s).M d).toNat =
      limb headNum (ofLE (digestBytes c).data.toList) (ofLE (tail59 p).data.toList) i := by
  have room : 256 ≤ s.M.size := hs.1
  unfold fetch limb
  split_ifs
  · simp only [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_self (by omega : d < s.M.size)]
    rfl
  · have hi : i-5 < 4 := by omega
    simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
      [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_self]
    rw [toNat_toWord (by omega),input_digest _ _ _ _ hi,
      pack_at _ _ (by rw [show (digestBytes c).size = 32 from c.size_toArray];omega)]
  · have big : 256 ≤ denseBase := by decide
    simp (disch := first | decide | (simp only [size_set]; omega) | omega) only
      [semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run,rd_set_self,toNat_toWord (by decide : denseBase+2032 < 2^64),rd_set_ne]
    rw [low,number_le,toNat_toWord (by omega)]
def combine (i : Nat) : List Prim :=
  [.const 218 32, .op .shr 216 216 218, .op .shl 217 217 218,
    .op .add 216 216 217, .const 219 (toWord (denseBase+2024+i))]
def write (i : Nat) : XIR :=
  .seq (fetch 216 i) (.seq (fetch 217 (i+1)) (.seq (.blk (combine i)) (.store 219 216)))
theorem write_static (i : Nat) :
    WF (write i) ∧ NoLoopT (write i) ∧ hasOut (write i) = false ∧
    sizeIR (write i) ≤ 32 ∧ ∀ t, cost (write i) t ≤ 32 := by
  obtain ⟨a,b,c,_,_,x,y⟩ := fetch_static 216 i (.inl rfl)
  obtain ⟨d,e,f,_,_,u,v⟩ := fetch_static 217 (i+1) (.inr rfl)
  refine ⟨⟨a,d,by simp +decide [WF,combine,Prim.dst]⟩,⟨b,e,by simp [NoLoopT]⟩,?_,?_,?_⟩
  · simp [write,hasOut,c,f]
  · simp [write,sizeIR,combine,blkSteps]; omega
  · intro j
    specialize y j
    specialize v j
    simp [write,cost,combine,blkSteps]; omega
theorem mix (a b : Word) :
    ((a >>> (32:Nat)) + (b <<< (32:Nat))).toNat =
    (a.toNat / 2^32 + b.toNat * 2^32) % 2^64 := by
  rw [BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,mul_comm]
  omega
end Packed674.Columns14.PublicSeedWords
end
section
namespace Packed674.Columns14.PublicSeedWords
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PublicPrefix (tail59 tail_size number_le pack_at mix_limbs)
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
theorem combined (I : Array Word) (s : St) (hs : X.Inv s.M) (i : Nat) :
    let t := semXIR I (.blk (combine i)) s
    rd t.M 219 = toWord (denseBase+2024+i) ∧
    rd t.M 216 = (rd s.M 216 >>> (32:Nat)) + (rd s.M 217 <<< (32:Nat)) := by
  dsimp only
  rw [kc_blk_rd (by simp [combine,Prim.dst]) I s hs.1]
  simp [combine,kcEval,kcStep,upd,XOp.eval]
theorem write_sem (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (len : 19638 ≤ p.size)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32))
    (i : Nat) (hi : i < 9) :
    let t := semXIR (crTape c p L) (write i) s
    rd t.M (denseBase+2024+i) =
      (packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0 ∧
    ∀ z, regs ≤ z → z ≠ denseBase+2024+i → rd t.M z = rd s.M z := by
  let I := crTape c p L
  let u := semXIR I (fetch 216 i) s
  let v := semXIR I (fetch 217 (i+1)) u
  let w := semXIR I (.blk (combine i)) v
  obtain ⟨a,_,_,lo,_,_,_⟩ := fetch_static 216 i (.inl rfl)
  obtain ⟨b,_,_,lo',nw,_,_⟩ := fetch_static 217 (i+1) (.inr rfl)
  have wf : WF (.blk (combine i)) := by simp +decide [WF,combine,Prim.dst]
  have frameM : Lo (.blk (combine i)) := by simp +decide [Lo,combine,Prim.dst,regs]
  have hu : X.Inv u.M := inv_sem I a hs
  have hv : X.Inv v.M := inv_sem I b hu
  have hw : X.Inv w.M := inv_sem I wf hv
  obtain ⟨addr,sum⟩ := combined I v hv i
  have old := fetch_sem c p L s hs low 216 i (.inl rfl)
  have nxt := fetch_sem c p L u hu ((hframe I _ s lo _ (by decide : regs ≤ denseBase+2032)).trans low)
    217 (i+1) (.inr rfl)
  have kept : rd v.M 216 = rd u.M 216 := frame I _ u b hu _ (by decide) nw
  have hr : regs ≤ denseBase := by decide
  have big : denseBase+2024+i < XB.mem6B := by
    have := (by decide : denseBase+2033 ≤ XB.mem6B)
    omega
  obtain ⟨out,other,_⟩ := store_sem I w hw (by decide) (by decide : 216 ≠ cTmp) addr
    (by omega) (big.trans (by decide)) (by unfold w v u;rw [size_sem,size_sem,size_sem]; exact big.trans_le hz)
  dsimp only [write,semXIR_seq]
  refine ⟨out.trans ?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [sum,kept,mix,old,nxt]
    exact packed c p len i hi
  · intro z hz' ne
    exact (other z ne (by unfold regs at hz';unfold cTmp;omega)).trans
      ((hframe I _ v frameM z hz').trans ((hframe I _ u lo' z hz').trans (hframe I _ s lo z hz')))
def words : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (words n) (write n)
theorem words_static (n : Nat) :
    WF (words n) ∧ NoLoopT (words n) ∧ hasOut (words n) = false ∧
    sizeIR (words n) ≤ 33*n+1 ∧ ∀ t, cost (words n) t ≤ 33*n+1 := by
  induction n with
  | zero => simp [words,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨a,b,c,x,y⟩ := ih
    obtain ⟨d,e,f,u,v⟩ := write_static n
    refine ⟨⟨a,d⟩,⟨b,e⟩,?_,?_,?_⟩
    · simp [words,hasOut,c,f]
    · simp only [words,sizeIR]; omega
    · intro t
      specialize y t
      specialize v t
      simp only [words,cost]; omega
theorem words_run (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (len : 19638 ≤ p.size)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32))
    (n : Nat) (hn : n ≤ 9) :
    let t := semXIR (crTape c p L) (words n) s
    (∀ i < n, rd t.M (denseBase+2024+i) =
      (packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase+2024 ∨ denseBase+2024+n ≤ z) → rd t.M z = rd s.M z := by
  have hr : regs ≤ denseBase := by decide
  induction n with
  | zero => exact ⟨by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨prev,frame⟩ := ih (by omega)
    let u := semXIR (crTape c p L) (words n) s
    have hu : X.Inv u.M := inv_sem _ (words_static n).1 hs
    obtain ⟨out,keep⟩ := write_sem c p L u hu (by unfold u; rw [size_sem]; exact hz) len
      ((frame _ (by decide : regs ≤ denseBase+2032) (by omega)).trans low) n hn
    dsimp only [words,semXIR_seq]
    refine ⟨fun i hi => ?_,fun z hz' ho => (keep z hz' (by omega)).trans (frame z hz' (by omega))⟩
    by_cases h : i = n
    · subst i; exact out
    · exact (keep _ (by omega) (by omega)).trans (prev i (by omega))
def code : XIR := words 9
theorem static : WF code ∧ NoLoopT code ∧ hasOut code = false ∧
    sizeIR code ≤ 3500 ∧ ∀ t, cost code t ≤ 6000 := by
  obtain ⟨a,b,c,x,y⟩ := words_static 9
  exact ⟨a,b,c,x.trans (by decide),fun t => (y t).trans (by decide)⟩
theorem run (c : Digest) (p : Proof) (L : Log) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (len : 19638 ≤ p.size)
    (low : rd s.M (denseBase+2032) = toWord (_root_.Trial.number (tail59 p) % 2^32)) :
    let t := semXIR (crTape c p L) code s
    (∀ i < 9, rd t.M (denseBase+2024+i) =
      (packBytes (_root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase+2024 ∨ denseBase+2033 ≤ z) → rd t.M z = rd s.M z :=
  words_run c p L s hs hz len low 9 le_rfl
end Packed674.Columns14.PublicSeedWords
end
end
section
section
namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open _root_.Trial.Entry (firstAnswer follow ChainEnds.bytes_size ChainEnds.bytes_exact)
def ticketWord : Nat := denseBase+2060
def hasQuery (m : Mem) (q : ByteArray) : Prop :=
  ∀ i < 4, rd m (ticketWord+i) = (packBytes q.data.toList).getD i 0
def readM (d pos : Nat) : XIR := .seq (.blk [.const rA (toWord pos)]) (.load d rA)
theorem readM_sem (I : Array Word) (st : St) (hs : regs ≤ st.M.size) {d pos : ℕ} (hd : d < regs)
    (hp : pos < 2 ^ 64) (hr : regs ≤ pos) :
    rd (semXIR I (readM d pos) st).M = upd (upd (rd st.M) rA (toWord pos)) d (rd st.M pos) ∧
      regs ≤ (semXIR I (readM d pos) st).M.size := by
  refine ⟨?_, by rw [size_sem]; exact hs⟩
  have hA : rA < st.M.size := by simp only [rA, regs] at hs ⊢; omega
  have e1 : rd (runPrims [.const rA (toWord pos)] st.M) =
      upd (rd st.M) rA (toWord pos) :=
    rd_run_kcStep st.M (.const rA (toWord pos)) hA
  show rd (Prim.run (runPrims [.const rA (toWord pos)] st.M) (.const d
    (rd (runPrims [.const rA (toWord pos)] st.M)
      (rd (runPrims [.const rA (toWord pos)] st.M) rA).toNat))) = _
  rw [rd_run_kcStep _ _ (by simp only [size_runPrims, Prim.dst]; omega),e1]
  have ha : pos ≠ rA := by simp only [rA,regs] at hr ⊢; omega
  simp [upd,toNat_toWord hp,ha]
  rfl
def checkLength : XIR :=
  .seq (.input 210 209) (.blk [.const 212 (toWord 32), .op .xor 212 210 212])
def lane (i : Nat) : XIR :=
  .seq (.blk [.const 210 (toWord (1+i)), .op .add 210 209 210])
    (.seq (.input 210 210) (.seq (readM 211 (ticketWord+i))
      (.blk [.op .xor 210 210 211, .op .or 212 212 210])))
def check : Nat → XIR
  | 0 => checkLength
  | n+1 => .seq (check n) (lane n)
def saveAddr : XIR :=
  .ite 212 (.blk []) (.blk [.const 221 (toWord 5), .op .add 221 209 221])
def visit : XIR := .seq (check 4) saveAddr
theorem visit_static : WF visit ∧ Lo visit ∧ NoLoopT visit ∧
    ¬ Writes visit 207 ∧ ¬ Writes visit 209 ∧ hasOut visit = false ∧
    sizeIR visit = 67 ∧ ∀ t, cost visit t = 66 := by
  simp [visit,check,checkLength,lane,saveAddr,readM,WF,Lo,NoLoopT,Writes,hasOut,
    sizeIR,cost,blkSteps,Prim.dst,regs,rA]
def pass (I : Array Word) (q : ByteArray) (p n : Nat) : Prop :=
  I.getD (toWord p).toNat 0 = toWord 32 ∧
  ∀ i < n, I.getD (toWord (p+(1+i))).toNat 0 = (packBytes q.data.toList).getD i 0
theorem check_static (n : Nat) : WF (check n) ∧
    ¬ Writes (check n) 209 ∧ ¬ Writes (check n) 221 := by
  induction n with
  | zero => simp [check,checkLength,WF,Writes,Prim.dst]
  | succ n ih =>
    simp [check,lane,readM,WF,Writes,Prim.dst,rA,ih.1,ih.2.1,ih.2.2]
theorem lowTicket (i : Nat) : regs ≤ ticketWord+i :=
  (by decide : regs ≤ ticketWord).trans (Nat.le_add_right ..)
theorem lane_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {i : Nat} (hi : i < 4) :
    rd (semXIR I (lane i) s).M 212 = 0 ↔ rd s.M 212 = 0 ∧
      I.getD (toWord (p+(1+i))).toNat 0 = rd s.M (ticketWord+i) := by
  let a : List Prim := [.const 210 (toWord (1+i)), .op .add 210 209 210]
  let u := semXIR I (.blk a) s
  let v := semXIR I (.input 210 210) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  have hv' : rd v.M = upd (rd u.M) 210 (I.getD (rd u.M 210).toNat 0) := by
    change rd (Prim.run u.M (.const 210 (I.getD (rd u.M 210).toNat 0))) = _
    exact rd_run_kcStep u.M (.const 210 (I.getD (rd u.M 210).toNat 0)) (by simp [Prim.dst]; unfold regs at hu; omega)
  have ha : ticketWord+i < 2^64 := by
    have := (by decide : ticketWord + 4 < 2^64)
    omega
  obtain ⟨e,z⟩ := readM_sem I v hv (d := 211) (by decide) ha (lowTicket i)
  have f : rd v.M (ticketWord+i) = rd s.M (ticketWord+i) :=
    hframe I (.seq (.blk a) (.input 210 210)) s (by simp [Lo,a,Prim.dst,regs]) _ (lowTicket i)
  rw [lane,semXIR_seq,semXIR_seq,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ z,e,f,hv']
  unfold u
  rw [kc_blk_rd (by simp [a,Prim.dst]) I s hs]
  simp [a,kcEval,kcStep,upd,rA,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,hp,toWord_add]
theorem check_lo (n : Nat) : Lo (check n) := by
  induction n <;> simp_all [check,checkLength,lane,readM,Lo,Prim.dst,rA,regs]
theorem check_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 209 = toWord p) {q : ByteArray} (input : hasQuery s.M q) {n : Nat} (hn : n ≤ 4) :
    rd (semXIR I (check n) s).M 212 = 0 ↔ pass I q p n := by
  induction n with
  | zero =>
    let u := semXIR I (.input 210 209) s
    have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
    have he : rd u.M = upd (rd s.M) 210 (I.getD (toWord p).toNat 0) := by
      rw [← hp]
      change rd (Prim.run s.M (.const 210 (I.getD (rd s.M 209).toNat 0))) = _
      exact rd_run_kcStep s.M (.const 210 (I.getD (rd s.M 209).toNat 0)) (by simp [Prim.dst]; exact lt_of_lt_of_le (by decide : 210 < regs) hs.1)
    rw [check,checkLength,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hu,he]
    simp [pass,kcEval,kcStep,upd,XOp.eval,BitVec.xor_eq_zero_iff]
  | succ i ih =>
    obtain ⟨wf,nw,_⟩ := check_static i
    have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
    rw [check,semXIR_seq,lane_sem I _ (inv_sem I wf hs).1 e hn,ih (by omega)]
    rw [hframe I (check i) s (check_lo i) _ (lowTicket i),input i hn]
    simp only [pass,Nat.forall_lt_succ_right,and_assoc]
theorem visit_sem (I : Array Word) (s : St) (hs : Inv s.M)
    {p : Nat} (hp : rd s.M 209 = toWord p) {q : ByteArray} (input : hasQuery s.M q) :
    let t := semXIR I visit s
    (pass I q p 4 → rd t.M 221 = toWord (p+5)) ∧ (¬ pass I q p 4 → rd t.M 221 = rd s.M 221) := by
  let u := semXIR I (check 4) s
  obtain ⟨wf,nw,nx⟩ := check_static 4
  have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
  have z := (inv_sem I wf hs).1
  have h := check_sem I s hs hp input (n := 4) le_rfl
  dsimp only [visit,saveAddr,semXIR_seq]
  rw [semXIR]
  constructor
  · intro ok
    rw [ite_eq_left (h.mpr ok),kc_blk_rd (by simp [Prim.dst]) I _ z]
    simp [kcEval,kcStep,upd,XOp.eval,e,toWord_add]
  · intro no
    rw [ite_eq_right (mt h.mp no)]
    have fr := frame I (check 4) s wf hs 221 (by decide) nx
    have nop (w : St) : semXIR I (.blk []) w = w := rfl
    rw [nop]
    exact fr
end Packed674.Columns14.PublicTips
end
section
namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open _root_.Trial.Entry (firstAnswer follow ChainEnds.bytes_size ChainEnds.bytes_exact)
def addr (i : Nat) : List Prim :=
  [.const 222 (toWord i), .op .add 222 221 222, .const 223 (toWord (ticketWord+i))]
def copyOne (i : Nat) : XIR :=
  .seq (.blk (addr i)) (.seq (.input 222 222) (.store 223 222))
def copy : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (copy n) (copyOne n)
theorem copy_static (n : Nat) : WF (copy n) ∧ NoLoopT (copy n) ∧ ¬ Writes (copy n) 221 ∧
    hasOut (copy n) = false ∧ sizeIR (copy n) = 1+14*n ∧ ∀ t, cost (copy n) t = 1+13*n := by
  induction n with
  | zero => simp [copy,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨w,nl,nw,o,z,c⟩ := ih
    simp [copy,copyOne,addr,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps,cTmp,Prim.dst,w,nl,nw,o,z,c]
    omega
theorem copyOne_sem (I : Array Word) (s : St) (hs : Inv s.M) (i src : Nat)
    (hp : rd s.M 221 = toWord src)
    (top : ticketWord+i < s.M.size) (big : ticketWord+i < 2^64) (small : src+i < 2^64) :
    let t := semXIR I (copyOne i) s
    rd t.M (ticketWord+i) = I.getD (src+i) 0 ∧
    ∀ z, regs ≤ z → z ≠ ticketWord+i → rd t.M z = rd s.M z := by
  let u := semXIR I (.blk (addr i)) s
  let v := semXIR I (.input 222 222) u
  have hu : Inv u.M := inv_sem I (by simp [WF,addr,Prim.dst]) hs
  have hv : Inv v.M := inv_sem I (by simp [WF]) hu
  have e : rd u.M 222 = toWord (src+i) ∧ rd u.M 223 = toWord (ticketWord+i) := by
    unfold u
    rw [kc_blk_rd (by simp [addr,Prim.dst]) I s hs.1]
    simp [addr,kcEval,kcStep,upd,XOp.eval,hp,toWord_add]
  have he : rd v.M = upd (rd u.M) 222 (I.getD (src+i) 0) := by
    change rd (Prim.run u.M (.const 222 (I.getD (rd u.M 222).toNat 0))) = _
    rw [e.1,toNat_toWord small]
    exact rd_run_kcStep u.M (.const 222 _) (lt_of_lt_of_le (by decide : 222 < regs) hu.1)
  have haddr : rd v.M 223 = toWord (ticketWord+i) := by rw [he]; simp [upd,e.2]
  have low : regs ≤ ticketWord+i := (by decide : regs ≤ ticketWord).trans (Nat.le_add_right ..)
  obtain ⟨write,keep,_⟩ := store_sem I v hv (by decide : 223 ≠ cTmp)
    (by decide : 222 ≠ cTmp) haddr low big (by simpa only [v,u,size_sem] using top)
  dsimp only [copyOne,semXIR_seq]
  refine ⟨write.trans (by rw [he]; simp [upd]),?_⟩
  intro z hz ne
  rw [keep _ ne (by unfold regs at hz; unfold cTmp;omega)]
  exact hframe I (.seq (.blk (addr i)) (.input 222 222)) s
    (by simp [Lo,addr,Prim.dst,regs]) z hz
theorem copy_sem (I : Array Word) (s : St) (hs : Inv s.M) (src : Nat)
    (hp : rd s.M 221 = toWord src) (n : Nat)
    (top : ticketWord+n ≤ s.M.size) (big : ticketWord+n ≤ 2^64) (small : src+n ≤ 2^64) :
    let t := semXIR I (copy n) s
    Inv t.M ∧ (∀ i < n, rd t.M (ticketWord+i) = I.getD (src+i) 0) ∧
    ∀ z, regs ≤ z → (z < ticketWord ∨ ticketWord+n ≤ z) → rd t.M z = rd s.M z := by
  have low : regs ≤ ticketWord := by decide
  induction n with
  | zero => exact ⟨hs,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hu,old,rest⟩ := ih (by omega) (by omega) (by omega)
    let u := semXIR I (copy n) s
    have ptr := (frame I _ s (copy_static n).1 hs 221 (by decide) (copy_static n).2.2.1).trans hp
    obtain ⟨write,keep⟩ := copyOne_sem I u hu n src ptr (by unfold u;rw [size_sem];omega)
      (by omega) (by omega)
    refine ⟨inv_sem I (copy_static (n+1)).1 hs,?_,?_⟩
    · intro i hi
      rw [copy,semXIR_seq]
      by_cases h : i = n
      · subst i;exact write
      · exact (keep _ (by omega) (by omega)).trans (old i (by omega))
    · intro z hz range
      rw [copy,semXIR_seq]
      exact (keep z hz (by omega)).trans (rest z hz (by omega))
end Packed674.Columns14.PublicTips
end
end
