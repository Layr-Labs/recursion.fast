import S2SharedDomain
import S2Layer
import S2RowFold
import PackedDomainLog
import PackedBundle0343
import PackedBundle0316
namespace Packed674.S2.JointScan2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def tag (level : Nat) : ByteArray := ⟨#[66,69,69,80,118,49,68,level.toUInt8]⟩
def request (level group : Nat) : ByteArray := pushU64 (tag level) group

theorem length_request (l g : Nat) : (request l g).size = 16 := by
  rw [WitnessSending.size_eq_length,request,pushU64_data,List.length_append]
  simp [tag,enc64]

theorem request_words (l g : Nat) :
    (packBytes (request l g).data.toList).getD 0 0 = toWord (ofLE (tag l).data.toList) ∧
    (packBytes (request l g).data.toList).getD 1 0 = toWord g := by
  rw [request,pushU64_data,kc_packBytes_append_getD _ _ (k := 1) (by rfl),
    kc_packBytes_append_getD _ _ (k := 1) (by rfl)]
  constructor
  · rw [ite_eq_left (by decide),packBytes,List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_range (by change 0 < (8+7)/8; decide)]
    simp [List.take_of_length_le (show (tag l).data.toList.length ≤ 8 by exact le_rfl)]
  · exact kc_packBytes_enc64 g

theorem le8 (b : ByteArray) (i : Nat) (hi : i+8 ≤ b.size) :
    Wire.le b i 8 = ofLE ((b.data.toList.drop i).take 8) := by
  let v := fun j : Nat => b[i+j]?.getD 0
  have he : (b.data.toList.drop i).take 8 = List.ofFn (fun j : Fin 8 => v j.val) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take,List.getElem?_drop,List.getElem?_ofFn]
    split
    · rename_i h
      rw [Array.getElem?_toList]
      change b[i+j]? = some (b[i+j]?.getD 0)
      have hj : i+j < b.size := by omega
      simp only [getElem?_pos, hj, Option.getD_some]
    · rfl
  rw [he]
  have h : Wire.le b i 8 = 0 + ((v 0).toNat <<< 0) + ((v 1).toNat <<< 8) +
      ((v 2).toNat <<< 16) + ((v 3).toNat <<< 24) + ((v 4).toNat <<< 32) +
      ((v 5).toNat <<< 40) + ((v 6).toNat <<< 48) + ((v 7).toNat <<< 56) := by
    simp only [Wire.le, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
      List.forIn_pure_yield_eq_foldl, pure_bind]
    change [0,1,2,3,4,5,6,7].foldl (fun x j => x + ((v j).toNat <<< (8*j))) 0 = _
    simp only [List.foldl_cons,List.foldl_nil,Nat.reduceMul]
  rw [h]
  simp [ofLE,List.ofFn_succ,Nat.shiftLeft_eq]
  ring

theorem answer_word (d : Digest) (m : Nat) (hm : m < 4) :
    ((packBytes d.toList).getD m 0).toNat = Wire.le (Wire.bytes d) (8*m) 8 := by
  have hs : (Wire.bytes d).size = 32 := d.size_toArray
  rw [le8 _ _ (by omega),packBytes,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range (by simp; omega)]
  change (toWord (ofLE ((d.toList.drop (8*m)).take 8))).toNat = _
  apply toNat_toWord
  apply lt_of_lt_of_le (ofLE_lt _)
  rw [List.length_take,List.length_drop,Vector.length_toList,min_eq_left (by omega)]
  decide

theorem same_query (a b : ByteArray) (ha : a.size = 16) (hb : b.size = 16)
    (h0 : (packBytes a.data.toList).getD 0 0 = (packBytes b.data.toList).getD 0 0)
    (h1 : (packBytes a.data.toList).getD 1 0 = (packBytes b.data.toList).getD 1 0) :
    a = b := by
  rw [WitnessSending.size_eq_length] at ha hb
  have hh : packBytes a.data.toList = packBytes b.data.toList := by
    apply List.ext_getElem
    · simp [packBytes_length,ha,hb]
    intro i hi hj
    rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hj]
    rw [packBytes_length,ha] at hi
    interval_cases i <;> assumption
  have e := unpack_packBytes a.data.toList
  rw [hh,ha,← hb,unpack_packBytes] at e
  exact ByteArray.ext (Array.toList_inj.mp e.symm)

/-- Register 209 holds a word offset obtained by walking the log. The
first three words identify the request, followed by four coordinates.
Tape reads past a short unrelated record are harmless, since the
length and both query words must match before the answer is used. -/
def fetch : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (fetch n) (.seq
      (.blk [.const 218 (toWord n), .op .add 218 209 218])
      (.input (210+n) 218))

theorem fetch_static : WF (fetch 7) ∧ Lo (fetch 7) ∧ NoLoopT (fetch 7) ∧
    sizeIR (fetch 7) = 43 ∧ ∀ t, cost (fetch 7) t = 43 := by
  simp [fetch,WF,Lo,NoLoopT,Prim.dst,regs,sizeIR,cost,blkSteps]

theorem fetch_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {n : Nat} (hn : n ≤ 7) :
    (semXIR I (fetch n) s).o = s.o ∧
    ∀ i, i ≠ 218 → rd (semXIR I (fetch n) s).M i =
      if 210 ≤ i ∧ i < 210+n then I.getD (toWord (p+(i-210))).toNat 0 else rd s.M i := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i _ => ?_⟩
    rw [ite_eq_right_iff.mpr (by intro hi; omega)]
    rfl
  | succ n ih =>
    obtain ⟨ho,hr⟩ := ih (by omega)
    let t := semXIR I (fetch n) s
    have ht : regs ≤ t.M.size := by unfold t; rw [size_sem]; exact hs
    have hx : rd t.M 209 = toWord p := by simpa [t,hp] using hr 209 (by decide)
    let a : List Prim := [.const 218 (toWord n), .op .add 218 209 218]
    let u := semXIR I (.blk a) t
    have hu : rd u.M = upd (rd t.M) 218 (toWord (p+n)) := by
      unfold u
      rw [kc_blk_rd (by simp [a,Prim.dst]) I t ht]
      funext i
      by_cases hi : i = 218 <;> simp [kcEval,a,kcStep,upd,XOp.eval,hx,hi,toWord_add]
    refine ⟨by rw [fetch,semXIR_seq,semXIR_seq]; exact ho, ?_⟩
    intro i hi
    change rd (Prim.run u.M (.const (210+n) (I.getD (rd u.M 218).toNat 0))) i = _
    rw [rd_run_kcStep _ _ (by simp [Prim.dst,u,size_sem]; unfold regs at ht; omega),hu]
    have he : (upd (rd t.M) 218 (toWord (p+n)) 218).toNat = (toWord (p+n)).toNat := by
      simp only [upd,ite_true]
    rw [he]
    simp only [kcStep,upd,hi,ite_false,t,hr i hi]
    split_ifs <;> first | rfl | omega | (subst i; simp)

def matchesRequest (M : Mem) (level group : Nat) : Prop :=
  rd M 210 = toWord 16 ∧ rd M 211 = toWord (ofLE (tag level).data.toList) ∧
  rd M 212 = toWord group

/-- At every log entry the register test is equivalent to byte equality.
A matching request puts exactly the verifier's four coordinates in 213–216. -/
theorem fetch_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : regs ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k)) (l g : Nat) :
    let M := (semXIR (extractorInput c p log).toArray (fetch 7) s).M
    (matchesRequest M l g ↔ log[k].1 = request l g) ∧
    (matchesRequest M l g → ∀ m < 4, (rd M (213+m)).toNat =
      Wire.le (Wire.bytes log[k].2) (8*m) 8) := by
  let I := (extractorInput c p log).toArray
  let M := (semXIR I (fetch 7) s).M
  let a := posL p.size + 1 + entryOff log k
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have hd : entryOff log (k+1) ≤ entryOff log log.length := by
    rw [entryOff_length]; exact entryOff_le_sum log (k+1)
  rw [entryOff_succ log hk,qWords] at hd
  have lim : a+5+(log[k].1.size+7)/8 ≤ 2^64 := by unfold a; omega
  have word (i : Nat) (hi : i < 7) (ha : a+i < 2^64) :
      rd M (210+i) = (extractorInput c p log).getD (a+i) 0 := by
    have hh := (fetch_sem I s hs hp (n := 7) le_rfl).2 (210+i) (by omega)
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left,toNat_toWord ha] at hh
    exact hh.trans (getD_toArray _ _)
  have size : rd M 210 = toWord log[k].1.size := by
    exact (word 0 (by decide) (by omega)).trans (tape_entry4 c p log rfl hk)
  have qw (h : log[k].1.size = 16) (j : Nat) (hj : j < 2) :
      rd M (211+j) = (packBytes log[k].1.data.toList).getD j 0 := by
    rw [show 211+j = 210+(1+j) by omega,word _ (by omega) (by omega),← Nat.add_assoc]
    exact tape_query4 c p log rfl hk (by rw [h]; omega)
  obtain ⟨e0,e1⟩ := request_words l g
  have test : matchesRequest M l g ↔ log[k].1 = request l g := by
    rw [matchesRequest,size]
    constructor
    · rintro ⟨h,h0,h1⟩
      have hh := congrArg BitVec.toNat h
      rw [toNat_toWord hq,toNat_toWord (by decide)] at hh
      exact same_query _ _ hh (length_request l g)
        ((qw hh 0 (by decide)).symm.trans (h0.trans e0.symm))
        ((qw hh 1 (by decide)).symm.trans (h1.trans e1.symm))
    · intro h
      have hl : log[k].1.size = 16 := by rw [h,length_request]
      exact ⟨congrArg toWord hl,(qw hl 0 (by decide)).trans (by rw [h]; exact e0),
        (qw hl 1 (by decide)).trans (by rw [h]; exact e1)⟩
  refine ⟨test, fun h m hm => ?_⟩
  have hl : log[k].1.size = 16 := by rw [test.mp h,length_request]
  change (rd M (213+m)).toNat = _
  rw [show 213+m = 210+(3+m) by omega,word _ (by omega) (by omega),
    show a+(3+m) = a+1+(log[k].1.size+7)/8+m by omega,
    tape_answer4 c p log (pL := posL p.size) rfl hk hm,answer_word _ _ hm]

/-- Scan by level, retaining the group index in 212 for direct addressing.
This avoids a fresh walk through the log for each group. -/
def checkLevel (l : Nat) : List Prim :=
  [.const 218 (toWord 16), .op .xor 218 210 218,
   .const 219 (toWord (ofLE (tag l).data.toList)), .op .xor 219 211 219,
   .op .or 218 218 219]

def readGroup (l : Nat) : XIR := .seq (fetch 7) (.blk (checkLevel l))

theorem readGroup_static (l : Nat) : WF (readGroup l) ∧ Lo (readGroup l) ∧
    NoLoopT (readGroup l) ∧ sizeIR (readGroup l) = 53 ∧ ∀ t, cost (readGroup l) t = 53 := by
  obtain ⟨hw,hl,hn,hz,hc⟩ := fetch_static
  simp [readGroup,WF,Lo,NoLoopT,checkLevel,Prim.dst,regs,sizeIR,cost,blkSteps,hw,hl,hn,hz,hc]

theorem checkLevel_sem (l : Nat) (I : Array Word) (t : St) (ht : regs ≤ t.M.size) :
    let M := (semXIR I (.blk (checkLevel l)) t).M
    (rd M 218 = 0 ↔ rd t.M 210 = toWord 16 ∧
      rd t.M 211 = toWord (ofLE (tag l).data.toList)) ∧
    ∀ i, i ≠ 218 → i ≠ 219 → rd M i = rd t.M i := by
  dsimp only
  rw [kc_blk_rd (by simp [checkLevel,Prim.dst]) I t ht]
  constructor
  · simp [checkLevel,kcEval,kcStep,upd,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  · intro i hi hj
    simp [checkLevel,kcEval,kcStep,upd,hi,hj]

theorem readGroup_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : regs ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k)) (l : Nat) :
    let v := semXIR (extractorInput c p log).toArray (readGroup l) s
    v.o = s.o ∧
    (∀ i, i < 210 ∨ 219 < i → rd v.M i = rd s.M i) ∧
    (∀ g, (rd v.M 218 = 0 ∧ rd v.M 212 = toWord g) ↔ log[k].1 = request l g) ∧
    (rd v.M 218 = 0 → ∀ m < 4, (rd v.M (213+m)).toNat =
      Wire.le (Wire.bytes log[k].2) (8*m) 8) := by
  let I := (extractorInput c p log).toArray
  let t := semXIR I (fetch 7) s
  obtain ⟨he,hf⟩ := checkLevel_sem l I t (by unfold t; rw [size_sem]; exact hs)
  obtain ⟨ho,hr⟩ := fetch_sem I s hs hp (n := 7) le_rfl
  dsimp only [readGroup,semXIR_seq]
  refine ⟨ho,?_,?_,?_⟩
  · intro i hi
    rw [hf i (by omega) (by omega),hr i (by omega),ite_eq_right_iff.mpr (by intro h; omega)]
  · intro g
    rw [he,hf 212 (by decide) (by decide),and_assoc]
    exact (fetch_log c p log hk hq ht s hs hp l g).1
  · intro h m hm
    rw [hf (213+m) (by omega) (by omega)]
    obtain ⟨h0,h1⟩ := he.mp h
    apply (fetch_log c p log hk hq ht s hs hp l (rd t.M 212).toNat).2 _ m hm
    exact ⟨h0,h1,by simp [toWord,t,I]⟩

end Packed674.S2.JointScan2L

namespace Packed674.S2.JointScan2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 10000

/-- Five words per group, with a separate presence bit so that an all-zero
answer and a missing query remain distinct. Reserve 2^25 words per level. -/
def base (l : Nat) := 2^32 + 2^26 * l
def slot (l g : Nat) := base l + 5*g

theorem slot_bounds {l g : Nat} (hl : l < 2) (hg : g < 2^23) :
    regs ≤ slot l g ∧ slot l g + 5 ≤ base (l+1) ∧ base (l+1) ≤ XB.mem6B := by
  unfold slot base regs XB.mem6B
  omega

def source (n : Nat) := if n = 4 then cOne else 213+n

def address (l n : Nat) : List Prim :=
  [.const 220 (toWord 5), .op .mul 220 220 212,
   .const 221 (toWord (base l+n)), .op .add 220 220 221]

def put (l : Nat) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (put l n) (.seq (.blk (address l n)) (.store 220 (source n)))

theorem wf_put (l n : Nat) : WF (put l n) := by
  induction n <;> simp_all [put,WF,address,Prim.dst,cTmp]

theorem put_static (l : Nat) : NoLoopT (put l 5) ∧ sizeIR (put l 5) = 71 ∧
    hasOut (put l 5) = false ∧ ∀ t, cost (put l 5) t = 66 := by
  simp [put,address,NoLoopT,sizeIR,cost,blkSteps,hasOut]

theorem put_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g n : Nat} (hl : l < 2) (hg : g < 2^23) (hn : n ≤ 5) (h : rd s.M 212 = toWord g) :
    (semXIR I (put l n) s).o = s.o ∧
    ∀ i, i ≠ cTmp → i ≠ 220 → i ≠ 221 →
      rd (semXIR I (put l n) s).M i =
        if slot l g ≤ i ∧ i < slot l g+n then rd s.M (source (i-slot l g)) else rd s.M i := by
  obtain ⟨hlow,hhigh,hmem⟩ := slot_bounds hl hg
  induction n with
  | zero =>
    exact ⟨rfl,fun i _ _ _ => by simp [put,semXIR,runPrims]⟩
  | succ n ih =>
    obtain ⟨ho,hr⟩ := ih (by omega)
    let t := semXIR I (put l n) s
    let u := semXIR I (.blk (address l n)) t
    have ht : Inv t.M := inv_sem I (wf_put l n) hs
    have hu : Inv u.M := inv_sem I (by simp [WF,address,Prim.dst]) ht
    have he : rd u.M = kcEval (address l n) (rd t.M) :=
      kc_blk_rd (by simp [address,Prim.dst]) I t ht.1
    have hf (i : Nat) (hi : i ≠ 220) (hj : i ≠ 221) : rd u.M i = rd t.M i := by
      rw [he]; simp [address,kcEval,kcStep,upd,hi,hj]
    have hreg (i : Nat) (hi : i < regs) (hj : i ≠ cTmp) (hk : i ≠ 220) (hm : i ≠ 221) :
        rd t.M i = rd s.M i := by
      rw [hr i hj hk hm,ite_eq_right_iff.mpr (by intro hp; omega)]
    have haddr : rd u.M 220 = toWord (slot l g+n) := by
      have hh := (hreg 212 (by decide) (by decide) (by decide) (by decide)).trans h
      rw [he]
      simp [address,kcEval,kcStep,upd,XOp.eval,hh,slot,toWord,← BitVec.ofNat_mul,← BitVec.ofNat_add]
      congr 1
      omega
    have hv : source n < 220 ∧ source n ≠ cTmp := by unfold source cOne cTmp; split <;> omega
    have hz' : slot l g+n < u.M.size := by
      unfold u t; rw [size_sem,size_sem]; omega
    have hb : slot l g+n < 2^64 := by unfold XB.mem6B at hmem; omega
    rw [put,semXIR_seq,semXIR_seq]
    refine ⟨?_, ?_⟩
    · simp only [semXIR, ho]
    intro i hi hj hk
    have str (x : St) : (semXIR I (.store 220 (source n)) x).M = storeM x.M 220 (source n) := rfl
    rw [str]
    rw [rd_storeM hu haddr (by omega) hb hz' (by decide) hv.2 hi,
      hf i hj hk,hf (source n) (by omega) (by omega),
      hreg _ (by unfold regs; omega) hv.2 (by omega) (by omega),hr i hi hj hk]
    split_ifs <;> first | rfl | omega | (subst i; simp)

/-- Only records with the requested tag and an in-range group can write.
Each group covers four trial coordinates. -/
def groups (l : Nat) := if l = 0 then 6815744 else 2621440
def inRange (l : Nat) : List Prim :=
  [.const 219 (toWord (groups l)), .op .ltu 219 212 219]

def deposit (l : Nat) : XIR :=
  .ite 218 (.blk []) (.seq (.blk (inRange l)) (.ite 219 (put l 5) (.blk [])))

def visit (l : Nat) : XIR := .seq (readGroup l) (deposit l)

theorem visit_static (l : Nat) : WF (visit l) ∧ NoLoopT (visit l) ∧
    sizeIR (visit l) = 133 ∧ hasOut (visit l) = false ∧ ∀ t, cost (visit l) t = 126 := by
  obtain ⟨hw,_,hn,hz,hc⟩ := readGroup_static l
  obtain ⟨hN,hZ,hO,hC⟩ := put_static l
  have hh : hasOut (readGroup l) = false := by simp [readGroup,fetch,hasOut]
  simp [visit,deposit,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,hw,hn,hz,hc,hN,hZ,hO,hC,hh,
    wf_put,inRange,Prim.dst]

theorem groups_le (l : Nat) : groups l ≤ 2^23 := by unfold groups; split_ifs <;> decide

theorem deposit_slot (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g : Nat} (hl : l < 2) (hg : g < groups l) {m : Nat} (hm : m < 5) :
    rd (semXIR I (deposit l) s).M (slot l g+m) =
      if rd s.M 218 = 0 ∧ rd s.M 212 = toWord g then rd s.M (source m)
      else rd s.M (slot l g+m) := by
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  have hg' := lt_of_lt_of_le hg (groups_le _)
  have he : rd s.M 212 = toWord g ↔ a = g := by
    constructor
    · intro h
      unfold a
      rw [h,toNat_toWord (by omega)]
    · intro h
      exact h ▸ ha
  have high := (slot_bounds hl hg').1
  unfold regs at high
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  simp only [he]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 (slot l g+m)
          (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      rw [hw]
      by_cases hag : a = g
      · subst g
        simp only [h,true_and,ite_true,Nat.add_sub_cancel_left]
        rw [ite_eq_left (by omega),hf _ (by unfold source cOne; split <;> omega)]
      · rw [ite_eq_right_iff.mpr (by intro h0; unfold slot at h0; omega),
          hf _ (by omega),ite_eq_right_iff.mpr (by intro h0; exact (hag h0.2).elim)]
    · have hag : a ≠ g := by omega
      simp only [h',h,hag,ite_false,ite_true,and_false]
      exact hf _ (by omega)
  · simp only [h,ite_false,false_and]; rfl

/-- The state transition at any legal group depends only on exact equality
of the log request. All other records leave its five words untouched. -/
theorem visit_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 2) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (visit l) s).M (slot l g+m)).toNat =
      if log[k].1 = request l g then
        if m = 4 then 1 else Wire.le (Wire.bytes log[k].2) (8*m) 8
      else (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  obtain ⟨_,hf,he,ha⟩ := readGroup_log c p log hk hq ht s hs.1 hp l
  rw [visit,semXIR_seq,deposit_slot I v hv hz' hl hg hm]
  by_cases h : log[k].1 = request l g
  · have e := (he g).mpr h
    rw [ite_eq_left e,ite_eq_left h]
    by_cases h4 : m = 4
    · rw [source,ite_eq_left h4,ite_eq_left h4,cOne,hv.2 0 (by decide)]
      rfl
    · simp only [source,h4,ite_false]
      exact ha e.1 m (by omega)
  · have e := mt (he g).mp h
    have low := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
    unfold regs at low
    rw [ite_eq_right e,ite_eq_right h]
    exact congrArg BitVec.toNat (hf (slot l g+m) (by omega))

end Packed674.S2.JointScan2L

namespace Packed674.S2.JointScan2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

/-- Advance by the length word, the packed body and optionally a digest.
Splitting off the low bits avoids overflow on full-width byte lengths. -/
def bump (extra : Nat) := ceil8Ps 223 222 ++
  [.op .add 209 209 223, .const 223 (toWord extra), .op .add 209 209 223]

def skip (extra : Nat) : XIR := .seq (.input 222 209) (.blk (bump extra))

def start : XIR := .seq (.blk [.const 209 (toWord 4)]) (.seq (skip 1)
  (.seq (.input 206 209) (.blk [.op .add 209 209 cOne])))

def step (l : Nat) := XIR.seq (visit l) (skip 5)
def scan (l : Nat) := XIR.seq start (.loopT 207 206 ⟨0,1,5⟩ (step l))

theorem skip_static (a : Nat) : WF (skip a) ∧ Lo (skip a) ∧ NoLoopT (skip a) ∧
    ¬ Writes (skip a) 207 ∧ hasOut (skip a) = false ∧ sizeIR (skip a) = 21 ∧
    ∀ t, cost (skip a) t = 21 := by
  simp [skip,bump,ceil8Ps,rKc,rT2,WF,Lo,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps,regs,Prim.dst]

theorem untouched (l : Nat) (i : Nat) (hi : 205 ≤ i) (hj : i < 210) :
    ¬ Writes (visit l) i := by
  simp [visit,readGroup,fetch,checkLevel,deposit,inRange,put,address,Writes,cTmp,Prim.dst]
  omega

theorem skip_sem (I : Array Word) (s : St) (hs : Inv s.M) (a : Nat)
    {p n : Nat} (hp : rd s.M 209 = toWord p) (h : p < 2^64)
    (hn : I.getD p 0 = toWord n) (hb : n < 2^64) :
    rd (semXIR I (skip a) s).M 209 = toWord (p+a+(n+7)/8) := by
  let t := semXIR I (.input 222 209) s
  have ht : Inv t.M := inv_sem I (by simp [WF]) hs
  have h209 : rd t.M 209 = toWord p := by
    exact (frame I (.input 222 209) s (by simp [WF]) hs 209 (by decide)
      (by simp [Writes])).trans hp
  have h222 : rd t.M 222 = toWord n := by
    have hz := hs.1
    unfold regs at hz
    unfold t
    rw [semXIR,rd_set_self (by omega),hp,toNat_toWord h,hn]
  rw [skip,semXIR_seq,kc_blk_rd (by simp [bump,ceil8Ps,rKc,rT2,Prim.dst]) I t ht.1]
  have e : toWord p + ceil8 (toWord n) + toWord a = toWord (p+a+(n+7)/8) := by
    rw [ceil8_toWord hb,toWord_add,toWord_add]
    congr 1; omega
  simpa [bump,ceil8Ps,rKc,rT2,kcEval,kcStep,upd,XOp.eval,h209,h222,ceil8] using e

theorem start_static : WF start ∧ Lo start ∧ NoLoopT start ∧ hasOut start = false ∧
    sizeIR start = 27 ∧ ∀ t, cost start t = 27 := by
  obtain ⟨hw,hl,hn,_,ho,hz,hc⟩ := skip_static 1
  simp [start,WF,Lo,NoLoopT,hasOut,sizeIR,cost,blkSteps,regs,Prim.dst,hw,hl,hn,ho,hz,hc]

theorem step_static (l : Nat) : WF (step l) ∧ NoLoopT (step l) ∧
    ¬ Writes (step l) 207 ∧ hasOut (step l) = false ∧ sizeIR (step l) = 155 ∧
    ∀ t, cost (step l) t = 148 := by
  obtain ⟨hw,_,hn,hx,ho,hz,hc⟩ := skip_static 5
  obtain ⟨vw,vn,vz,vo,vc⟩ := visit_static l
  simp [step,WF,NoLoopT,Writes,hasOut,sizeIR,cost,hw,hn,hx,ho,hz,hc,vw,vn,vz,vo,vc,
    untouched l 207 (by decide) (by decide)]

theorem scan_static (l : Nat) : WF (scan l) ∧ hasOut (scan l) = false ∧
    sizeIR (scan l) = 188 ∧ ∀ t, cost (scan l) t = 31 + (t/5)*151 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := start_static
  obtain ⟨vw,_,vx,vo,vz,vc⟩ := step_static l
  simp [scan,WF,hasOut,sizeIR,cost,Aff.eval,regs,cTmp,hw,ho,hz,hc,vw,vx,vo,vz,vc]
  omega

theorem start_sem (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) :
    let v := semXIR (extractorInput c p log).toArray start s
    rd v.M 209 = toWord (posL p.size + 1) ∧ rd v.M 206 = toWord log.length := by
  let I := (extractorInput c p log).toArray
  let u := semXIR I (.blk [.const 209 (toWord 4)]) s
  let t := semXIR I (skip 1) u
  have hu : Inv u.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have hv : Inv t.M := inv_sem I (skip_static 1).1 hu
  have h4 : rd u.M 209 = toWord 4 := by
    unfold u
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  have hpos : rd t.M 209 = toWord (posL p.size) :=
    skip_sem I u hu 1 h4 (by decide) ((getD_toArray _ _).trans (tape_getD4 c p log)) hp
  have endp := tape_entries_end4 c p log (pL := posL p.size) rfl
  have hcount : I.getD (rd t.M 209).toNat 0 = toWord log.length := by
    rw [hpos,toNat_toWord (by omega),getD_toArray,tape_getD_posL4 c p log (pL := posL p.size) rfl]
  let w := semXIR I (.input 206 209) t
  have hw : Inv w.M := inv_sem I (by simp [WF]) hv
  have h209 := (frame I (.input 206 209) t (by simp [WF]) hv 209 (by decide)
    (by simp [Writes])).trans hpos
  have h206 : rd w.M 206 = toWord log.length := by
    have hz := hv.1
    unfold regs at hz
    unfold w
    rw [semXIR,rd_set_self (by omega),hcount]
  have hone : rd w.M cOne = toWord 1 := hw.2 0 (by decide)
  change rd w.M 209 = _ at h209
  dsimp only [start,semXIR_seq]
  rw [kc_blk_rd (by simp [Prim.dst]) I w hw.1]
  simp [kcEval,kcStep,upd,XOp.eval,h209,h206,hone,toWord_add]

theorem count_sem (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) :
    let v := semXIR (extractorInput c p log).toArray start s
    (rd (entryT 207 206 v.M) 207).toNat = log.length ∧
    log.length ≤ (extractorInput c p log).length / 5 := by
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have h5 := length_logEntries log
  rw [entries_length,← entryOff_length] at h5
  have hv := (start_sem c p log s hs hp ht).2
  have hz := hs.1
  unfold regs at hz
  dsimp only
  rw [rd_entryT (by rw [size_sem]; omega),hv,toNat_toWord (by omega)]
  exact ⟨rfl,by omega⟩

private theorem bounded_loop (I : Array Word) (t : Nat) (s : St) (a b : XIR)
    (ha : NoLoopT a) (hb : NoLoopT b)
    (hc : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat ≤ t / 5) :
    BoundsOk I t (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s := by
  have fixed (x : XIR) (hx : NoLoopT x) (v : St) : BoundsOk I t x v := boundsOk_of_noLoopT' hx v
  rw [BoundsOk,BoundsOk]
  exact ⟨fixed a ha s, by simpa [Aff.eval] using hc, fun _ _ => fixed b hb _⟩

theorem scan_bounds (c : Digest) (p : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : p.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64) (l : Nat) :
    BoundsOk (extractorInput c p log).toArray (extractorInput c p log).length (scan l) s := by
  obtain ⟨hc,hl⟩ := count_sem c p log s hs hp ht
  exact bounded_loop _ _ s start (step l) start_static.2.2.1 (step_static l).2.1
    (le_trans (le_of_eq hc) hl)

def update (l g m : Nat) (old : Nat) (e : ByteArray × Digest) : Nat :=
  if e.1 = request l g then
    if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8
  else old

theorem step_sem (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 2) (hg : g < groups l) (hm : m < 5) :
    let t := semXIR (extractorInput c p log).toArray (step l) s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log (k+1)) ∧
    (rd t.M (slot l g+m)).toNat = update l g m (rd s.M (slot l g+m)).toNat log[k] := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (visit l) s
  have hv : Inv v.M := inv_sem I (visit_static l).1 hs
  have hp' : rd v.M 209 = toWord (posL p.size + 1 + entryOff log k) :=
    (frame I _ s (visit_static l).1 hs 209 (by decide) (untouched l _ (by decide) (by decide))).trans hp
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have ho := entryOff_lt log hk le_rfl
  have hq' := (getD_toArray _ _).trans (tape_entry4 c p log (pL := posL p.size) rfl hk)
  have low := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  dsimp only [step,semXIR_seq]
  constructor
  · rw [skip_sem I v hv 5 hp' (by omega) hq' hq,entryOff_succ log hk,qWords]
    exact congrArg toWord (by clear * - hk; omega)
  · rw [hframe I _ v (skip_static 5).2.1 _ (by omega)]
    exact visit_log c p log hk hq ht s hs hz hp hl hg hm

/-- After k visits the cursor points exactly at entry k. Each group has
the last matching answer in the prefix, or its initial value if absent. -/
theorem prefix_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1))
    {l g m : Nat} (hl : l < 2) (hg : g < groups l) (hm : m < 5)
    (k : Nat) (hk : k ≤ log.length) :
    let t := iterL (semXIR (extractorInput c p log).toArray (step l)) 207 k s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log k) ∧
    (rd t.M (slot l g+m)).toNat =
      (log.take k).foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  unfold regs at high
  induction k with
  | zero => simpa [iterL,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < log.length := hk
    obtain ⟨hc',hr'⟩ := step_sem c p log hlt (hq _ (List.getElem_mem hlt)) ht t hi hsize hc hl hg hm
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by omega),
      List.take_succ_eq_append_getElem hlt,List.foldl_append,List.foldl_cons,List.foldl_nil,← hr]
    exact ⟨hc',hr'⟩

def enter (u : St) : St := ⟨entryT 207 206 u.M,u.o⟩

private theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl

private theorem init_loop (I : Array Word) (s : St) (a : XIR) (ha : WF a) (lo : Lo a)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (j : Nat) (hj : regs ≤ j) :
    let w := enter (semXIR I a s)
    Inv w.M ∧ XB.mem6B ≤ w.M.size ∧ rd w.M 209 = rd (semXIR I a s).M 209 ∧
      rd w.M j = rd s.M j := by
  let v := semXIR I a s
  have hv := inv_sem I ha hs
  have hsize : XB.mem6B ≤ (entryT 207 206 v.M).size := by
    rw [size_entryT]; unfold v; rw [size_sem]; exact hz
  have hw : Inv (entryT 207 206 v.M) :=
    inv_of_frame hv (size_entryT ..) (fun i hi => entryT_frame _ (by omega))
  exact ⟨hw,hsize,entryT_frame _ (by decide),
    (entryT_frame _ (by unfold regs at hj; omega)).trans (hframe I a s lo _ hj)⟩

theorem scan_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g m : Nat} (hl : l < 2) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (scan l) s).M (slot l g+m)).toNat =
      log.foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let w := enter (semXIR I start s)
  have high := (slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  obtain ⟨hw,hsize,hpos,hslot⟩ := init_loop I s start start_static.1 start_static.2.1 hs hz
    (slot l g+m) (by omega)
  have hc := hpos.trans (start_sem c p log s hs hp ht).1
  have e := (prefix_sem c p log hq ht w hw hsize hc hl hg hm log.length le_rfl).2
  rw [List.take_length] at e
  have n := (count_sem c p log s hs hp ht).1
  rw [scan,run_loop I s start (step l) log.length n]
  exact e.trans (congrArg (fun x : Word => log.foldl (update l g m) x.toNat) hslot)

end Packed674.S2.JointScan2L

namespace Packed674.S2.JointScan2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Balanced.Wire (preOutput)
open Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 10000

theorem missing (l g m : Nat) (log : Log) (h : request l g ∉ log.map Prod.fst) (z : Nat) :
    log.foldl (update l g m) z = z := by
  induction log generalizing z with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [List.foldl_cons,ih h.2,update,ite_eq_right (Ne.symm h.1)]

def lookup (log : Log) (l g : Nat) := log.find? fun e => e.1 = request l g

theorem fold_lookup (l g m : Nat) (log : Log) (h : (log.map Prod.fst).Nodup) (z : Nat) :
    log.foldl (update l g m) z =
      match lookup log l g with
      | none => z
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
  induction log with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at h
    by_cases he : e.1 = request l g
    · have hq : request l g ∉ es.map Prod.fst := he ▸ h.1
      rw [List.foldl_cons,missing l g m es hq]
      simp [lookup,List.find?,update,he]
    · rw [List.foldl_cons,update,ite_eq_right he,ih h.2]
      simp [lookup,List.find?,he]

abbrev initial := initStFinal
theorem initial_spec (x : List Word) :
    Inv (initial x).M ∧ XB.mem6B ≤ (initial x).M.size ∧
    ∀ i, regs ≤ i → rd (initial x).M i = 0 := by

  refine ⟨initStFinal_inv x, (initStFinal_size x).symm ▸ Nat.le_add_right _ _, ?_⟩
  intro i hi
  have hlo : Lo parseFinalIR := by
    simp [parseFinalIR,parseFinalPs,Lo,readAt,Prim.dst,regs,rA,rK,rB0,rIsK,rIsSz,rLen,
      rT,rSzLo,rSzHi,rIsB]
  rw [initial,initStFinal,hframe _ _ _ hlo i hi,initSt_M]
  unfold regs at hi
  simp only [runPrims,initPs,List.foldl,Prim.run,cOne,cBase,cRed,c63]
  simp only [rd_set_ne (show 3 ≠ i by omega),rd_set_ne (show 2 ≠ i by omega),
    rd_set_ne (show 1 ≠ i by omega),rd_set_ne (show 0 ≠ i by omega)]
  simp [Lvm.X.rd,Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
  split <;> rfl

def point (M : Mem) (l j : Nat) : Option Nat :=
  if (rd M (slot l (j/4)+4)).toNat = 1 then
    some (rd M (slot l (j/4)+j%4)).toNat
  else none

theorem point_spec (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    {l j : Nat} (hl : l < 2) (hj : j/4 < groups l) :
    point (preOutput (scan l) (extractorInput c p log)).M l j =
      (lookup log l (j/4)).map (fun e => Wire.le (Wire.bytes e.2) (8*(j%4)) 8) := by
  let x := extractorInput c p log
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have high := (slot_bounds hl (lt_of_lt_of_le hj (groups_le _))).1
  have hw (m : Nat) (hm : m < 5) : (rd (preOutput (scan l) x).M (slot l (j/4)+m)).toNat =
      match lookup log l (j/4) with
      | none => 0
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
    have he := scan_sem c p log hq ht hp (initial x) hi hz hl hj hm
    rw [h0 _ (by omega),fold_lookup _ _ _ _ hd] at he
    exact he
  unfold point
  rw [hw 4 (by decide),hw (j%4) (by omega)]
  cases lookup log l (j/4) <;> simp [show j%4 ≠ 4 by omega]

end Packed674.S2.JointScan2L

namespace Packed674.S2.Layer2L
open RecursionFast Lvm6.Balanced Packed674.S2.JointScan2L
open Packed674.S2.JointDomain2L

theorem trial_groups2L (l : Layer2L) : 4 * groups l.idx = l.sites := by cases l <;> decide

theorem extract_trial_point2L (c : Digest) (π : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c π log).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    (l : Layer2L) (j : Nat) (hj : j < l.sites) :
    JointScan2L.point (Wire.preOutput (scan l.idx) (extractorInput c π log)).M l.idx j =
      ((OProg.query (DomainLog.request l.idx (j / 4)) fun d =>
          .ret (Packed674.Layer.little ⟨d.toArray⟩ (8 * (j % 4)) 8)).runLog log) := by
  have hl : l.idx < 2 := by cases l <;> decide
  have hg : j / 4 < groups l.idx := by
    cases l <;> simp [Layer2L.sites, groups, Layer2L.idx] at hj ⊢ <;> omega
  rw [point_spec c π log hq ht hp hd hl hg, OProg.runLog]
  unfold lookup
  change _ = (log.find? (fun e => decide (e.1 = request l.idx (j / 4)))).bind _
  cases log.find? (fun e => decide (e.1 = request l.idx (j / 4))) with
  | none => rfl
  | some e =>
    simp only [Option.bind_some, Option.map_some, OProg.runLog,
      Packed674.Layer.little_eq e.2 (8 * (j % 4)) (by omega)]

end Packed674.S2.Layer2L

namespace Packed674.S2.TrialRows2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.Balanced Lvm6.Balanced.Rows
open Lvm6.Balanced.Adaptive.DensePruning
open Packed674.S2.RowFold2L Packed674.S2.JointScan2L
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

theorem scans2L (t : Nat) :
    sizeIR (scan 0) + sizeIR (scan 1) = 376 ∧
    cost (scan 0) t + cost (scan 1) t ≤ 62 + 61 * t := by
  obtain ⟨_, _, a, b⟩ := scan_static 0
  obtain ⟨_, _, c, d⟩ := scan_static 1
  rw [a, c, b, d]
  omega

def seek2L (l : Fin 2) : XIR :=
  .seq seekInit (.loopK 198 199 (toWord (quota2L l)) seekBody)

theorem seek2L_static (l : Fin 2) : WF (seek2L l) ∧ NoLoopT (seek2L l) ∧ hasOut (seek2L l) = false ∧
    LoK (seek2L l) ∧ sizeIR (seek2L l) = 26 ∧ ∀ t, cost (seek2L l) t = 16 + 10 * quota2L l := by
  have h : quota2L l < 2^64 := by have := (quota2L_bound l).1; omega
  simp +decide [seek2L, seekInit, seekBody, WF, Writes, NoLoopT, hasOut, LoK,
    sizeIR, cost, blkSteps, toNat_toWord h]
  omega

theorem seek2L_start (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 2) :
    let u := semXIR I seekInit s
    Inv u.M ∧ rd u.M 199 = rd s.M countAddr ∧
      SeekInv s.M 0 ⟨entryK 198 199 (toWord (quota2L l)) u.M, u.o⟩ := by
  let p : List Prim := [.const 200 (toWord coords), .const 201 0, .const 203 (toWord countAddr)]
  let v := semXIR I (.blk p) s
  have hv : Inv v.M := inv_sem I (by simp [p, WF, Prim.dst]) hs
  have hr : rd v.M = kcEval p (rd s.M) := kc_blk_rd (by simp [p, Prim.dst]) I s hs.1
  have ha : rd v.M 203 = toWord countAddr := by rw [hr]; simp [p, kcEval, kcStep, upd]
  obtain ⟨hn, hf, hu⟩ := load_sem I v hv (d := 199) (by decide) (by decide) ha (by decide)
  dsimp only [seekInit, semXIR_seq, SeekInv]
  refine ⟨hu, hn.trans ?_, inv_entryK hu (by decide), ?_, ?_, ?_, ?_⟩
  · rw [hr]; simp [p, kcEval, kcStep, upd, countAddr]
  · rw [entryK_frame _ (by decide) (by decide), hf _ (by decide), hr]
    simp [p, kcEval, kcStep, upd]
  · rw [entryK_frame _ (by decide) (by decide), hf _ (by decide), hr]
    simp [p, kcEval, kcStep, upd]
  · intro i
    have h : regs ≤ coords + i := by unfold coords countAddr regs; omega
    have hb : 256 ≤ coords + i := h
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega), hf _ (by omega),
      hframe I (.blk p) s (by simp [p, Lo, Prim.dst, regs]) _ h]
  · rw [entryK_frame _ (by decide) (by decide), hf _ (by decide), hr]
    simp [p, kcEval, kcStep, upd, Seen]

theorem seek2L_sem (I : Array Word) (s : St) (hs : Inv s.M) (l : Fin 2)
    {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota2L l) :
    let v := semXIR I (seek2L l) s
    SeekInv s.M n v ∧ rd v.M 199 = toWord n ∧
    (∀ k, regs ≤ k → rd v.M k = rd s.M k) ∧
    (∀ i < 198, i ≠ cTmp → rd v.M i = rd s.M i) ∧ rd v.M 209 = rd s.M 209 := by
  obtain ⟨hw, _, _, hl, _⟩ := seek2L_static l
  obtain ⟨hu, he, h0⟩ := seek2L_start I s hs l
  have hb := (quota2L_bound l).1
  let u := semXIR I seekInit s
  have hc' : rd u.M 199 = toWord n := he.trans hc
  refine ⟨?_, ?_, hframeK I _ s hl, ?_, ?_⟩
  · rw [seek2L, semXIR_seq, semXIR, seek_count _ hu hc' hn (by omega)]
    have step' : ∀ j v, j < n → SeekInv s.M j v →
        SeekInv s.M (j + 1) (decS 198 (semXIR I seekBody v)) :=
      fun j v hj hh => seek_next I _ j v (by omega) hh
    simpa only [Nat.zero_add] using iterL_ind (SeekInv s.M) step' n 0 _ (by omega) h0
  · rw [seek2L, semXIR_seq]
    exact (frame I _ u hw.2 hu 199 (by decide)
      (by simp [seekBody, Writes, Prim.dst, cTmp])).trans hc'
  · intro i hi ht
    exact frame I _ s hw hs i (by unfold regs; omega) (by
      simp [seek2L, seekInit, seekBody, Writes, Prim.dst, ht]; omega)
  · exact frame I _ s hw hs 209 (by decide) (by simp [seek2L, seekInit, seekBody, Writes, Prim.dst, cTmp])

def room2L (l : Fin 2) : XIR := .blk [.const 207 (toWord (quota2L l)), .op .ltu 207 199 207]
def retain2L (l : Fin 2) : XIR := .seq (seek2L l) (.seq (room2L l)
  (.ite 201 (.blk []) (.ite 207 save (.blk []))))

theorem retain2L_static (l : Fin 2) : WF (retain2L l) ∧ NoLoopT (retain2L l) ∧
    hasOut (retain2L l) = false ∧ ¬ Writes (retain2L l) 196 ∧ ¬ Writes (retain2L l) crP ∧
    sizeIR (retain2L l) = 60 ∧ ∀ t, cost (retain2L l) t = 45 + 10 * quota2L l := by
  obtain ⟨hw, hn, ho, _, hs, hc⟩ := seek2L_static l
  have hh : ¬ Writes (seek2L l) 196 ∧ ¬ Writes (seek2L l) crP := by
    simp +decide [seek2L, seekInit, seekBody, Writes, crP]
  simp +decide [retain2L, save, savePrep, room2L, WF, NoLoopT, hasOut, Writes, Prim.dst, hw, hn, ho,
    hh.1, hh.2, sizeIR, cost, blkSteps, hs, hc]
  omega

theorem room2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {n : Nat} (hc : rd s.M 199 = toWord n) (hn : n ≤ quota2L l) :
    let v := semXIR I (room2L l) s
    (rd v.M 207 ≠ 0 ↔ n < quota2L l) ∧ ∀ i, i ≠ 207 → rd v.M i = rd s.M i := by
  have hb : quota2L l < 2^64 := by have := (quota2L_bound l).1; omega
  have hr : rd (semXIR I (room2L l) s).M =
      kcEval [.const 207 (toWord (quota2L l)), .op .ltu 207 199 207] (rd s.M) :=
    kc_blk_rd (by simp [Prim.dst]) I s hs.1
  constructor
  · rw [hr]
    simp [kcEval, kcStep, upd, XOp.eval, hc, BitVec.lt_def,
      toNat_toWord (by omega : n < 2^64), toNat_toWord hb]
  · intro i hi; rw [hr]; simp [kcEval, kcStep, upd, hi]

theorem retain2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota2L l) :
    let v := semXIR I (retain2L l) s
    rd v.M 209 = rd s.M 209 ∧
    ∀ i, regs ≤ i → rd v.M i =
      if n < quota2L l ∧ ¬ Seen s.M (rd s.M 187) n then Saved s.M n i else rd s.M i := by
  let u := semXIR I (seek2L l) s
  let w := semXIR I (room2L l) u
  obtain ⟨⟨hu, ha, hx, _, hb⟩, hcount, hf, hk, h209⟩ := seek2L_sem I s hs l hc hn
  have hw : Inv w.M := inv_sem I (by simp [room2L, WF, Prim.dst]) hu
  obtain ⟨he, hg⟩ := room2L_sem l I u hu hcount hn
  have hw_regs (i : Nat) (hi : regs ≤ i) : rd w.M i = rd s.M i :=
    (hg i (by unfold regs at hi; omega)).trans (hf i hi)
  have hw_sz : XB.mem6B ≤ w.M.size := by unfold w u; rw [size_sem, size_sem]; exact hz
  have h201 : rd w.M 201 = rd u.M 201 := hg 201 (by decide)
  have h199 : rd w.M 199 = toWord n := (hg 199 (by decide)).trans hcount
  have h200 : rd w.M 200 = toWord (coords + n) := (hg 200 (by decide)).trans ha
  have h187 : rd w.M 187 = rd s.M 187 := (hg 187 (by decide)).trans hx
  have hcrP : rd w.M crP = rd s.M crP := (hg crP (by decide)).trans (hk crP (by decide) (by decide))
  have hw209 : rd w.M 209 = rd s.M 209 := (hg 209 (by decide)).trans h209
  rw [retain2L, semXIR_seq, semXIR_seq, semXIR]
  change let v := if rd w.M 201 = 0 then semXIR I (.ite 207 save (.blk [])) w else semXIR I (.blk []) w
    rd v.M 209 = rd s.M 209 ∧ _
  by_cases hseen : rd u.M 201 = 0
  · rw [h201, ite_eq_left hseen, semXIR]
    by_cases hroom : rd w.M 207 = 0
    · rw [ite_eq_left hroom]
      have hnl : ¬ (n < quota2L l ∧ ¬ Seen s.M (rd s.M 187) n) := fun h => (he.mpr h.1) hroom
      rw [empty_block]
      exact ⟨hw209, fun i hi => by rw [ite_eq_right hnl]; exact hw_regs i hi⟩
    · rw [ite_eq_right hroom]
      have hcond : n < quota2L l ∧ ¬ Seen s.M (rd s.M 187) n := ⟨he.mp hroom, hb.mp hseen⟩
      have hlt : n < 65554 := lt_of_lt_of_le hcond.1 (quota2L_bound l).1
      have hsav := save_sem I w hw hw_sz hlt h199 h200
      have hsave_wf : WF save := by simp [save, savePrep, WF, Prim.dst, cTmp]
      have hsave_209 : rd (semXIR I save w).M 209 = rd w.M 209 :=
        frame I save w hsave_wf hw 209 (by decide) (by simp [save, savePrep, Writes, Prim.dst, cTmp])
      refine ⟨hsave_209.trans hw209, fun i hi => ?_⟩
      rw [hsav i hi, ite_eq_left hcond]
      unfold Saved
      simp only [hcrP, h187, hw_regs i hi]
  · rw [h201, ite_eq_right hseen]
    have hnl : ¬ (n < quota2L l ∧ ¬ Seen s.M (rd s.M 187) n) := fun h => hseen (hb.mpr h.2)
    rw [empty_block]
    exact ⟨hw209, fun i hi => by rw [ite_eq_right hnl]; exact hw_regs i hi⟩

theorem retain2L_outside (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) {n : Nat} (hc : rd s.M countAddr = toWord n) (hn : n ≤ quota2L l) :
    Outside s.M (semXIR I (retain2L l) s).M := by
  obtain ⟨hp, hf⟩ := retain2L_sem l I s hs hz hc hn
  refine ⟨size_sem I _ _, hp, fun i hi ho => ?_⟩
  rw [hf i hi]
  split
  next h =>
    have := (quota2L_bound l).1
    have hb : countAddr < coords ∧ positions = coords + 65554 := by decide
    rw [Saved, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  next => rfl

theorem retain2L_stores {n : Nat} (x : Fin n → Word) (l : Fin 2) (I : Array Word) (s : St)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) {xs : List (Fin n)} (h : Stores x s.M xs)
    (hn : xs.length ≤ quota2L l) (i : Fin n) (hx : rd s.M 187 = x i) (hp : rd s.M crP = toWord i.val) :
    Stores x (semXIR I (retain2L l) s).M
      (if xs.length < quota2L l ∧ x i ∉ xs.map x then xs ++ [i] else xs) := by
  obtain ⟨_, hf⟩ := retain2L_sem l I s hs hz h.1 hn
  simp only [hx, stored_seen x h] at hf
  split
  next he =>
    exact stores_append x h (he.1.trans_le (quota2L_bound l).1) i hx hp
      (fun j hj => (hf j hj).trans (ite_eq_left he))
  next he =>
    exact stores_frame x h (fun j hj => (hf j hj).trans (ite_eq_right he))

def acceptRow2L (l : Fin 2) (test : XIR) : XIR := .seq test (.ite 208 (retain2L l) (.blk []))

def SafeProbe2L (a : XIR) := WF a ∧ NoLoopT a ∧ hasOut a = false ∧
  ¬ Writes a 196 ∧ ¬ Writes a cursor

def beginScan2L (l : Fin 2) : XIR :=
  .blk [.const cursor 0, .const 197 (toWord (JointPrice2L.points l))]
def step2L (takeRow : XIR) : XIR := .seq takeRow advance
def scanRows2L (l : Fin 2) (takeRow : XIR) : XIR :=
  .seq (beginScan2L l) (.loopK 196 197 (toWord (JointPrice2L.points l)) (step2L takeRow))

theorem count2L_lt (l : Fin 2) : JointPrice2L.points l < 2^64 := by
  fin_cases l <;> decide

theorem scan2L_run (I : Array Word) (l : Fin 2)
    (a : XIR) (ha : WF a) (hc : ¬ Writes a cursor)
    (P : Nat → Mem → Prop) (stable : Stable P)
    (consume : ∀ j (v : St), j < JointPrice2L.points l → Inv v.M → P j v.M → rd v.M cursor = toWord j →
      P (j + 1) (semXIR I a v).M)
    (s : St) (hs : Inv s.M) (h0 : P 0 s.M) :
    let v := semXIR I (scanRows2L l a) s
    Inv v.M ∧ P (JointPrice2L.points l) v.M ∧ rd v.M cursor = toWord (JointPrice2L.points l) := by
  let u := semXIR I (beginScan2L l) s
  have hw : WF (beginScan2L l) := by simp [beginScan2L, WF, Prim.dst, cursor]
  have hu : Inv u.M := inv_sem I hw hs
  have hu' : rd u.M 197 = toWord (JointPrice2L.points l) ∧ rd u.M cursor = toWord 0 := by
    unfold u beginScan2L
    rw [kc_blk_rd (by simp [Prim.dst, cursor]) I s hs.1]
    simp [kcEval, kcStep, upd, cursor, toWord_zero']
  let Q : Nat → St → Prop := fun j v => Inv v.M ∧ P j v.M ∧ rd v.M cursor = toWord j
  change Q (JointPrice2L.points l) (semXIR I (scanRows2L l a) s)
  rw [scanRows2L, semXIR_seq]
  refine loopK_run I (c := 196) (n := 197) (step2L a) Q u hu (by decide)
    (by decide) (by decide) hu'.1 (count2L_lt l) ?_ ?_
  · dsimp only [Q]
    refine ⟨inv_entryK hu (by decide),
      stable 0 s.M (entryK 196 197 (toWord (JointPrice2L.points l)) u.M) h0 (by simp [u]) ?_ ?_, ?_⟩
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (JointPrice2L.points l)) u.M
        (by decide) (by decide)).trans
        (frame I _ s hw hs 209 (by decide) (by simp [beginScan2L, Writes, Prim.dst, cursor]))
    · intro k hk
      unfold regs at hk
      exact (entryK_frame (c := 196) (n := 197) (K := toWord (JointPrice2L.points l)) u.M
        (by omega) (by unfold cTmp; omega)).trans
        (hframe I (beginScan2L l) s (by simp [beginScan2L, Lo, Prim.dst, cursor, regs]) k hk)
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (JointPrice2L.points l)) u.M
        (by decide) (by decide)).trans hu'.2
  · intro j w hj hq
    dsimp only [Q] at hq ⊢
    obtain ⟨hi, hp, hpos⟩ := hq
    rw [step2L, semXIR_seq]
    have hnext := consume j w hj hi hp hpos
    let z := semXIR I a w
    have hz : Inv z.M := inv_sem I ha hi
    have hzj : rd z.M cursor = toWord j := (frame I _ w ha hi cursor (by decide) hc).trans hpos
    obtain ⟨hi', hj'', hk⟩ := advance_sem I z hz hzj
    change Inv (decS 196 (semXIR I advance z)).M ∧
      P (j + 1) (decS 196 (semXIR I advance z)).M ∧
      rd (decS 196 (semXIR I advance z)).M cursor = toWord (j + 1)
    refine ⟨hi', stable (j + 1) z.M (decS 196 (semXIR I advance z)).M hnext (by simp)
      (hk 209 (by decide) (by decide) (by decide)) ?_, hj''⟩
    intro k hkr
    unfold regs at hkr
    exact (rd_decS (c := 196) (i := k) (by omega) (semXIR I advance z)).trans
      (hframe I advance z (by simp [advance, Lo, Prim.dst, cursor, regs]) k hkr)

def collect2L (l : Fin 2) (test : XIR) : XIR := .seq resetRows (scanRows2L l (acceptRow2L l test))

theorem accept2L_safe (l : Fin 2) {test : XIR} (h : SafeProbe2L test) :
    SafeProbe2L (acceptRow2L l test) ∧ sizeIR (acceptRow2L l test) = sizeIR test + 63 ∧
    ∀ t, cost (acceptRow2L l test) t = cost test t + 47 + 10 * quota2L l := by
  obtain ⟨hw, hn, ho, hc, hp⟩ := h
  obtain ⟨aw, an, ao, ac, _, az, at'⟩ := retain2L_static l
  have ap : ¬ Writes (retain2L l) cursor := by
    simp +decide [retain2L, seek2L, seekInit, seekBody, room2L, save, savePrep, Writes, Prim.dst, cursor]
  simp [acceptRow2L, SafeProbe2L, WF, NoLoopT, hasOut, Writes, sizeIR, cost, blkSteps, hw, hn, ho, hc, hp,
    aw, an, ao, ac, ap, az, at']
  intro t; omega

theorem collect2L_static (l : Fin 2) {test : XIR} (safe : SafeProbe2L test) :
    WF (collect2L l test) ∧ NoLoopT (collect2L l test) ∧ hasOut (collect2L l test) = false ∧
    sizeIR (collect2L l test) = sizeIR test + 90 ∧
    ∀ t, cost (collect2L l test) t =
      21 + JointPrice2L.points l * (cost test t + 52 + 10 * quota2L l) := by
  obtain ⟨⟨hw, hn, ho, hc, _⟩, hs, ht⟩ := accept2L_safe l safe
  simp [collect2L, scanRows2L, resetRows, step2L, beginScan2L, advance, WF, NoLoopT, hasOut, Writes,
    Prim.dst, hw, hn, ho, hc, sizeIR, cost, blkSteps, hs, ht, cursor, cTmp, regs,
    toNat_toWord (count2L_lt l)]
  constructor
  · omega
  · intro t; ring

section CollectSem2L
variable {l : Fin 2} (x : Fin (JointPrice2L.points l) → Word)
  (ok : Fin (JointPrice2L.points l) → Bool)

def chosen2L (j : Nat) := Select.pick x ok ((List.finRange _).take j) (quota2L l)

theorem chosen2L_bound (j : Nat) : (chosen2L x ok j).length ≤ quota2L l := by
  simp [chosen2L, Select.pick]

theorem chosen2L_next (j : Nat) (hj : j < JointPrice2L.points l) :
    let i : Fin (JointPrice2L.points l) := ⟨j, hj⟩
    let a := chosen2L x ok j
    chosen2L x ok (j + 1) =
      if ok i = true ∧ a.length < quota2L l ∧ x i ∉ a.map x then a ++ [i] else a := by
  unfold chosen2L
  rw [List.take_succ_eq_append_getElem (by simpa using hj), List.getElem_finRange]
  exact Select.pick_append x ok _ _ _

def ProbeOk2L (I : Array Word) (M : Mem) (test : XIR) : Prop :=
  ∀ (i : Fin (JointPrice2L.points l)) (v : St), Inv v.M → Outside M v.M → rd v.M cursor = toWord i.val →
    let u := semXIR I test v
    rd u.M 209 = rd v.M 209 ∧ (∀ k, regs ≤ k → rd u.M k = rd v.M k) ∧
    (rd u.M 208 ≠ 0 ↔ ok i = true) ∧ (ok i = true → rd u.M 187 = x i) ∧ rd u.M crP = toWord i.val

def Collected2L (M : Mem) (j : Nat) (N : Mem) : Prop := Outside M N ∧ Stores x N (chosen2L x ok j)

theorem collected2L_stable (M : Mem) : Stable (Collected2L x ok M) := by
  intro j A B h he hp hf
  exact ⟨h.1.trans ⟨he, hp, fun k hk _ => hf k hk⟩, stores_frame x h.2 hf⟩

theorem accept2L_sem (I : Array Word) (M : Mem)
    (hz : XB.mem6B ≤ M.size) {test : XIR} (safe : SafeProbe2L test) (good : ProbeOk2L x ok I M test)
    (j : Nat) (v : St) (hj : j < JointPrice2L.points l) (hv : Inv v.M) (h : Collected2L x ok M j v.M)
    (hp : rd v.M cursor = toWord j) :
    Collected2L x ok M (j + 1) (semXIR I (acceptRow2L l test) v).M := by
  let i : Fin (JointPrice2L.points l) := ⟨j, hj⟩
  let u := semXIR I test v
  obtain ⟨he, hf, hb, hx, hpos⟩ := good i v hv h.1 hp
  have hu : Inv u.M := inv_sem I safe.1 hv
  have ht : Collected2L x ok M j u.M := collected2L_stable x ok M j v.M u.M h (size_sem I test v) he hf
  have hz' : XB.mem6B ≤ u.M.size := ht.1.1.symm ▸ hz
  change rd u.M 208 ≠ 0 ↔ ok i = true at hb
  rw [acceptRow2L, semXIR_seq, semXIR]
  by_cases hy : ok i = true
  · rw [ite_eq_right (hb.mpr hy)]
    refine ⟨ht.1.trans (retain2L_outside l I u hu hz' ht.2.1 (chosen2L_bound x ok j)), ?_⟩
    rw [chosen2L_next x ok j hj]
    change Stores x (semXIR I (retain2L l) u).M (if ok i = true ∧ _ then _ else _)
    simp only [hy, true_and]
    exact retain2L_stores x l I u hu hz' ht.2 (chosen2L_bound x ok j) i (hx hy) hpos
  · have hn := not_not.mp (mt hb.mp hy)
    rw [ite_eq_left hn, empty_block]
    refine ⟨ht.1, ?_⟩
    rw [chosen2L_next x ok j hj, ite_eq_right (fun k => hy k.1)]
    exact ht.2

theorem collect2L_run (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe2L test) (good : ProbeOk2L x ok I s.M test) :
    let v := semXIR I (collect2L l test) s
    Inv v.M ∧ Outside s.M v.M ∧ Stores x v.M (Select.pick x ok (List.finRange _) (quota2L l)) := by
  let u := semXIR I resetRows s
  obtain ⟨hu, he, hc⟩ := reset_sem I s hs hz
  have h0 : Collected2L x ok s.M 0 u.M := by
    refine ⟨he, ?_⟩
    simp [Stores, chosen2L, Select.pick, Select.scan]
    exact hc
  obtain ⟨hw, _, _, _, hc'⟩ := (accept2L_safe l safe).1
  obtain ⟨hv, ⟨hout, hstore⟩, _⟩ := scan2L_run I l _ hw hc'
    _ (collected2L_stable x ok s.M) (accept2L_sem x ok I s.M hz safe good) u hu h0
  refine ⟨hv, hout, ?_⟩
  unfold chosen2L at hstore
  rw [List.take_of_length_le (by simp)] at hstore
  exact hstore

end CollectSem2L

def addresses2L (l : Fin 2) : List Prim :=
  [.const 188 (toWord 4), .op .divu 189 crP 188, .op .remu 190 crP 188,
   .const 191 (toWord 5), .op .mul 189 191 189, .const 191 (toWord (JointScan2L.base l.val)),
   .op .add 189 191 189, .op .add 190 189 190, .op .add 189 189 188]

def coordinate2L (l : Fin 2) : XIR := .seq (.blk (addresses2L l)) (.seq (.load 187 190) (.load 192 189))

theorem address2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^64) :
    let v := semXIR I (.blk (addresses2L l)) s
    rd v.M 190 = toWord (JointScan2L.slot l.val (j / 4) + j % 4) ∧
    rd v.M 189 = toWord (JointScan2L.slot l.val (j / 4) + 4) := by
  dsimp only
  rw [kc_blk_rd (by simp [addresses2L, Prim.dst]) I s hs.1]
  simp [addresses2L, kcEval, kcStep, upd, show crP ≠ 188 by decide, show crP ≠ 189 by decide,
    hpos, divu_toWord hj (by decide : 4 < 2^64), remu_toWord hj (by decide : 4 < 2^64),
    mul_toWord, add_toWord, JointScan2L.slot]

theorem coord2L_static (l : Fin 2) : Local (coordinate2L l) ∧ sizeIR (coordinate2L l) = 21 ∧
    ∀ t, cost (coordinate2L l) t = 21 := by
  simp [coordinate2L, addresses2L, Local, WF, Lo, NoLoopT, hasOut, Writes, Prim.dst, regs, crP,
    sizeIR, cost, blkSteps]

theorem coord2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < JointPrice2L.points l) :
    let v := semXIR I (coordinate2L l) s
    (if (rd v.M 192).toNat = 1 then some (rd v.M 187).toNat else none) = JointScan2L.point s.M l.val j ∧
    ∀ k < 187, rd v.M k = rd s.M k := by
  let u := semXIR I (.blk (addresses2L l)) s
  have hw := (coord2L_static l).1.1
  have hl := (coord2L_static l).1.2.1
  have hu : Inv u.M := inv_sem I hw.1 hs
  have hsmall := hj.trans_le (show JointPrice2L.points l ≤ 2^25 by fin_cases l <;> decide)
  obtain ⟨ha, hb⟩ := address2L_sem l I s hs hpos (by omega)
  obtain ⟨h1, h2, h3⟩ := JointScan2L.slot_bounds l.isLt (show j / 4 < 2^23 by omega)
  unfold XB.mem6B at h3
  obtain ⟨hx, hf, ht⟩ := load_sem I u hu (d := 187) (by decide) (by decide) ha (by omega)
  obtain ⟨hy, hg, _⟩ := load_sem I _ ht (d := 192) (by decide) (by decide)
    ((hf 189 (by decide)).trans hb) (by omega)
  dsimp only
  constructor
  · rw [coordinate2L, semXIR_seq, semXIR_seq, hy, hg 187 (by decide), hx,
      hf _ (by unfold regs at h1; omega), hframe I _ s hl.1 _ (by omega), hframe I _ s hl.1 _ (by omega)]
    rfl
  · intro k hk
    exact frame I _ s hw hs k (by unfold regs; omega) (by
      simp [coordinate2L, addresses2L, Writes, Prim.dst]; omega)

end Packed674.S2.TrialRows2L
