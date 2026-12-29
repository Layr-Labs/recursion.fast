import TruncatedDigest
import LvmXOut
import LvmSchedLit
import LvmXLookup
import Lvm6XLeaf
import ProjectedTapeWords

-- LvmXOutSeg.lean
section
section
-- adapted from rf-k/submissions/flock-recursive/lean/FRXOut.lean@kk/base
-- (8bff272b; section `G6_FRNodeReadS`: `Seg`, `segOut`, `segLen`, `catL`; section `G6_FRXOut`: the
-- compiler `segIR` and its proofs), with FR's helpers `LoKSg`, `hframeKSg`, `entryK_countSg`,
-- `inv_entryKSg`, `inv_decSSg`, `shr_toWordSg`, `shl_toWordSg`, `and_one_toWordSg` from `FRXRead.lean@kk/base`
-- and `noW_lo` from `FRXNd4.lean@kk/base`. Changes for lvm (WP-13a): namespace `Lvm.X`; FR's
-- position-bit sibling `sib` (and `sibW`, `sibHit`, `sibH`, `sibP`, `sibIR`) is replaced by the
-- compare-based `sibc`; new: the contiguous address shape `apC`, the cost/size/output bounds.
namespace Lvm.X
open RecursionFast
inductive Seg where
  | nil
  | cat (a b:Seg)
  | wd (x:Word)
  | cp (o n:ℕ)
  | rep (c s:ℕ) (body:Seg)
  | shw (o:ℕ)
  | sh8 (o:ℕ)
  | kite (a b:Seg)
  | sibc (o:ℕ)
def projectSiblingWord (j:Nat) (w:Word):Word :=
  if j=3 then Multiproof.TruncatedMerkle.wordLabel w else w
def segOut (W:ℕ→Word) (κ:Bool):ℕ→Seg→List Word
  | _,.nil => []
  | b,.cat x y => segOut W κ b x ++ segOut W κ b y
  | _,.wd x => [x]
  | b,.cp o n => (List.range n).map fun j => W (b + o + j)
  | b,.rep c s x => (List.range c).flatMap fun j => segOut W κ (b + s * j) x
  | b,.shw o => [(W (b + o) >>> 8) + (W (b + o + 1) <<< 56)]
  | b,.sh8 o => [W (b + o) >>> 8]
  | b,.kite x y => if κ then segOut W κ b x else segOut W κ b y
  | b,.sibc o =>
    if (List.range 4).map (fun j => W (b + o + 1 + j))=(List.range 4).map (fun j => projectSiblingWord j (W (b + o - 4 + j)))
    then (List.range 4).map (fun j => W (b + o + 5 + j))
    else (List.range 4).map (fun j => W (b + o + 1 + j))
def segLen (κ:Bool):Seg→ℕ
  | .nil => 0
  | .cat x y => segLen κ x + segLen κ y
  | .wd _ | .shw _ | .sh8 _ => 1
  | .cp _ n => n
  | .rep c _ x => c * segLen κ x
  | .kite x y => if κ then segLen κ x else segLen κ y
  | .sibc _ => 4
theorem segOut_length (W:ℕ→Word) (κ:Bool) : ∀ (s:Seg) (b:ℕ),
    (segOut W κ b s).length=segLen κ s
  | .nil,_ => rfl
  | .cat x y,b => by simp [segOut,segLen,segOut_length W κ x,segOut_length W κ y]
  | .wd _,_ => rfl
  | .cp _ _,_ => by simp [segOut,segLen]
  | .rep c s x,b => by
    simp [segOut,segLen,List.length_flatMap,segOut_length W κ x]
  | .shw _,_ => rfl
  | .sh8 _,_ => rfl
  | .kite x y,b => by cases κ <;> simp [segOut,segLen,segOut_length W _ x,segOut_length W _ y]
  | .sibc o,b => by simp only [segOut,segLen]; split <;> simp
theorem flatMap_single {α β:Type} (l:List α) (f:α→β):l.flatMap (fun x => [f x])=l.map f:=by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,ih]
attribute [local irreducible] entryK storeM runPrims
                         def oU:ℕ:=200
                            def oR:ℕ:=201
                                 def oX:ℕ:=202
                         def oAd:ℕ:=203
                        def oT1:ℕ:=204
                        def oT2:ℕ:=205
                        def oT3:ℕ:=206
                  def oK:ℕ:=207
                                                  def oY:ℕ:=208
                               def oKF:ℕ:=209
                         def oCp:ℕ:=210
                       def oNp:ℕ:=211
                       def oB2:ℕ:=223
                                              def oFl:ℕ:=224
                                       def oCd (d:ℕ):ℕ:=226 + 3 * d
                                     def oNd (d:ℕ):ℕ:=227 + 3 * d
                              def oBd (d:ℕ):ℕ:=228 + 3 * d
structure AP where
  m1:ℕ
  s3:ℕ
  s4:ℕ
  st:ℕ
def addrW (ap:AP) (R x:Word):Word :=
  XOp.add.eval (XOp.add.eval (XOp.add.eval R
    (XOp.shl.eval (XOp.and.eval (XOp.shr.eval x (toWord 1)) (toWord ap.m1)) (toWord ap.st)))
    (XOp.shl.eval (XOp.shr.eval x (toWord ap.s3)) (toWord ap.s4))) (XOp.and.eval x 1)
def src (M:Mem) (ap:AP) (R:ℕ) (n:ℕ):Word:=rd M (addrW ap (toWord R) (toWord n)).toNat
def apC:AP:=⟨1099511627775,63,0,1⟩
def ldPs (ap:AP):List Prim :=
  [.const oK (toWord 1),.op .shr oT1 oU oK,.const oK (toWord ap.m1),.op .and oT1 oT1 oK,
   .const oK (toWord ap.st),.op .shl oT1 oT1 oK,.const oK (toWord ap.s3),.op .shr oT2 oU oK,
   .const oK (toWord ap.s4),.op .shl oT2 oT2 oK,.op .and oT3 oU cOne,.op .add oAd oR oT1,
   .op .add oAd oAd oT2,.op .add oAd oAd oT3]
def ldw (ap:AP):XIR := .seq (.blk (ldPs ap)) (.load oX oAd)
def cpIR (ap:AP) (rb o n:ℕ):XIR :=
  .seq (.blk [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)])
    (.loopK oCp oNp (toWord n) (.seq (ldw ap) (.seq (.out oX) (.blk [.op .add oU oU cOne]))))
def cmpMask (projected:Bool):List Prim :=
  if projected then [.const oK Multiproof.TruncatedMerkle.trimBits,.op .shr oY oY oK,.op .shl oY oY oK] else []
def cmpW (ap:AP) (rb oa ob:ℕ) (projected:Bool:=false):XIR :=
  .seq (.blk [.const oK (toWord oa),.op .add oU rb oK])
    (.seq (ldw ap) (.seq (.blk [.op .or oY oX oX,.const oK (toWord ob),.op .add oU rb oK])
      (.seq (ldw ap) (.blk (cmpMask projected ++ [.op .eq oB2 oX oY,.op .and oFl oFl oB2])))))
def sibcIR (ap:AP) (rb o:ℕ):XIR :=
  .seq (.blk [.const oFl 1])
    (.seq (cmpW ap rb (o - 4) (o + 1)) (.seq (cmpW ap rb (o - 3) (o + 2))
      (.seq (cmpW ap rb (o - 2) (o + 3)) (.seq (cmpW ap rb (o - 1) (o + 4) true)
        (.ite oFl (cpIR ap rb (o + 5) 4) (cpIR ap rb (o + 1) 4))))))
def segIR (ap:AP):ℕ→Seg→XIR
  | _,.nil => .blk []
  | d,.cat x y => .seq (segIR ap d x) (segIR ap d y)
  | _,.wd x => .seq (.blk [.const oX x]) (.out oX)
  | d,.cp o n => cpIR ap (oBd d) o n
  | d,.rep c s x => .seq (.blk [.op .or (oBd (d + 1)) (oBd d) (oBd d),.const (oNd d) (toWord c)])
      (.loopK (oCd d) (oNd d) (toWord c)
        (.seq (segIR ap (d + 1) x) (.blk [.const oK (toWord s),.op .add (oBd (d + 1)) (oBd (d + 1)) oK])))
  | d,.shw o => .seq (.blk [.const oK (toWord o),.op .add oU (oBd d) oK])
      (.seq (ldw ap) (.seq (.blk [.op .or oY oX oX,.op .add oU oU cOne]) (.seq (ldw ap)
        (.seq (.blk [.const oK (toWord 56),.op .shl oX oX oK,.const oK (toWord 8),.op .shr oY oY oK,
          .op .add oX oY oX])
          (.out oX)))))
  | d,.sh8 o => .seq (.blk [.const oK (toWord o),.op .add oU (oBd d) oK])
      (.seq (ldw ap) (.seq (.blk [.const oK (toWord 8),.op .shr oX oX oK]) (.out oX)))
  | d,.kite x y => .ite oKF (segIR ap d x) (segIR ap d y)
  | d,.sibc o => sibcIR ap (oBd d) o
def depthSeg:Seg→ℕ
  | .cat x y | .kite x y => max (depthSeg x) (depthSeg y)
  | .rep _ _ x => depthSeg x + 1
  | _ => 0
def okSeg:Seg→Bool
  | .cat x y | .kite x y => okSeg x && okSeg y
  | .rep c _ x => decide (c < 2 ^ 32) && okSeg x
  | .cp _ n => decide (n < 2 ^ 32)
  | .sibc o => decide (4≤o)
  | _ => true
structure Ctx (M₀:Mem) (R:ℕ) (κ:Bool) (s:St):Prop where
  inv:Inv s.M
  size:s.M.size=M₀.size
  heap : ∀ y,regs≤y→ rd s.M y=rd M₀ y
  r:rd s.M oR=toWord R
  k:rd s.M oKF=0↔κ=false
def Prot (d r:ℕ):Prop:=r=oR∨r=oKF∨(226≤r∧r < 226 + 3 * d)∨r=228 + 3 * d
def segCost:Seg→ℕ
  | .nil => 1
  | .cat x y => segCost x + segCost y + 1
  | .wd _ => 3
  | .cp _ n => 14 + 36 * n
  | .rep c _ x => 12 + c * (segCost x + 7)
  | .shw _ => 79
  | .sh8 _ => 39
  | .kite x y => max (segCost x) (segCost y) + 1
  | .sibc _ => 463
def segSize:Seg→ℕ
  | .nil => 1
  | .cat x y | .kite x y => segSize x + segSize y + 1
  | .wd _ => 3
  | .cp _ _ => 50
  | .rep _ _ x => segSize x + 19
  | .shw _ => 79
  | .sh8 _ => 39
  | .sibc _ => 405
def segOuts:Seg→ℕ
  | .nil => 0
  | .cat x y => segOuts x + segOuts y
  | .kite x y => max (segOuts x) (segOuts y)
  | .wd _ | .shw _ | .sh8 _ => 1
  | .cp _ n => n
  | .rep c _ x => c * segOuts x
  | .sibc _ => 4
theorem shr_toWordSg {a k:ℕ} (ha:a < 2 ^ 64) (hk:k < 64) :
    XOp.shr.eval (toWord a) (toWord k)=toWord (a / 2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_ushiftRight,toNat_toWord ha,toNat_toWord (by (clear * - hk; lia):k < 2 ^ 64),
    Nat.mod_eq_of_lt hk,toNat_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) ha),
    Nat.shiftRight_eq_div_pow]
theorem shl_toWordSg {a k:ℕ} (hk:k < 64) (hb:a * 2 ^ k < 2 ^ 64) :
    XOp.shl.eval (toWord a) (toWord k)=toWord (a * 2 ^ k):=by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  have ha:a < 2 ^ 64:=lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hb
  rw [BitVec.toNat_shiftLeft,toNat_toWord ha,toNat_toWord (by (clear * - hk; lia):k < 2 ^ 64),
    Nat.mod_eq_of_lt hk,toNat_toWord hb,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hb]
theorem and_one_toWordSg {a:ℕ} (ha:a < 2 ^ 64) :
    XOp.and.eval (toWord a) 1=toWord (a % 2):=by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and,toNat_toWord ha,show (1:Word).toNat=2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod,toNat_toWord (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - a; omega)))]
theorem and_mask_toWord {a m k:ℕ} (ha:a < 2 ^ 64) (hm:m + 1=2 ^ k) (hk:k≤64) :
    XOp.and.eval (toWord a) (toWord m)=toWord (a % 2 ^ k):=by
  have hk':2 ^ k≤2 ^ 64:=Nat.pow_le_pow_right (by norm_num) hk
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and,toNat_toWord ha,toNat_toWord (by (clear * - hm hk'; lia)),show m=2 ^ k - 1 by (clear * - hm hk'; lia),
    Nat.and_two_pow_sub_one_eq_mod,toNat_toWord (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hk')]
theorem toNat_toWord_le (n:ℕ):(toWord n).toNat≤n:=by
  simp only [toWord,BitVec.toNat_ofNat]; exact Nat.mod_le _ _
theorem addrW_apC {R n:ℕ} (h:R + n < 2 ^ 40):addrW apC (toWord R) (toWord n)=toWord (R + n):=by
  have hn:n < 2 ^ 64:=by (clear * - n R h; lia)
  have h2:n / 2 ^ 1 < 2 ^ 64:=by (clear * - n R h hn; lia)
  have h3:n / 2 ^ 1 % 2 ^ 40=n / 2 ^ 1:=Nat.mod_eq_of_lt (by (clear * - n R h hn h2; lia))
  have h4:n / 2 ^ 63=0:=Nat.div_eq_of_lt (by (clear * - h hn; lia))
  simp only [addrW,apC]
  rw [shr_toWordSg hn (by norm_num),and_mask_toWord (k:=40) h2 (by norm_num) (by norm_num),h3,
    shl_toWordSg (by norm_num) (by (clear * - h hn h2; lia)),shr_toWordSg hn (by norm_num),h4,
    shl_toWordSg (by norm_num) (by norm_num),and_one_toWordSg hn,add_toWord,add_toWord,add_toWord]
  congr 1
  (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - R n; lia))
theorem src_apC (M:Mem) {R n:ℕ} (h:R + n < 2 ^ 40):src M apC R n=rd M (R + n):=by
  rw [src,addrW_apC h,toNat_toWord (by (clear * - R n h; lia))]
theorem hA_apC {R:ℕ} (h1:regs≤R) (h2:R < 2 ^ 62) : ∀ x,regs≤(addrW apC (toWord R) x).toNat:=by
  intro x
  have hR:(toWord R).toNat=R:=toNat_toWord (by (clear * - h2; lia))
  have e1:(XOp.shl.eval (XOp.and.eval (XOp.shr.eval x (toWord 1)) (toWord apC.m1)) (toWord apC.st)).toNat
      < 2 ^ 41:=by
    simp only [XOp.eval,apC,BitVec.toNat_shiftLeft,BitVec.toNat_and]
    have e:(toWord 1).toNat % 64=1:=rfl
    rw [e,Nat.shiftLeft_eq]
    have:((x >>> 1).toNat &&& (toWord 1099511627775).toNat)≤1099511627775 :=
      le_trans Nat.and_le_right (toNat_toWord_le _)
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by (clear * - this; lia))
  have e2:(XOp.shl.eval (XOp.shr.eval x (toWord apC.s3)) (toWord apC.s4)).toNat≤1:=by
    simp only [XOp.eval,apC,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight]
    have e:(toWord 63).toNat % 64=63:=rfl
    have e':(toWord 0).toNat % 64=0:=rfl
    rw [e,e',Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,pow_zero,Nat.mul_one]
    have:=x.isLt
    exact le_trans (Nat.mod_le _ _) (by (clear * - this; lia))
  have e3:(XOp.and.eval x 1).toNat≤1:=by
    simp only [XOp.eval,BitVec.toNat_and]
    exact Nat.and_le_right
  simp only [addrW]
  generalize XOp.shl.eval (XOp.and.eval (XOp.shr.eval x (toWord 1)) (toWord apC.m1)) (toWord apC.st)=A at e1
  generalize XOp.shl.eval (XOp.shr.eval x (toWord apC.s3)) (toWord apC.s4)=B at e2
  generalize XOp.and.eval x 1=C at e3
  simp only [XOp.eval,BitVec.toNat_add,hR]
  simp only [regs] at h1 ⊢
  rw [Nat.mod_eq_of_lt (by (clear * - R A B C h1 h2 hR e1 e2 e3; lia)),Nat.mod_eq_of_lt (by (clear * - h1 h2 hR e1 e2; lia)),Nat.mod_eq_of_lt (by (clear * - h1 h2 hR e1; lia))]
  (clear * - R A B C h1 h2 hR e1 e2 e3; lia)
def wrL:XIR→List ℕ
  | .blk ps => ps.map Prim.dst
  | .load d _ | .input d _ => [d]
  | .store .. => [cTmp]
  | .out _ => []
  | .seq p q | .ite _ p q => wrL p ++ wrL q
  | .loopK c _ _ b => c :: cTmp :: wrL b
  | .loopT c _ _ b => c :: wrL b
theorem writes_wrL : ∀ (P:XIR) (r:ℕ),Writes P r→ r∈wrL P
  | .blk ps,r,⟨p,hp,he⟩ => List.mem_map.2 ⟨p,hp,he⟩
  | .load _ _,_,h | .input _ _,_,h | .store _ _,_,h => List.mem_singleton.2 h
  | .out _,_,h => h.elim
  | .seq p q,r,h | .ite _ p q,r,h => List.mem_append.2 (h.imp (writes_wrL p r) (writes_wrL q r))
  | .loopK c _ _ b,r,h => by
    rcases h with rfl | rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (writes_wrL b r h))
  | .loopT c _ _ b,r,h => by
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (writes_wrL b r h)
def LW (r:ℕ):Prop:=r=cTmp∨(200≤r∧r≤224∧r≠201∧r≠209)
def OW (d r:ℕ):Prop :=
  LW r ∨ ∃ e,d≤e∧(r=226 + 3 * e∨r=227 + 3 * e∨r=231 + 3 * e)
theorem lw_cpIR (ap:AP) (rb o n r:ℕ) (h:Writes (cpIR ap rb o n) r):LW r:=by
  have:=writes_wrL _ _ h
  simp only [cpIR,ldw,ldPs,wrL,List.map_cons,List.map_nil,Prim.dst,List.cons_append,
    List.nil_append,List.append_nil,List.mem_cons,List.mem_nil_iff,or_false] at this
  simp only [LW,oK,oT1,oT2,oT3,oAd,oX,oU,oNp,oCp,cTmp] at this ⊢; (clear * - this; omega)
theorem lw_cmpW (ap:AP) (rb oa ob r:ℕ) (mode:Bool) (h:Writes (cmpW ap rb oa ob mode) r):LW r:=by
  have:=writes_wrL _ _ h
  cases mode <;>
    simp only [cmpW,cmpMask,Bool.false_eq_true,ite_false,ite_true,ldw,ldPs,wrL,
      List.map_cons,List.map_nil,Prim.dst,List.cons_append,List.nil_append,List.mem_cons,
      List.mem_nil_iff,or_false,List.mem_append] at this <;>
    simp only [LW,oK,oT1,oT2,oT3,oAd,oX,oU,oY,oB2,oFl,cTmp] at this ⊢ <;>
    (clear * - this; omega)
theorem lw_sibcIR (ap:AP) (rb o r:ℕ) (h:Writes (sibcIR ap rb o) r):LW r:=by
  rcases h with ⟨p,hp,rfl⟩ | h | h | h | h | h | h
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
    subst hp; simp [LW,Prim.dst,oFl]
  all_goals first | exact lw_cmpW _ _ _ _ _ _ h | exact lw_cpIR _ _ _ _ _ h
theorem ow_segIR (ap:AP) : ∀ (seg:Seg) (d r:ℕ),Writes (segIR ap d seg) r→OW d r
  | .nil,_,_,h => by simp [segIR,Writes] at h
  | .cat x y,d,r,h => h.elim (ow_segIR ap x d r) (ow_segIR ap y d r)
  | .kite x y,d,r,h => h.elim (ow_segIR ap x d r) (ow_segIR ap y d r)
  | .wd _,_,r,h => by
    simp [segIR,Writes,Prim.dst] at h; exact .inl (.inr (by (clear * - r h; (try simp only [oX] at *); lia)))
  | .cp o n,d,r,h => .inl (lw_cpIR ap _ o n r h)
  | .sibc o,d,r,h => .inl (lw_sibcIR ap _ o r h)
  | .shw o,d,r,h => by
    have:=writes_wrL _ _ h
    simp only [segIR,ldw,ldPs,wrL,List.map_cons,List.map_nil,Prim.dst,List.cons_append,
      List.nil_append,List.append_nil,List.mem_cons,List.mem_nil_iff,or_false,List.mem_append] at this
    left; (clear * - r this; (try simp only [LW,oK,oT1,oT2,oT3,oAd,oX,oU,oY,cTmp] at *); omega)
  | .sh8 o,d,r,h => by
    have:=writes_wrL _ _ h
    simp only [segIR,ldw,ldPs,wrL,List.map_cons,List.map_nil,Prim.dst,List.cons_append,
      List.nil_append,List.append_nil,List.mem_cons,List.mem_nil_iff,or_false,List.mem_append] at this
    left; (clear * - r this; (try simp only [LW,oK,oT1,oT2,oT3,oAd,oX,oU,cTmp] at *); omega)
  | .rep c s x,d,r,h => by
    simp only [segIR,Writes,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with ⟨p,hp,rfl⟩ | rfl | rfl | h | ⟨p,hp,rfl⟩
    · rcases hp with rfl | rfl
      · exact .inr ⟨d,le_rfl,by simp [Prim.dst,oBd]; (clear * - d; lia)⟩
      · exact .inr ⟨d,le_rfl,by simp [Prim.dst,oNd]⟩
    · exact .inr ⟨d,le_rfl,by simp [oCd]⟩
    · exact .inl (.inl rfl)
    · rcases ow_segIR ap x (d + 1) r h with h | ⟨e,he,h⟩
      · exact .inl h
      · exact .inr ⟨e,by (clear * - d e he; lia),h⟩
    · rcases hp with rfl | rfl
      · exact .inl (.inr (by simp [Prim.dst,oK]))
      · exact .inr ⟨d,le_rfl,by simp [Prim.dst,oBd]; (clear * - d; lia)⟩
theorem not_ow_prot {d r:ℕ} (hp:Prot d r) (hw:OW d r):False:=by
  simp only [Prot,OW,LW,oR,oKF,cTmp] at hp hw
  rcases hw with h | ⟨e,he,h⟩ <;> lia
theorem noW_segIR (ap:AP) (seg:Seg) (d r:ℕ) (hp:Prot d r) : ¬ Writes (segIR ap d seg) r :=
  fun h => not_ow_prot hp (ow_segIR ap seg d r h)
def LoKSg:XIR→Prop
  | .blk ps => ∀ p∈ps,p.dst < regs
  | .load d _ => d < regs
  | .input d _ => d < regs
  | .out _ => True
  | .seq p q => LoKSg p∧LoKSg q
  | .ite _ p q => LoKSg p∧LoKSg q
  | .loopK c _ _ b => c < regs∧LoKSg b
  | _ => False
theorem iterL_hframeSg {f:St→St} {c:ℕ} (hc:c < regs)
    (hf : ∀ s,∀ x,regs≤x→ rd (f s).M x=rd s.M x) :
    ∀ k s,∀ x,regs≤x→ rd (iterL f c k s).M x=rd s.M x
  | 0,_,_,_ => rfl
  | k + 1,s,x,hx => (iterL_hframeSg hc hf k _ x hx).trans
      ((rd_decS (by (clear * - c x hc hx; lia)) _).trans (hf s x hx))
theorem hframeKSg (I:Array Word) : ∀ (P:XIR) (s:St),LoKSg P → ∀ x,regs≤x →
    rd (semXIR I P s).M x=rd s.M x
  | .blk _,_,h,_,hx => rd_runPrims_of_not_writes (fun p hp he => by have:=h p hp; lia) _
  | .load _ _,_,h,_,hx => rd_set_ne (by simp only [LoKSg] at h; lia)
  | .input _ _,_,h,_,hx => rd_set_ne (by simp only [LoKSg] at h; lia)
  | .out _,_,_,_,_ => rfl
  | .seq p q,s,h,x,hx => (hframeKSg I q _ h.2 x hx).trans (hframeKSg I p s h.1 x hx)
  | .ite _ p q,s,h,x,hx => by
    simp only [semXIR]; split
    · exact hframeKSg I q s h.2 x hx
    · exact hframeKSg I p s h.1 x hx
  | .loopK c n K b,s,h,x,hx => by
    simp only [semXIR]
    rw [iterL_hframeSg h.1 (fun s' x' hx' => hframeKSg I b s' h.2 x' hx') _ _ x hx]
    exact entryK_frame _ (by have:=h.1; (clear * - c x hx this; lia)) (by (clear * - x hx; (try simp only [cTmp,regs] at *); lia))
  | .store ..,_,h,_,_ => h.elim
  | .loopT ..,_,h,_,_ => h.elim
theorem entryK_countSg {c n:ℕ} {K:Word} {M:Mem} (hM:Inv M) (hc:4 < c) (hcr:c < regs)
    (hn:n≠c) (hN:rd M n=K):rd (entryK c n K M) c=K:=by
  have hs:=hM.1
  unfold entryK
  dsimp only
  have h1:rd (M.setIfInBounds c K) n=K:=by rw [rd_set_ne (Ne.symm hn),hN]
  have h2:rd (M.setIfInBounds c K) c=K:=rd_set_self (by (clear * - hc hcr hs; (try simp only [regs] at *); lia))
  rw [h1,h2,rd_set_self (by (clear * - hs; (try simp only [size_set,cTmp,regs] at *); lia))]
  have:XOp.ltu.eval K K=0:=by simp [XOp.eval]
  rw [this,if_pos rfl,rd_set_ne (by simp only [cTmp]; (clear * - hc; lia)),h2]
theorem inv_entryKSg {c n:ℕ} {K:Word} {M:Mem} (hM:Inv M) (hc:4 < c) :
    Inv (entryK c n K M) :=
  inv_of_frame hM (size_entryK ..) fun i hi =>
    entryK_frame _ (by (clear * - hc hi; lia)) (by simp only [cTmp]; (clear * - hi; lia))
theorem inv_decSSg {c:ℕ} {s:St} (hM:Inv s.M) (hc:4≤c):Inv (decS c s).M :=
  inv_of_frame hM (size_decS ..) fun i hi => rd_decS (by (clear * - hc hi; lia)) _
theorem wf_ldw (ap:AP):WF (ldw ap):=by
  simp +decide only [ldw,ldPs,WF,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,List.mem_cons,
    List.mem_nil_iff,forall_eq_or_imp,forall_eq,or_false,and_true]
theorem wf_cpIR (ap:AP) (rb o n:ℕ):WF (cpIR ap rb o n):=by
  refine ⟨by simp +decide only [WF,Prim.dst,oK,oU,oNp,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true],⟨by simp [oCp,oNp,cTmp],by simp [oCp,regs],fun h => ?_,
    wf_ldw ap,trivial,by simp +decide only [WF,Prim.dst,oU]⟩⟩
  have:=writes_wrL _ _ h
  simp [wrL,ldw,ldPs,Prim.dst,oCp,oK,oT1,oT2,oT3,oAd,oX,oU] at this
theorem wf_cmpW (ap:AP) (rb oa ob:ℕ) (mode:Bool):WF (cmpW ap rb oa ob mode):=by
  cases mode <;> exact
    ⟨by simp +decide only [WF,Prim.dst,oK,oU,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,
    forall_eq,or_false,and_true],wf_ldw ap,
   by simp +decide only [WF,Prim.dst,oY,oK,oU,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,
    forall_eq,or_false,and_true],wf_ldw ap,
   by simp +decide only [cmpMask,Bool.false_eq_true,ite_false,ite_true,List.cons_append,List.nil_append,WF,Prim.dst,oK,oY,oB2,oFl,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,
    forall_eq,or_false,and_true]⟩
theorem wf_sibcIR (ap:AP) (rb o:ℕ):WF (sibcIR ap rb o) :=
  ⟨by simp +decide only [WF,Prim.dst,oFl,List.mem_cons,List.mem_nil_iff,forall_eq_or_imp,
    forall_eq,or_false],wf_cmpW ..,wf_cmpW ..,wf_cmpW ..,wf_cmpW ..,wf_cpIR ..,wf_cpIR ..⟩
theorem wf_segIR (ap:AP) : ∀ (seg:Seg) (d:ℕ),depthSeg seg + d≤9→WF (segIR ap d seg)
  | .nil,_,_ => by simp +decide only [segIR,WF]
  | .cat x y,d,h => ⟨wf_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; lia)),
      wf_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; lia))⟩
  | .kite x y,d,h => ⟨wf_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; lia)),
      wf_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; lia))⟩
  | .wd _,_,_ => by simp +decide only [segIR,WF,Prim.dst,oX,List.mem_cons,List.mem_nil_iff,
    forall_eq,or_false,and_true]
  | .cp ..,_,_ => wf_cpIR ..
  | .sibc ..,_,_ => wf_sibcIR ..
  | .shw _,_,_ => ⟨by simp +decide only [WF,Prim.dst,oK,oU,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true],wf_ldw ap,by simp +decide only [
    WF,Prim.dst,oY,oU],wf_ldw ap,
      by simp +decide only [WF,Prim.dst,oK,oX,oY],trivial⟩
  | .sh8 _,_,_ => ⟨by simp +decide only [WF,Prim.dst,oK,oU,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true],wf_ldw ap,by simp +decide only [
    WF,Prim.dst,oK,oX],trivial⟩
  | .rep c s x,d,h => by
    simp only [depthSeg] at h
    refine ⟨by simp +decide only [WF,Prim.dst,oBd,oNd,List.mem_cons,List.mem_nil_iff,
      forall_eq_or_imp,forall_eq,or_false]; (clear * - d x; lia),⟨by simp [oCd,oNd,cTmp]; (clear * - d x; lia),
      by simp [oCd,regs]; (clear * - d x h; lia),fun hw => ?_,wf_segIR ap x (d + 1) (by (clear * - x d h; lia)),
      by simp [WF,Prim.dst,oK,oBd]; (clear * - d x; lia)⟩⟩
    rcases hw with hw | ⟨p,hp,he⟩
    · exact noW_segIR ap x (d + 1) _ (.inr (.inr (.inl ⟨by simp only [oCd]; (clear * - d x; lia),by simp only [oCd]; (clear * - d x; lia)⟩))) hw
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
      rcases hp with rfl | rfl <;> simp [Prim.dst,oK,oCd,oBd] at he
      all_goals (clear * - x d he; lia)
theorem loK_ldw (ap:AP):LoKSg (ldw ap):=by
  simp +decide only [ldw,ldPs,LoKSg,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,regs,List.mem_cons,
    List.mem_nil_iff,forall_eq_or_imp,forall_eq,or_false,and_true]
theorem loK_cpIR (ap:AP) (rb o n:ℕ):LoKSg (cpIR ap rb o n) :=
  ⟨by simp +decide only [LoKSg,Prim.dst,oK,oU,oNp,regs,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true],by simp [oCp,regs],loK_ldw ap,trivial,
    by simp +decide only [LoKSg,Prim.dst,oU,regs]⟩
theorem loK_cmpW (ap:AP) (rb oa ob:ℕ) (mode:Bool):LoKSg (cmpW ap rb oa ob mode):=by
  cases mode <;> exact
    ⟨by simp +decide only [LoKSg,Prim.dst,oK,oU,regs,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true],loK_ldw ap,
   by simp +decide only [LoKSg,Prim.dst,oY,oK,oU,regs,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true],loK_ldw ap,
   by simp +decide only [cmpMask,Bool.false_eq_true,ite_false,ite_true,List.cons_append,List.nil_append,LoKSg,Prim.dst,oK,oY,oB2,oFl,regs,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false,and_true]⟩
theorem loK_sibcIR (ap:AP) (rb o:ℕ):LoKSg (sibcIR ap rb o) :=
  ⟨by simp +decide only [LoKSg,Prim.dst,oFl,regs,List.mem_cons,List.mem_nil_iff,
    forall_eq_or_imp,forall_eq,or_false],loK_cmpW ..,loK_cmpW ..,loK_cmpW ..,loK_cmpW ..,
    loK_cpIR ..,loK_cpIR ..⟩
theorem loK_segIR (ap:AP) : ∀ (seg:Seg) (d:ℕ),depthSeg seg + d≤9→LoKSg (segIR ap d seg)
  | .nil,_,_ => by simp +decide only [segIR,LoKSg]
  | .cat x y,d,h => ⟨loK_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; omega)),
      loK_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; omega))⟩
  | .kite x y,d,h => ⟨loK_segIR ap x d (by simp [depthSeg] at h; (clear * - x d y h; omega)),
      loK_segIR ap y d (by simp [depthSeg] at h; (clear * - y d x h; omega))⟩
  | .wd _,_,_ => by simp +decide only [segIR,LoKSg,Prim.dst,oX,regs,List.mem_cons,
    List.mem_nil_iff,forall_eq,or_false,and_true]
  | .cp ..,_,_ => loK_cpIR ..
  | .sibc ..,_,_ => loK_sibcIR ..
  | .shw _,_,_ => ⟨by simp +decide only [LoKSg,Prim.dst,oK,oU,regs,List.mem_cons,
    List.mem_nil_iff,forall_eq_or_imp,forall_eq,or_false,and_true],loK_ldw ap,by simp +decide only [LoKSg,Prim.dst,oY,oU,regs],
      loK_ldw ap,by simp +decide only [LoKSg,Prim.dst,oK,oX,oY,regs],trivial⟩
  | .sh8 _,_,_ => ⟨by simp +decide only [LoKSg,Prim.dst,oK,oU,regs,List.mem_cons,
    List.mem_nil_iff,forall_eq_or_imp,forall_eq,or_false,and_true],loK_ldw ap,by simp +decide only [LoKSg,Prim.dst,oK,oX,regs],
      trivial⟩
  | .rep c s x,d,h => by
    simp only [depthSeg] at h
    exact ⟨by simp +decide only [LoKSg,Prim.dst,oBd,oNd,regs,List.mem_cons,List.mem_nil_iff,
      forall_eq_or_imp,forall_eq,or_false]; (clear * - d x h; omega),by simp [oCd,regs]; (clear * - d x h; omega),
      loK_segIR ap x (d + 1) (by (clear * - x d h; omega)),by simp [LoKSg,Prim.dst,oK,oBd,regs]; (clear * - d x h; omega)⟩
theorem noLoopT_cpIR (ap:AP) (rb o n:ℕ):NoLoopT (cpIR ap rb o n):=by
  simp [cpIR,ldw,NoLoopT]
theorem noLoopT_sibcIR (ap:AP) (rb o:ℕ):NoLoopT (sibcIR ap rb o):=by
  simp [sibcIR,cmpW,cmpMask,cpIR,ldw,NoLoopT]
theorem noLoopT_segIR (ap:AP) : ∀ (seg:Seg) (d:ℕ),NoLoopT (segIR ap d seg)
  | .nil,_ | .wd _,_ | .shw _,_ | .sh8 _,_ => by simp [segIR,ldw,NoLoopT]
  | .cat x y,d | .kite x y,d => ⟨noLoopT_segIR ap x d,noLoopT_segIR ap y d⟩
  | .cp ..,_ => noLoopT_cpIR ..
  | .sibc ..,_ => noLoopT_sibcIR ..
  | .rep c s x,d => ⟨trivial,noLoopT_segIR ap x (d + 1),trivial⟩
theorem ctx_sem {M₀:Mem} {R:ℕ} {κ:Bool} (I:Array Word) {P:XIR} (hL:LoKSg P) (hw:WF P)
    (h1 : ¬ Writes P oR) (h2 : ¬ Writes P oKF) {s:St} (hc:Ctx M₀ R κ s):Ctx M₀ R κ (semXIR I P s) where
  inv:=inv_sem I hw hc.inv
  size:=(size_sem I P s).trans hc.size
  heap y hy:=(hframeKSg I P s hL y hy).trans (hc.heap y hy)
  r:=(frame I P s hw hc.inv oR (by simp [oR,regs]) h1).trans hc.r
  k:=by rw [frame I P s hw hc.inv oKF (by simp [oKF,regs]) h2]; exact hc.k
theorem ctx_segIR {M₀:Mem} {R:ℕ} {κ:Bool} (I:Array Word) (ap:AP) (seg:Seg) (d:ℕ)
    (hd:depthSeg seg + d≤9) {s:St} (hc:Ctx M₀ R κ s):Ctx M₀ R κ (semXIR I (segIR ap d seg) s) :=
  ctx_sem I (loK_segIR ap seg d hd) (wf_segIR ap seg d hd) (noW_segIR ap seg d _ (.inl rfl))
    (noW_segIR ap seg d _ (.inr (.inl rfl))) hc
theorem iterL_emit (I:Array Word) {b:XIR} {c K:ℕ} (Q:ℕ→St→Prop) (out:ℕ→List Word)
    (hf : ∀ j s,j < K→Q j s→(semXIR I b s).o.toList=s.o.toList ++ out j ∧
      Q (j + 1) (decS c (semXIR I b s))) :
    ∀ m j s,j + m≤K→Q j s→(iterL (semXIR I b) c m s).o.toList =
      s.o.toList ++ (List.range m).flatMap (fun i => out (j + i))∧Q (j + m) (iterL (semXIR I b) c m s)
  | 0,j,s,_,h => ⟨by simp only [iterL,List.range_zero,List.flatMap_nil,List.append_nil],h⟩
  | m + 1,j,s,hm,h => by
    obtain ⟨h1,h2⟩:=hf j s (by (clear * - j K m hm; omega)) h
    obtain ⟨g1,g2⟩:=iterL_emit I Q out hf m (j + 1) _ (by (clear * - j m K hm; omega)) h2
    refine ⟨?_,by rw [show j + (m + 1)=j + 1 + m by (clear * - j m K; omega)]; exact g2⟩
    rw [iterL,g1,show (decS c (semXIR I b s)).o=(semXIR I b s).o from rfl,h1,List.range_succ_eq_map,
      List.flatMap_cons,List.flatMap_map,List.append_assoc,Nat.add_zero]
    simp only [Nat.add_assoc,Nat.add_comm 1,Nat.succ_eq_add_one,Nat.add_zero]
theorem loopK_emit (I:Array Word) {c n K:ℕ} {b:XIR} (Q:ℕ→St→Prop) (out:ℕ→List Word)
    (s:St) (hM:Inv s.M) (hc:4 < c) (hcr:c < regs) (hn:n≠c) (hK:K < 2 ^ 64)
    (hN:rd s.M n=toWord K) (h0:Q 0 ⟨entryK c n (toWord K) s.M,s.o⟩)
    (hf : ∀ j s,j < K→Q j s→(semXIR I b s).o.toList=s.o.toList ++ out j ∧
      Q (j + 1) (decS c (semXIR I b s))) :
    (semXIR I (.loopK c n (toWord K) b) s).o.toList=s.o.toList ++ (List.range K).flatMap out ∧
      Q K (semXIR I (.loopK c n (toWord K) b) s):=by
  have e:(rd (entryK c n (toWord K) s.M) c).toNat=K:=by
    rw [entryK_countSg hM hc hcr hn hN,toNat_toWord hK]
  have:=iterL_emit I Q out hf K 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - K; lia))) h0
  simp only [Nat.zero_add] at this
  have e2:semXIR I (.loopK c n (toWord K) b) s =
      iterL (semXIR I b) c K ⟨entryK c n (toWord K) s.M,s.o⟩:=by
    simp only [semXIR]; rw [e]
  rw [e2]; exact this
theorem ctx_decS {M₀:Mem} {R:ℕ} {κ:Bool} {c:ℕ} (hc4:4≤c) (hc:c < regs) (h1:c≠oR)
    (h2:c≠oKF) {s:St} (h:Ctx M₀ R κ s):Ctx M₀ R κ (decS c s) where
  inv:=inv_decSSg h.inv hc4
  size:=(size_decS c s).trans h.size
  heap y hy:=(rd_decS (by lia) s).trans (h.heap y hy)
  r:=(rd_decS h1 s).trans h.r
  k:=by rw [rd_decS h2]; exact h.k
theorem ctx_entryK {M₀:Mem} {R:ℕ} {κ:Bool} {c n:ℕ} {K:Word} (hc4:4 < c) (hc:c < regs)
    (h1:c≠oR) (h2:c≠oKF) {s:St} (h:Ctx M₀ R κ s):Ctx M₀ R κ ⟨entryK c n K s.M,s.o⟩ where
  inv:=inv_entryKSg h.inv hc4
  size:=(size_entryK ..).trans h.size
  heap y hy:=(entryK_frame _ (by lia) (by (clear * - hy; (try simp only [cTmp,regs] at *); lia))).trans (h.heap y hy)
  r:=(entryK_frame _ h1 (by simp [cTmp,oR])).trans h.r
  k:=by rw [show rd (entryK c n K s.M) oKF=rd s.M oKF from entryK_frame _ h2 (by simp [cTmp,oKF])]; exact h.k
theorem one_cOne {M:Mem} (h:Inv M):rd M cOne=1:=h.2 0 (by decide)
theorem ldw_sem (I:Array Word) (ap:AP) (s:St) (hM:Inv s.M)
    (hA:regs≤(addrW ap (rd s.M oR) (rd s.M oU)).toNat) :
    rd (semXIR I (ldw ap) s).M oX=rd s.M (addrW ap (rd s.M oR) (rd s.M oU)).toNat ∧
      (semXIR I (ldw ap) s).o=s.o:=by
  have hs:=hM.1
  have h1:=one_cOne hM
  simp only [regs] at hs hA
  have hv:rd (runPrims (ldPs ap) s.M) oAd=addrW ap (rd s.M oR) (rd s.M oU):=by
    simp only [ldPs,runPrims,List.foldl,Prim.run]
    simp (disch:=(simp only [size_set,oK,oT1,oT2,oT3,oAd,oX,oU,oR,cOne]; omega))
      only [rd_set_self,rd_set_ne,h1]
    simp only [addrW]
  have hh : ∀ a,regs≤a→ rd (runPrims (ldPs ap) s.M) a=rd s.M a:=fun a ha =>
    rd_runPrims_of_not_writes (fun p hp he => by
      simp only [ldPs,List.mem_cons,List.mem_nil_iff,or_false] at hp
      simp only [regs] at ha
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Prim.dst,oK,oT1,oT2,oT3,oAd] at he <;> (clear * - ha he; lia)) _
  constructor
  · simp only [ldw,semXIR]
    rw [rd_set_self (by rw [size_runPrims]; simp only [oX]; (clear * - hs; lia)),hv,hh _ (by simp only [regs]; lia)]
  · simp only [ldw,semXIR]
theorem nw_of {P:XIR} {i:ℕ} (h:i∉wrL P) : ¬ Writes P i:=fun hw => h (writes_wrL P i hw)
theorem loK_blk {ps:List Prim} (h : ∀ p∈ps,p.dst < regs):LoKSg (.blk ps):=h
theorem wf_blk' {ps:List Prim} (h : ∀ p∈ps,4≤p.dst):WF (.blk ps):=h
theorem ldw_src (I:Array Word) (ap:AP) {M₀:Mem} {R:ℕ} {κ:Bool}
    (hA : ∀ x,regs≤(addrW ap (toWord R) x).toNat) (s:St) (hc:Ctx M₀ R κ s) {u:ℕ}
    (hu:rd s.M oU=toWord u) :
    rd (semXIR I (ldw ap) s).M oX=src M₀ ap R u∧(semXIR I (ldw ap) s).o=s.o:=by
  have hA':regs≤(addrW ap (rd s.M oR) (rd s.M oU)).toNat:=by rw [hc.r,hu]; exact hA _
  obtain ⟨h1,h2⟩:=ldw_sem I ap s hc.inv hA'
  refine ⟨?_,h2⟩
  rw [h1,hc.heap _ hA',hc.r,hu]; rfl
theorem ctx_ldw (I:Array Word) (ap:AP) {M₀:Mem} {R:ℕ} {κ:Bool} {s:St} (hc:Ctx M₀ R κ s) :
    Ctx M₀ R κ (semXIR I (ldw ap) s) :=
  ctx_sem I (loK_ldw ap) (wf_ldw ap) (nw_of (by simp [wrL,ldw,ldPs,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,oR]))
    (nw_of (by simp [wrL,ldw,ldPs,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,oKF])) hc
theorem ldw_keep (I:Array Word) (ap:AP) (s:St) (hM:Inv s.M) {r:ℕ} (hr:r < regs)
    (h:r∉[oK,oT1,oT2,oT3,oAd,oX]):rd (semXIR I (ldw ap) s).M r=rd s.M r :=
  frame I _ s (wf_ldw ap) hM r hr (nw_of (by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at h
    simp [wrL,ldw,ldPs,Prim.dst,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,eq_comm]))
theorem cpIR_sem (I:Array Word) (ap:AP) {M₀:Mem} {R:ℕ} {κ:Bool}
    (hA : ∀ x,regs≤(addrW ap (toWord R) x).toNat) {rb o n b:ℕ} (hrb:rb≠oK) (hn:n < 2 ^ 64)
    (s:St) (hc:Ctx M₀ R κ s) (hb:rd s.M rb=toWord b) :
    (semXIR I (cpIR ap rb o n) s).o.toList =
      s.o.toList ++ (List.range n).map (fun j => src M₀ ap R (b + o + j)):=by
  have hs:=hc.inv.1
  simp only [regs] at hs
  have hb1:semXIR I (.blk [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)]) s =
      ⟨runPrims [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)] s.M,s.o⟩:=rfl
  have r1:rd (runPrims [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)] s.M) oU =
      toWord (b + o):=by
    simp only [runPrims,List.foldl,Prim.run]
    simp (disch:=first | decide | (simp only [size_set,oK,oU,oNp] at *; omega)) only [rd_set_self,rd_set_ne]
    rw [hb,add_toWord]
  have r2:rd (runPrims [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)] s.M) oNp =
      toWord n:=by
    simp only [runPrims,List.foldl,Prim.run]
    simp (disch:=((clear * - s n hs; (try simp only [size_set,oK,oU,oNp] at *); omega))) only [rd_set_self]
  have c1:=ctx_sem (M₀:=M₀) I (P := .blk [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)])
    (loK_blk (by simp [Prim.dst,oK,oU,oNp,regs])) (wf_blk' (by simp [Prim.dst,oK,oU,oNp]))
    (nw_of (by simp [wrL,Prim.dst,oK,oU,oNp,oR])) (nw_of (by simp [wrL,Prim.dst,oK,oU,oNp,oKF])) hc
  rw [hb1] at c1
  rw [show semXIR I (cpIR ap rb o n) s=semXIR I (.loopK oCp oNp (toWord n)
      (.seq (ldw ap) (.seq (.out oX) (.blk [.op .add oU oU cOne]))))
      ⟨runPrims [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)] s.M,s.o⟩ from rfl]
  generalize runPrims [.const oK (toWord o),.op .add oU rb oK,.const oNp (toWord n)] s.M=M1 at r1 r2 c1 ⊢
  have:=loopK_emit I (c:=oCp) (n:=oNp) (K:=n)
    (b := .seq (ldw ap) (.seq (.out oX) (.blk [.op .add oU oU cOne])))
    (fun j s' => Ctx M₀ R κ s'∧rd s'.M oU=toWord (b + o + j)) (fun j => [src M₀ ap R (b + o + j)])
    ⟨M1,s.o⟩ c1.inv (by simp [oCp]) (by simp [oCp,regs]) (by simp [oCp,oNp]) hn r2
    ⟨ctx_entryK (by simp [oCp]) (by simp [oCp,regs]) (by simp [oCp,oR]) (by simp [oCp,oKF]) c1,
      by rw [entryK_frame _ (by simp [oCp,oU]) (by simp [oU,cTmp])]; exact r1⟩
    (fun j s' _ ⟨q1,q2⟩ => by
      obtain ⟨l1,l2⟩:=ldw_src I ap hA s' q1 q2
      have k2:=ctx_ldw I ap (s:=s') q1
      have u2:=ldw_keep I ap s' q1.inv (r:=oU) (by simp [oU,regs]) (by simp [oU,oK,oT1,oT2,oT3,oAd,oX])
      simp only [semXIR_seq]
      generalize semXIR I (ldw ap) s'=s2 at l1 l2 k2 u2 ⊢
      have hs2:=k2.inv.1
      simp only [regs] at hs2
      refine ⟨by simp [semXIR,l2,l1],⟨ctx_decS (by simp [oCp]) (by simp [oCp,regs]) (by simp [oCp,oR])
        (by simp [oCp,oKF]) ⟨?_,?_,?_,?_,?_⟩,?_⟩⟩
      · exact inv_runPrims (by simp [Prim.dst,oU]) k2.inv
      · simp [semXIR,k2.size]
      · intro y hy
        simp only [semXIR,runPrims,List.foldl,Prim.run]
        rw [rd_set_ne (by (clear * - hy; (try simp only [regs,oU] at *); lia))]; exact k2.heap y hy
      · simp only [semXIR,runPrims,List.foldl,Prim.run]
        rw [rd_set_ne (by simp [oU,oR])]; exact k2.r
      · simp only [semXIR,runPrims,List.foldl,Prim.run]
        rw [rd_set_ne (by simp [oU,oKF])]; exact k2.k
      · rw [rd_decS (by simp [oCp,oU])]
        simp only [semXIR,runPrims,List.foldl,Prim.run]
        rw [rd_set_self (by simp only [oU]; (clear * - hs2; lia)),u2,q2,one_cOne k2.inv,add_one_toWord,Nat.add_assoc])
  rw [this.1,flatMap_single]
theorem ctx_blk {M₀:Mem} {R:ℕ} {κ:Bool} {ps:List Prim}
    (h : ∀ p∈ps,4≤p.dst∧p.dst < regs∧p.dst≠oR∧p.dst≠oKF) {s:St} (hc:Ctx M₀ R κ s) :
    Ctx M₀ R κ ⟨runPrims ps s.M,s.o⟩ :=
  ctx_sem (P := .blk ps) #[] (fun p hp => (h p hp).2.1) (fun p hp => (h p hp).1)
    (fun ⟨p,hp,he⟩ => (h p hp).2.2.1 he) (fun ⟨p,hp,he⟩ => (h p hp).2.2.2 he) hc
theorem semXIR_blk (I:Array Word) (ps:List Prim) (s:St):semXIR I (.blk ps) s=⟨runPrims ps s.M,s.o⟩ :=
  rfl
theorem shr_c (x:Word) (k:ℕ) (hk:k < 64):XOp.shr.eval x (toWord k)=x >>> k:=by
  simp only [XOp.eval]; congr 1; rw [toNat_toWord (by (clear * - k hk; lia)),Nat.mod_eq_of_lt hk]
theorem shl_c (x:Word) (k:ℕ) (hk:k < 64):XOp.shl.eval x (toWord k)=x <<< k:=by
  simp only [XOp.eval]; congr 1; rw [toNat_toWord (by (clear * - k hk; lia)),Nat.mod_eq_of_lt hk]
theorem keep_of (I:Array Word) {P:XIR} {s:St} (hw:WF P) (hM:Inv s.M) {r:ℕ} (hr:r < regs)
    (h:r∉wrL P):rd (semXIR I P s).M r=rd s.M r :=
  frame I P s hw hM r hr (nw_of h)
set_option maxHeartbeats 600000 in
theorem cmpW_sem (I:Array Word) (ap:AP) {M₀:Mem} {R:ℕ} {κ:Bool}
    (mode:Bool) (hA : ∀ x,regs≤(addrW ap (toWord R) x).toNat) (s:St) (hc:Ctx M₀ R κ s) {rb b oa ob:ℕ}
    (hrb:224 < rb) (hrr:rb < regs) (hb:rd s.M rb=toWord b) :
    Ctx M₀ R κ (semXIR I (cmpW ap rb oa ob mode) s)∧(semXIR I (cmpW ap rb oa ob mode) s).o=s.o ∧
      rd (semXIR I (cmpW ap rb oa ob mode) s).M rb=toWord b ∧
      rd (semXIR I (cmpW ap rb oa ob mode) s).M oFl =
        XOp.and.eval (rd s.M oFl) (XOp.eq.eval (src M₀ ap R (b + ob)) (if mode then Multiproof.TruncatedMerkle.wordLabel (src M₀ ap R (b + oa))
          else src M₀ ap R (b + oa))):=by
  have hs:=hc.inv.1
  simp only [regs] at hs hrr
  have cW:=ctx_sem I (loK_cmpW ap rb oa ob mode) (wf_cmpW ap rb oa ob mode)
    (nw_of (by cases mode <;> simp [wrL,cmpW,cmpMask,ldw,ldPs,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,oU,oY,oB2,oFl,oR]))
    (nw_of (by cases mode <;> simp [wrL,cmpW,cmpMask,ldw,ldPs,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,oU,oY,oB2,oFl,oKF])) hc
  have bW:rd (semXIR I (cmpW ap rb oa ob mode) s).M rb=toWord b:=by
    rw [keep_of I (wf_cmpW ap rb oa ob mode) hc.inv (by simp only [regs]; (clear * - hrr; lia)) (by
      cases mode <;> simp only [wrL,cmpW,cmpMask,Bool.false_eq_true,ite_false,ite_true,ldw,ldPs,Prim.dst,oK,oT1,oT2,oT3,oAd,oX,oU,oY,oB2,oFl,List.map_cons,
        List.map_nil,List.cons_append,List.nil_append,List.append_nil,List.mem_cons,List.mem_nil_iff,
        or_false] <;> (clear * - hrb hrr; omega))]
    exact hb
  refine ⟨cW,?_,bW,?_⟩ <;> clear cW bW <;> simp only [cmpW,semXIR_seq,semXIR_blk]
  all_goals
    have c1:=ctx_blk (ps:=[.const oK (toWord oa),.op .add oU rb oK]) (by simp [Prim.dst,oK,oU,oR,oKF,regs]) hc
    have u1:rd (runPrims [.const oK (toWord oa),.op .add oU rb oK] s.M) oU=toWord (b + oa):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oK,oU] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [hb,add_toWord]
    have w1 : ∀ p∈[Prim.const oK (toWord oa),.op .add oU rb oK],p.dst≠rb:=by
      simp [Prim.dst,oK,oU]; (clear * - hrb hrr; lia)
    have b1:rd (runPrims [.const oK (toWord oa),.op .add oU rb oK] s.M) rb=toWord b:=by
      rw [rd_runPrims_of_not_writes w1]; exact hb
    have f1:rd (runPrims [.const oK (toWord oa),.op .add oU rb oK] s.M) oFl=rd s.M oFl :=
      rd_runPrims_of_not_writes (by simp [Prim.dst,oK,oU,oFl]) _
    obtain ⟨l1,l2⟩:=ldw_src I ap hA _ c1 (by (try dsimp only); exact u1)
    have c2:=ctx_ldw I ap c1
    have w2:rb∉[oK,oT1,oT2,oT3,oAd,oX]:=by
      simp only [List.mem_cons,List.mem_nil_iff,or_false,oK,oT1,oT2,oT3,oAd,oX]; (clear * - hrb hrr; lia)
    have b2:=ldw_keep I ap _ c1.inv (r:=rb) (by simp only [regs]; (clear * - hrr; lia)) w2
    have f2:=ldw_keep I ap _ c1.inv (r:=oFl) (by simp [oFl,regs]) (by simp [oFl,oK,oT1,oT2,oT3,oAd,oX])
    generalize semXIR I (ldw ap) ⟨runPrims [.const oK (toWord oa),.op .add oU rb oK] s.M,s.o⟩=s2 at l1 l2 c2 b2 f2
    rw [b1] at b2; rw [f1] at f2
    have hs2:=c2.inv.1
    simp only [regs] at hs2
    have c3:=ctx_blk (ps:=[.op .or oY oX oX,.const oK (toWord ob),.op .add oU rb oK])
      (by simp [Prim.dst,oY,oK,oU,oR,oKF,regs]) c2
    have u3:rd (runPrims [.op .or oY oX oX,.const oK (toWord ob),.op .add oU rb oK] s2.M) oU =
        toWord (b + ob):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oY,oU,oX,oK] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [b2,add_toWord]
    have y3:rd (runPrims [.op .or oY oX oX,.const oK (toWord ob),.op .add oU rb oK] s2.M) oY =
        src M₀ ap R (b + oa):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oY,oU,oX,oK] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [l1,or_self_eval]
    have f3:rd (runPrims [.op .or oY oX oX,.const oK (toWord ob),.op .add oU rb oK] s2.M) oFl =
        rd s.M oFl:=by
      rw [rd_runPrims_of_not_writes (by simp [Prim.dst,oY,oK,oU,oFl])]; exact f2
    obtain ⟨l4,l5⟩:=ldw_src I ap hA _ c3 (by (try dsimp only); exact u3)
    have y4:=ldw_keep I ap _ c3.inv (r:=oY) (by simp [oY,regs]) (by simp [oY,oK,oT1,oT2,oT3,oAd,oX])
    have f4:=ldw_keep I ap _ c3.inv (r:=oFl) (by simp [oFl,regs]) (by simp [oFl,oK,oT1,oT2,oT3,oAd,oX])
    generalize h4:semXIR I (ldw ap) ⟨runPrims [.op .or oY oX oX,.const oK (toWord ob),.op .add oU rb oK] s2.M,s2.o⟩=s4 at l4 l5 y4 f4
    have c4:Ctx M₀ R κ s4:=by rw [← h4]; exact ctx_ldw I ap c3
    have hs4:=c4.inv.1
    simp only [regs] at hs4
  · rw [l5]; exact l2
  · cases mode <;>
      simp only [cmpMask,Bool.false_eq_true,ite_false,ite_true,List.cons_append,List.nil_append,
        runPrims,List.foldl,Prim.run] <;>
      simp (disch:=first | decide | (simp only [size_set,oK,oB2,oX,oY,oFl] at *; omega)) only
        [rd_set_self,rd_set_ne] <;>
      rw [l4,y4,y3,f4,f3]
    rfl
theorem flag4 (W:ℕ→Word) (b o:ℕ) :
    XOp.and.eval (XOp.and.eval (XOp.and.eval (XOp.and.eval 1
      (XOp.eq.eval (W (b + o + 1 + 0)) (W (b + o - 4 + 0))))
      (XOp.eq.eval (W (b + o + 1 + 1)) (W (b + o - 4 + 1))))
      (XOp.eq.eval (W (b + o + 1 + 2)) (W (b + o - 4 + 2))))
      (XOp.eq.eval (W (b + o + 1 + 3)) (Multiproof.TruncatedMerkle.wordLabel (W (b + o - 4 + 3))))=0 ↔
    ¬ ((List.range 4).map (fun j => W (b + o + 1 + j))=(List.range 4).map (fun j => projectSiblingWord j (W (b + o - 4 + j)))):=by
  have e : ∀ f:ℕ→Word,(List.range 4).map f=[f 0,f 1,f 2,f 3]:=fun f => rfl
  rw [e,e]
  simp only [List.cons.injEq,and_true,projectSiblingWord]
  simp only [ite_eq_right (by decide : ¬ (0:Nat)=3),ite_eq_right (by decide : ¬ (1:Nat)=3),
    ite_eq_right (by decide : ¬ (2:Nat)=3),ite_eq_left (rfl:(3:Nat)=3)]
  generalize W (b + o + 1 + 0)=x0
  generalize W (b + o + 1 + 1)=x1
  generalize W (b + o + 1 + 2)=x2
  generalize W (b + o + 1 + 3)=x3
  generalize W (b + o - 4 + 0)=y0
  generalize W (b + o - 4 + 1)=y1
  generalize W (b + o - 4 + 2)=y2
  generalize Multiproof.TruncatedMerkle.wordLabel (W (b + o - 4 + 3))=y3
  simp only [XOp.eval]
  by_cases h0:x0=y0 <;> by_cases h1:x1=y1 <;> by_cases h2:x2=y2 <;> by_cases h3:x3=y3 <;>
    simp +decide [h0,h1,h2,h3]
theorem sibcIR_sem (I:Array Word) (ap:AP) {M₀:Mem} {R:ℕ} {κ:Bool}
    (hA : ∀ x,regs≤(addrW ap (toWord R) x).toNat) (s:St) (hc:Ctx M₀ R κ s) {rb b o:ℕ}
    (hrb:224 < rb) (hrr:rb < regs) (ho:4≤o) (hb:rd s.M rb=toWord b) :
    (semXIR I (sibcIR ap rb o) s).o.toList=s.o.toList ++ segOut (src M₀ ap R) κ b (.sibc o):=by
  have hs:=hc.inv.1
  simp only [regs] at hs hrr
  simp only [sibcIR,semXIR_seq,semXIR_blk]
  have c0:=ctx_blk (ps:=[.const oFl 1]) (by simp [Prim.dst,oFl,oR,oKF,regs]) hc
  have f0:rd (runPrims [.const oFl 1] s.M) oFl=1:=by
    simp only [runPrims,List.foldl,Prim.run]; exact rd_set_self (by simp only [oFl]; (clear * - hs; lia))
  have w0 : ∀ p∈[Prim.const oFl 1],p.dst≠rb:=by simp [Prim.dst,oFl]; (clear * - hrb hrr; lia)
  have b0:rd (runPrims [.const oFl 1] s.M) rb=toWord b:=by
    rw [rd_runPrims_of_not_writes w0]; exact hb
  have hrr':rb < regs:=by simp only [regs]; (clear * - hrr; lia)
  obtain ⟨c1,o1,b1,f1⟩:=cmpW_sem I ap false hA _ c0 (oa:=o - 4) (ob:=o + 1) hrb hrr' b0
  generalize semXIR I (cmpW ap rb (o - 4) (o + 1)) ⟨runPrims [.const oFl 1] s.M,s.o⟩=s1 at c1 o1 b1 f1
  obtain ⟨c2,o2,b2,f2⟩:=cmpW_sem I ap false hA _ c1 (oa:=o - 3) (ob:=o + 2) hrb hrr' b1
  generalize semXIR I (cmpW ap rb (o - 3) (o + 2)) s1=s2 at c2 o2 b2 f2
  obtain ⟨c3,o3,b3,f3⟩:=cmpW_sem I ap false hA _ c2 (oa:=o - 2) (ob:=o + 3) hrb hrr' b2
  generalize semXIR I (cmpW ap rb (o - 2) (o + 3)) s2=s3 at c3 o3 b3 f3
  obtain ⟨c4,o4,b4,f4⟩:=cmpW_sem I ap true hA _ c3 (oa:=o - 1) (ob:=o + 4) hrb hrr' b3
  generalize semXIR I (cmpW ap rb (o - 1) (o + 4) true) s3=s4 at c4 o4 b4 f4
  rw [f3,f2,f1,f0] at f4
  simp only [Bool.false_eq_true,ite_false,ite_true] at f4
  rw [show b + (o + 1)=b + o + 1 + 0 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),show b + (o + 2)=b + o + 1 + 1 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),
    show b + (o + 3)=b + o + 1 + 2 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),show b + (o + 4)=b + o + 1 + 3 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),
    show b + (o - 4)=b + o - 4 + 0 by (clear * - ho; lia),show b + (o - 3)=b + o - 4 + 1 by (clear * - ho; lia),
    show b + (o - 2)=b + o - 4 + 2 by (clear * - ho; lia),show b + (o - 1)=b + o - 4 + 3 by (clear * - ho; lia)] at f4
  have key:=flag4 (src M₀ ap R) b o
  rw [← f4] at key
  have hO:s4.o=s.o:=by rw [o4,o3,o2,o1]
  rw [semXIR_ite,segOut]
  by_cases hq:(List.range 4).map (fun j => src M₀ ap R (b + o + 1 + j)) =
      (List.range 4).map (fun j => projectSiblingWord j (src M₀ ap R (b + o - 4 + j)))
  · rw [if_neg (fun h => (key.1 h) hq),if_pos hq,
      cpIR_sem I ap hA (by simp only [oK]; (clear * - hrb hrr; lia)) (by norm_num) _ c4 b4,hO]
    simp only [Nat.add_assoc]
  · rw [if_pos (key.2 hq),if_neg hq,
      cpIR_sem I ap hA (by simp only [oK]; (clear * - hrb hrr; lia)) (by norm_num) _ c4 b4,hO]
    simp only [Nat.add_assoc]
theorem segIR_sem (I:Array Word) (ap:AP) {M₀:Mem} {R:ℕ} {κ:Bool}
    (hA : ∀ x,regs≤(addrW ap (toWord R) x).toNat) :
    ∀ (seg:Seg) (d b:ℕ) (s:St),okSeg seg=true→depthSeg seg + d≤9→Ctx M₀ R κ s →
      rd s.M (oBd d)=toWord b →
      (semXIR I (segIR ap d seg) s).o.toList=s.o.toList ++ segOut (src M₀ ap R) κ b seg
  | .nil,_,_,s,_,_,_,_ => by simp [segIR,segOut,semXIR_blk]
  | .cat x y,d,b,s,hok,hd,hc,hb => by
    simp only [okSeg,Bool.and_eq_true] at hok
    simp only [depthSeg] at hd
    have h1:=segIR_sem I ap hA x d b s hok.1 (by (clear * - x d y hd; lia)) hc hb
    have c1:=ctx_segIR I ap x d (by (clear * - x d y hd; lia)) hc
    have k1:rd (semXIR I (segIR ap d x) s).M (oBd d)=toWord b :=
      (frame I _ s (wf_segIR ap x d (by (clear * - x d y hd; lia))) hc.inv _ (by simp only [oBd,regs]; (clear * - d x y hd; lia))
        (noW_segIR ap x d _ (.inr (.inr (.inr rfl))))).trans hb
    rw [segIR,semXIR_seq,segIR_sem I ap hA y d b _ hok.2 (by (clear * - y d x hd; lia)) c1 k1,h1,segOut,List.append_assoc]
  | .kite x y,d,b,s,hok,hd,hc,hb => by
    simp only [okSeg,Bool.and_eq_true] at hok
    simp only [depthSeg] at hd
    rw [segIR,semXIR_ite,segOut]
    cases κ
    · rw [if_pos (hc.k.2 rfl),if_neg (by decide)]
      exact segIR_sem I ap hA y d b s hok.2 (by (clear * - y d x hd; lia)) hc hb
    · rw [if_neg (fun h => absurd (hc.k.1 h) (by decide)),if_pos rfl]
      exact segIR_sem I ap hA x d b s hok.1 (by (clear * - x d y hd; lia)) hc hb
  | .wd x,_,_,s,_,_,hc,_ => by
    have hs:=hc.inv.1
    simp only [regs] at hs
    simp [segIR,segOut,semXIR,runPrims,Prim.run,rd_set_self (show oX < s.M.size by simp only [oX]; lia)]
  | .cp o n,d,b,s,hok,_,hc,hb => by
    simp only [okSeg,decide_eq_true_eq] at hok
    have:=cpIR_sem I ap hA (rb:=oBd d) (o:=o) (n:=n) (b:=b) (by simp only [oBd,oK]; (clear * - d; lia)) (by (clear * - n o d hok; lia)) s hc hb
    rw [segIR,segOut]; exact this
  | .sibc o,d,b,s,hok,hd,hc,hb => by
    simp only [okSeg,decide_eq_true_eq] at hok
    simp only [depthSeg] at hd
    rw [segIR]
    exact sibcIR_sem I ap hA s hc (by simp only [oBd]; (clear * - d o hd; lia)) (by simp only [oBd,regs]; (clear * - d o hd; lia)) hok hb
  | .shw o,d,b,s,_,_,hc,hb => by
    have hs:=hc.inv.1
    simp only [regs] at hs
    simp only [segIR,semXIR_seq,semXIR_blk]
    have c1:=ctx_blk (ps:=[.const oK (toWord o),.op .add oU (oBd d) oK]) (by simp [Prim.dst,oK,oU,oR,oKF,regs]) hc
    have u1:rd (runPrims [.const oK (toWord o),.op .add oU (oBd d) oK] s.M) oU=toWord (b + o):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oK,oU,oBd] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [hb,add_toWord]
    obtain ⟨l1,l2⟩:=ldw_src I ap hA _ c1 (by (try dsimp only); exact u1)
    have c2:=ctx_ldw I ap c1
    have u2:=ldw_keep I ap _ c1.inv (r:=oU) (by simp [oU,regs]) (by simp [oU,oK,oT1,oT2,oT3,oAd,oX])
    generalize semXIR I (ldw ap) ⟨runPrims [.const oK (toWord o),.op .add oU (oBd d) oK] s.M,s.o⟩=s2 at l1 l2 c2 u2
    have hs2:=c2.inv.1
    simp only [regs] at hs2
    have c3:=ctx_blk (ps:=[.op .or oY oX oX,.op .add oU oU cOne]) (by simp [Prim.dst,oY,oU,oR,oKF,regs]) c2
    have u3:rd (runPrims [.op .or oY oX oX,.op .add oU oU cOne] s2.M) oU=toWord (b + o + 1):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oY,oU,oX,cOne] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [u2,u1,one_cOne c2.inv,add_one_toWord]
    have y3:rd (runPrims [.op .or oY oX oX,.op .add oU oU cOne] s2.M) oY=src M₀ ap R (b + o):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oY,oU,oX] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [l1,or_self_eval]
    obtain ⟨l4,l5⟩:=ldw_src I ap hA _ c3 (by (try dsimp only); exact u3)
    have y4:=ldw_keep I ap _ c3.inv (r:=oY) (by simp [oY,regs]) (by simp [oY,oK,oT1,oT2,oT3,oAd,oX])
    generalize h4:semXIR I (ldw ap) ⟨runPrims [.op .or oY oX oX,.op .add oU oU cOne] s2.M,s2.o⟩=s4 at l4 l5 y4
    have c4:Ctx M₀ R κ s4:=by rw [← h4]; exact ctx_ldw I ap c3
    have hs4:=c4.inv.1
    simp only [regs] at hs4
    simp only [semXIR,runPrims,List.foldl,Prim.run,Array.toList_push,l5,l2,segOut]
    simp (disch:=first | decide | (simp only [size_set,oY,oX,oK] at *; omega)) only [rd_set_self,rd_set_ne]
    rw [l4,y4,y3,shl_c _ _ (by norm_num),shr_c _ _ (by norm_num)]
    rfl
  | .sh8 o,d,b,s,_,_,hc,hb => by
    have hs:=hc.inv.1
    simp only [regs] at hs
    simp only [segIR,semXIR_seq,semXIR_blk]
    have c1:=ctx_blk (ps:=[.const oK (toWord o),.op .add oU (oBd d) oK]) (by simp [Prim.dst,oK,oU,oR,oKF,regs]) hc
    have u1:rd (runPrims [.const oK (toWord o),.op .add oU (oBd d) oK] s.M) oU=toWord (b + o):=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oK,oU,oBd] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [hb,add_toWord]
    obtain ⟨l1,l2⟩:=ldw_src I ap hA _ c1 (by (try dsimp only); exact u1)
    have c2:=ctx_ldw I ap c1
    generalize semXIR I (ldw ap) ⟨runPrims [.const oK (toWord o),.op .add oU (oBd d) oK] s.M,s.o⟩=s2 at l1 l2 c2
    have hs2:=c2.inv.1
    simp only [regs] at hs2
    simp only [semXIR,runPrims,List.foldl,Prim.run,Array.toList_push,l2,segOut]
    simp (disch:=first | decide | (simp only [size_set,oX,oK] at *; omega)) only [rd_set_self,rd_set_ne]
    rw [l1,shr_c _ _ (by norm_num)]
  | .rep c s' x,d,b,s,hok,hd,hc,hb => by
    simp only [okSeg,Bool.and_eq_true,decide_eq_true_eq] at hok
    simp only [depthSeg] at hd
    have hs:=hc.inv.1
    simp only [regs] at hs
    rw [segIR,semXIR_seq,semXIR_blk]
    have c1:=ctx_blk (ps:=[.op .or (oBd (d + 1)) (oBd d) (oBd d),.const (oNd d) (toWord c)])
      (by simp [Prim.dst,oBd,oNd,oR,oKF,regs]; (clear * - d c x s hd; lia)) hc
    have b1:rd (runPrims [.op .or (oBd (d + 1)) (oBd d) (oBd d),.const (oNd d) (toWord c)] s.M)
        (oBd (d + 1))=toWord b:=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [size_set,oBd,oNd] at *; omega)) only [rd_set_self,rd_set_ne]
      rw [or_self_eval,hb]
    have n1:rd (runPrims [.op .or (oBd (d + 1)) (oBd d) (oBd d),.const (oNd d) (toWord c)] s.M)
        (oNd d)=toWord c:=by
      simp only [runPrims,List.foldl,Prim.run]
      simp (disch:=((clear * - d s c x hd hs; (try simp only [size_set,oBd,oNd] at *); omega))) only [rd_set_self,rd_set_ne]
    generalize runPrims [.op .or (oBd (d + 1)) (oBd d) (oBd d),.const (oNd d) (toWord c)] s.M=M1 at c1 b1 n1 ⊢
    have:=loopK_emit I (c:=oCd d) (n:=oNd d) (K:=c)
      (b := .seq (segIR ap (d + 1) x) (.blk [.const oK (toWord s'),.op .add (oBd (d + 1)) (oBd (d + 1)) oK]))
      (fun j s'' => Ctx M₀ R κ s''∧rd s''.M (oBd (d + 1))=toWord (b + s' * j))
      (fun j => segOut (src M₀ ap R) κ (b + s' * j) x) ⟨M1,s.o⟩ c1.inv
      (by simp only [oCd]; (clear * - d c x s; lia)) (by simp only [oCd,regs]; (clear * - d c x s hd; lia)) (by simp only [oCd,oNd]; (clear * - d c x s; lia))
      (by (clear * - c x d s hok; lia)) n1
      ⟨ctx_entryK (by simp only [oCd]; (clear * - d c x s; lia)) (by simp only [oCd,regs]; (clear * - d c x s hd; lia)) (by simp only [oCd,oR]; (clear * - d c x s; lia))
        (by simp only [oCd,oKF]; (clear * - d c x s; lia)) c1,
        by rw [entryK_frame _ (by simp only [oCd,oBd]; (clear * - d c x s; lia)) (by simp only [oBd,cTmp]; (clear * - d c x s; lia))]; simpa using b1⟩
      (fun j s'' _ ⟨q1,q2⟩ => by
        have h1:=segIR_sem I ap hA x (d + 1) (b + s' * j) s'' hok.2 (by (clear * - x d c s hd j; lia)) q1 q2
        have c2:=ctx_segIR I ap x (d + 1) (by (clear * - x d c s hd j; lia)) q1
        have k2:rd (semXIR I (segIR ap (d + 1) x) s'').M (oBd (d + 1))=toWord (b + s' * j) :=
          (frame I _ s'' (wf_segIR ap x (d + 1) (by (clear * - x d c s hd j; lia))) q1.inv _ (by simp only [oBd,regs]; (clear * - d c x s hd j; lia))
            (noW_segIR ap x (d + 1) _ (.inr (.inr (.inr rfl))))).trans q2
        simp only [semXIR_seq,semXIR_blk]
        generalize semXIR I (segIR ap (d + 1) x) s''=s3 at h1 c2 k2 ⊢
        have hs3:=c2.inv.1
        simp only [regs] at hs3
        refine ⟨h1,ctx_decS (by simp only [oCd]; (clear * - d c x s j s3; lia)) (by simp only [oCd,regs]; (clear * - d c x s hd j s3; lia))
          (by simp only [oCd,oR]; (clear * - d c x s j s3; lia)) (by simp only [oCd,oKF]; (clear * - d c x s j s3; lia))
          (ctx_blk (by simp [Prim.dst,oK,oBd,oR,oKF,regs]; (clear * - d c x s hd j s3; lia)) c2),?_⟩
        rw [rd_decS (by simp only [oCd,oBd]; (clear * - d c x s j s3; lia))]
        simp only [runPrims,List.foldl,Prim.run]
        simp (disch:=first | decide | (simp only [size_set,oBd,oK] at *; omega)) only [rd_set_self,rd_set_ne]
        rw [k2,add_toWord]; congr 1; ring)
    rw [this.1,segOut]
theorem cost_segIR (ap:AP) : ∀ (seg:Seg) (d t:ℕ),cost (segIR ap d seg) t≤segCost seg
  | .nil,_,_ => by simp [segIR,cost,segCost,blkSteps]
  | .cat x y,d,t => by
    have:=cost_segIR ap x d t; have:=cost_segIR ap y d t
    simp only [segIR,cost,segCost]; omega
  | .kite x y,d,t => by
    have:=cost_segIR ap x d t; have:=cost_segIR ap y d t
    simp only [segIR,cost,segCost]; omega
  | .wd _,_,_ => by simp [segIR,cost,segCost,blkSteps]
  | .cp _ n,_,_ => by
    have:=toNat_toWord_le n
    simp [segIR,cpIR,ldw,ldPs,cost,segCost,blkSteps]; (clear * - n this; omega)
  | .rep c _ x,d,t => by
    have h1:=cost_segIR ap x (d + 1) t
    have h2:=toNat_toWord_le c
    have h3:=Nat.mul_le_mul h2 (Nat.add_le_add_right h1 7)
    simp only [segIR,cost,segCost,blkSteps,List.length_cons,List.length_nil]
    rw [show (if 0 + 1 + 1=0 then 1 else 2 * (0 + 1 + 1) - 1)=3 from rfl,
      show cost (segIR ap (d + 1) x) t + 3 + 1 + 3=cost (segIR ap (d + 1) x) t + 7 by (clear * - ap d x t c; omega)]
    (clear * - c ap d x t h3; omega)
  | .shw _,_,_ => by simp [segIR,ldw,ldPs,cost,segCost,blkSteps]
  | .sh8 _,_,_ => by simp [segIR,ldw,ldPs,cost,segCost,blkSteps]
  | .sibc _,_,_ => by
    simp [segIR,sibcIR,cmpW,cmpMask,cpIR,ldw,ldPs,cost,segCost,blkSteps,toNat_toWord]
theorem sizeIR_segIR (ap:AP) : ∀ (seg:Seg) (d:ℕ),sizeIR (segIR ap d seg)=segSize seg
  | .nil,_ => by simp [segIR,sizeIR,segSize,blkSteps]
  | .cat x y,d | .kite x y,d => by
    simp only [segIR,sizeIR,segSize,sizeIR_segIR ap x d,sizeIR_segIR ap y d]
  | .wd _,_ => by simp [segIR,sizeIR,segSize,blkSteps]
  | .cp _ _,_ => by simp [segIR,cpIR,ldw,ldPs,sizeIR,segSize,blkSteps]
  | .rep _ _ x,d => by
    simp only [segIR,sizeIR,segSize,sizeIR_segIR ap x (d + 1),blkSteps,List.length_cons,
      List.length_nil]
    norm_num; (clear * - x; lia)
  | .shw _,_ => by simp [segIR,ldw,ldPs,sizeIR,segSize,blkSteps]
  | .sh8 _,_ => by simp [segIR,ldw,ldPs,sizeIR,segSize,blkSteps]
  | .sibc _,_ => by simp [segIR,sibcIR,cmpW,cmpMask,cpIR,ldw,ldPs,sizeIR,segSize,blkSteps]
theorem outs_segIR (ap:AP) : ∀ (seg:Seg) (d t:ℕ),outs (segIR ap d seg) t≤segOuts seg
  | .nil,_,_ => by simp [segIR,outs,segOuts]
  | .cat x y,d,t => by
    have:=outs_segIR ap x d t; have:=outs_segIR ap y d t
    simp only [segIR,outs,segOuts]; lia
  | .kite x y,d,t => by
    have:=outs_segIR ap x d t; have:=outs_segIR ap y d t
    simp only [segIR,outs,segOuts]; lia
  | .wd _,_,_ => by simp [segIR,outs,segOuts]
  | .cp _ n,_,_ => by
    have:=toNat_toWord_le n
    simp [segIR,cpIR,ldw,outs,segOuts]; (clear * - this; lia)
  | .rep c _ x,d,t => by
    have h1:=outs_segIR ap x (d + 1) t
    have h2:=toNat_toWord_le c
    simp only [segIR,outs,segOuts,Nat.add_zero,Nat.zero_add]
    exact Nat.mul_le_mul h2 h1
  | .shw _,_,_ => by simp [segIR,ldw,outs,segOuts]
  | .sh8 _,_,_ => by simp [segIR,ldw,outs,segOuts]
  | .sibc _,_,_ => by simp [segIR,sibcIR,cmpW,cmpMask,cpIR,ldw,outs,segOuts,toNat_toWord]
end Lvm.X
end
namespace Lvm.X
open RecursionFast Lvm
def lensB (b:Blk):List ℕ:=b.queries.map Prod.snd
def lanesOf (l:List ℕ):ℕ:=(l.map fun len => 5 + len / 8).sum
def opS (row path:ℕ):ℕ:=5 + row / 8 + 13 * path
theorem walk_append : ∀ (u:ℕ) (l₁ l₂:List ℕ),
    walk u (l₁ ++ l₂)=walk u l₁ ++ walk (u + lanesOf l₁) l₂
  | _,[],_ => by simp [lanesOf,walk]
  | u,len :: r,l₂ => by
    simp only [List.cons_append,walk,walk_append _ r l₂,lanesOf,List.map_cons,List.sum_cons]
    congr 3; (clear * - u len r; omega)
theorem walk_rep64 : ∀ (w path:ℕ),
    walk w (List.replicate path 64)=(List.range path).map fun h => (w + 13 * h,64)
  | _,0 => rfl
  | w,path + 1 => by
    rw [List.replicate_succ,walk,walk_rep64 _ path,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,Function.comp_def,Nat.mul_zero,Nat.add_zero]
    congr 1
    exact List.map_congr_left fun h _ => by simp only [Prod.mk.injEq,and_true]; (clear * - w h; omega)
theorem lanesOf_pos (row path:ℕ):lanesOf (row :: List.replicate path 64)=opS row path:=by
  simp [lanesOf,opS,List.map_replicate,List.sum_replicate]; ring
theorem walk_reps (row path:ℕ) : ∀ (u t:ℕ),
    walk u (List.replicate t (row :: List.replicate path 64)).flatten =
      (List.range t).flatMap fun j => walk (u + opS row path * j) (row :: List.replicate path 64)
  | _,0 => rfl
  | u,t + 1 => by
    rw [List.replicate_succ,List.flatten_cons,walk_append,lanesOf_pos,walk_reps row path _ t,
      List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [Nat.mul_zero,Nat.add_zero]
    congr 1
    exact List.flatMap_congr fun j _ => by congr 1; rw [Nat.succ_eq_add_one]; ring
theorem lensB_opn (t row path:ℕ) :
    lensB (.opn t row path)=(List.replicate t (row :: List.replicate path 64)).flatten:=by
  simp [lensB,Blk.queries,List.map_flatten,List.map_replicate]
theorem lanes_eq (b:Blk):b.lanes=lanesOf (lensB b):=by
  cases b with
  | one c len => simp [Blk.lanes,lensB,Blk.queries,lanesOf] <;> omega
  | opn t row path =>
    rw [lensB_opn,Blk.lanes]
    induction t with
    | zero => simp [lanesOf]
    | succ t ih =>
      rw [List.replicate_succ,List.flatten_cons]
      simp only [lanesOf,List.map_append,List.sum_append] at ih ⊢
      rw [← ih]
      have:=lanesOf_pos row path
      simp only [lanesOf] at this
      rw [this,opS]; ring
def blkTSeg (u:ℕ):Blk→Seg
  | .one _ len => .cat (.wd (toWord len)) (.cp (u + 1) (len / 8 + 4))
  | .opn t row path => .rep t (opS row path)
      (.cat (.cat (.wd (toWord row)) (.cp (u + 1) (row / 8 + 4)))
        (.rep path 13 (.cat (.wd (toWord 64)) (.cp (u + 6 + row / 8) 12))))
def blkTSegs:ℕ→List Blk→Seg
  | _,[] => .nil
  | u,b :: bs => .cat (blkTSeg u b) (blkTSegs (u + b.lanes) bs)
def trSegL:Seg :=
  .cat (.wd (toWord (qS pX))) (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4)
    (blkTSegs 6 (blocks pX)))))
theorem segOut_blkTSeg (W:ℕ→Word) (κ:Bool) (b u:ℕ) (blk:Blk) :
    segOut W κ b (blkTSeg u blk)=(walk (b + u) (lensB blk)).flatMap fun x => entW W x.1 x.2:=by
  cases blk with
  | one c len =>
    simp only [blkTSeg,segOut,lensB,Blk.queries,List.map_cons,List.map_nil,walk,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,entW,wsAt,List.singleton_append,
      List.cons.injEq,true_and]
    all_goals exact List.map_congr_left fun j _ => by congr 1 <;> omega
  | opn t row path =>
    rw [lensB_opn,walk_reps,List.flatMap_assoc]
    simp only [blkTSeg,segOut]
    refine List.flatMap_congr fun j _ => ?_
    rw [walk,walk_rep64,List.flatMap_cons,List.flatMap_map]
    generalize opS row path * j=A
    simp only [entW,wsAt,List.singleton_append,List.cons_append,List.nil_append,List.cons.injEq,
      true_and,List.append_cancel_left_eq,show 64 / 8 + 4=12 from rfl]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun k _ => by congr 1 <;> (clear * - b A u k; omega))
      (List.flatMap_congr fun h _ => ?_)
    simp only [List.cons.injEq,true_and]
    exact List.map_congr_left fun k _ => by congr 1 <;> (clear * - b A h u row k; omega)
theorem segOut_blkTSegs (W:ℕ→Word) (κ:Bool) (b:ℕ) : ∀ (u:ℕ) (bs:List Blk),
    segOut W κ b (blkTSegs u bs) =
      (walk (b + u) (bs.flatMap lensB)).flatMap fun x => entW W x.1 x.2
  | _,[] => rfl
  | u,blk :: bs => by
    rw [blkTSegs,segOut,segOut_blkTSeg,segOut_blkTSegs W κ b _ bs,List.flatMap_cons,
      walk_append,List.flatMap_append,lanes_eq,Nat.add_assoc]
def blkPSeg (u:ℕ):Blk→Seg
  | .one .seed len => .cp (u + 5) ((len - 32) / 8)
  | .one .fs len => .cp (u + 5) ((len - 32) / 8)
  | .one _ _ => .nil
  | .opn t row path => .rep t (opS row path)
      (.cat (.cp (u + 1) (row / 8)) (.rep path 13 (.sibc (u + 5 + row / 8))))
def blkPSegs:ℕ→List Blk→Seg
  | _,[] => .nil
  | u,b :: bs => .cat (blkPSeg u b) (blkPSegs (u + b.lanes) bs)
def pSegL:Seg := .cat (.wd (toWord 0x53)) (blkPSegs 6 (blocks pX))
def blkOk:Blk→Bool
  | .one .seed len | .one .fs len => len != 64 && !decide (len∈leafLens)
  | .one _ _ => false
  | .opn _ row _ => decide (row∈leafLens)
private theorem okSeg_blkTSeg (u:ℕ) (b:Blk):okSeg (blkTSeg u b)=okSeg (blkTSeg 0 b):=by
  cases b <;> simp [blkTSeg,okSeg]
private theorem okSeg_blkPSeg (u:ℕ) (b:Blk):okSeg (blkPSeg u b)=okSeg (blkPSeg 0 b):=by
  cases b with
  | one c len => cases c <;> simp [blkPSeg,okSeg]
  | opn t row path =>
    simp only [blkPSeg,okSeg]
    rw [decide_eq_true (by (clear * - u row; omega):4≤u + 5 + row / 8),decide_eq_true (by (clear * - row; omega):4≤5 + row / 8)]
private theorem okSeg_blkTSegs : ∀ (u:ℕ) (bs:List Blk),
    okSeg (blkTSegs u bs)=bs.all fun b => okSeg (blkTSeg 0 b)
  | _,[] => rfl
  | u,b :: bs => by rw [blkTSegs,okSeg,okSeg_blkTSeg,okSeg_blkTSegs _ bs,List.all_cons]
private theorem okSeg_blkPSegs : ∀ (u:ℕ) (bs:List Blk),
    okSeg (blkPSegs u bs)=bs.all fun b => okSeg (blkPSeg 0 b)
  | _,[] => rfl
  | u,b :: bs => by rw [blkPSegs,okSeg,okSeg_blkPSeg,okSeg_blkPSegs _ bs,List.all_cons]
private theorem depthSeg_blkTSegs : ∀ (u:ℕ) (bs:List Blk),depthSeg (blkTSegs u bs)≤2
  | _,[] => by simp [blkTSegs,depthSeg]
  | u,b :: bs => by
    rw [blkTSegs,depthSeg]
    refine max_le ?_ (depthSeg_blkTSegs _ bs)
    cases b <;> simp [blkTSeg,depthSeg]
private theorem depthSeg_blkPSegs : ∀ (u:ℕ) (bs:List Blk),depthSeg (blkPSegs u bs)≤2
  | _,[] => by simp [blkPSegs,depthSeg]
  | u,b :: bs => by
    rw [blkPSegs,depthSeg]
    refine max_le ?_ (depthSeg_blkPSegs _ bs)
    cases b with
    | one c len => cases c <;> simp [blkPSeg,depthSeg]
    | opn t row path => simp [blkPSeg,depthSeg]
private theorem blocks_segs:(blocks pX).all (fun b => blkOk b && okSeg (blkTSeg 0 b) &&
    okSeg (blkPSeg 0 b))=true:=by
  rw [blocks,schedule,phases_P20_lit]; decide +kernel
theorem blocks_ok:(blocks pX).all blkOk=true :=
  List.all_eq_true.mpr fun b hb => by
    have:=List.all_eq_true.mp blocks_segs b hb
    simp only [Bool.and_eq_true] at this
    exact this.1.1
theorem walk_lt : ∀ (u:ℕ) (l:List ℕ),∀ x∈walk u l,u≤x.1∧x.1 + 5 + x.2 / 8≤u + lanesOf l
  | _,[],x,hx => by cases hx
  | u,len :: r,x,hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [lanesOf,List.map_cons,List.sum_cons]; (clear * - u len r; lia)
    · have:=walk_lt _ r x hx
      simp only [lanesOf,List.map_cons,List.sum_cons] at this ⊢; (clear * - u x len r this; lia)
theorem entAt_congr {W W':ℕ→Word} {u len:ℕ} (h : ∀ v < u + 5 + len / 8,W v=W' v) :
    entAt W u len=entAt W' u len:=by
  have e1:wsAt W (u + 1) (len / 8)=wsAt W' (u + 1) (len / 8) :=
    List.map_congr_left fun j hj => h _ (by simp at hj; (clear * - hj; omega))
  have e2:wsAt W (u + 1 + len / 8) 4=wsAt W' (u + 1 + len / 8) 4 :=
    List.map_congr_left fun j hj => h _ (by simp at hj; (clear * - hj; omega))
  simp only [entAt,e1,e2]
theorem segs_ok:okSeg trSegL=true∧depthSeg trSegL≤2∧okSeg pSegL=true ∧
    depthSeg pSegL≤2:=by
  have h:=List.all_eq_true.mp blocks_segs
  simp only [Bool.and_eq_true] at h
  refine ⟨?_,?_,?_,?_⟩
  · simp only [trSegL,okSeg,okSeg_blkTSegs,Bool.and_eq_true,List.all_eq_true]
    exact ⟨trivial,trivial,trivial,by decide,fun b hb => (h b hb).1.2⟩
  · simp only [trSegL,depthSeg]
    simpa using depthSeg_blkTSegs 6 (blocks pX)
  · simp only [pSegL,okSeg,okSeg_blkPSegs,Bool.and_eq_true,List.all_eq_true]
    exact ⟨trivial,fun b hb => (h b hb).2⟩
  · simp only [pSegL,depthSeg]
    simpa using depthSeg_blkPSegs 6 (blocks pX)
end Lvm.X
end

-- Lvm6XChild.lean
section
namespace Lvm6.X
open RecursionFast Lvm.X
def sigOf (W:ℕ→Word) (b:ℕ):Sig :=
  ⟨(W b).toNat,(List.range wotsLen).map fun e => digW (wsAt W (b + 1 + 4 * e) 4),
    (List.range sigHeight).map fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)⟩
theorem flatMap_wsAt4 (W:ℕ→Word) (u:ℕ) :
    ∀ k,(List.range k).flatMap (fun e => wsAt W (u + 4 * e) 4)=wsAt W u (4 * k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ,List.flatMap_append,flatMap_wsAt4 W u k,List.flatMap_singleton,
      show 4 * (k + 1)=4 * k + 4 by ring,wsAt_add]
theorem sigWords_sigOf (W:ℕ→Word) (b:ℕ):sigWords (sigOf W b)=wsAt W b 597:=by
  have e1:(List.range wotsLen).flatMap (fun e => packBytes (digW (wsAt W (b + 1 + 4 * e) 4)).toList) =
      wsAt W (b + 1) 532:=by
    rw [List.flatMap_congr (fun e _ => packBytes_digW (length_wsAt W _ 4)),flatMap_wsAt4 W (b + 1) wotsLen,
      show 4 * wotsLen=532 from rfl]
  have e2:(List.range sigHeight).flatMap
      (fun e => packBytes (digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)).toList)=wsAt W (b + 533) 64:=by
    rw [List.flatMap_congr (fun e _ => packBytes_digW (length_wsAt W _ 4)),
      flatMap_wsAt4 W (b + 1 + 4 * wotsLen) sigHeight,show 4 * wotsLen=532 from rfl,
      show 4 * sigHeight=64 from rfl,show b + 1 + 532=b + 533 by ring]
  simp only [sigWords,sigOf,List.flatMap_map,e1,e2,toWord_toNat]
  rw [show 597=1 + 532 + 64 from rfl,wsAt_add,wsAt_add,show b + 1 + 532=b + 533 by ring,
    show wsAt W b 1=[W b] by simp [wsAt]]
  simp
                  def rCV:ℕ:=246
                           def rCP:ℕ:=247
                  def rCN:ℕ:=248
                         def rCC:ℕ:=249
def cpBody:XIR := .seq (.load rCV rCP) (.seq (.out rCV) (.blk [.op .add rCP rCP cOne]))
def outCpIR (src n:ℕ):XIR :=
  .seq (.blk [.const rCP (toWord src),.const rCN (toWord n)]) (.loopK rCC rCN (toWord n) cpBody)
theorem wf_outCpIR (src n:ℕ):WF (outCpIR src n):=by
  simp +decide [outCpIR,cpBody,WF,Writes,Prim.dst,rCV,rCP,rCN,rCC,regs,cTmp]
theorem noLoopT_outCpIR (src n:ℕ):NoLoopT (outCpIR src n):=by
  simp [outCpIR,cpBody,NoLoopT]
theorem sizeIR_outCpIR (src n:ℕ):sizeIR (outCpIR src n)=20:=by
  simp [outCpIR,cpBody,sizeIR,blkSteps]
theorem cost_outCpIR (src n t:ℕ) (hn:n < 2 ^ 64):cost (outCpIR src n) t=12 + 8 * n:=by
  simp [outCpIR,cpBody,cost,blkSteps,toNat_toWord hn]
  ring
theorem outs_outCpIR (src n t:ℕ) (hn:n < 2 ^ 64):outs (outCpIR src n) t=n:=by
  simp [outCpIR,cpBody,outs,toNat_toWord hn]
section Sem
variable (I:Array Word)
theorem outCpIR_sem (s:St) (hM:Inv s.M) {src n:ℕ} (hsrcr:regs≤src) (hsrc:src + n < 2 ^ 64) :
    (semXIR I (outCpIR src n) s).o.toList=s.o.toList ++ wsAt (rd s.M) src n ∧
    (∀ x,regs≤x→ rd (semXIR I (outCpIR src n) s).M x=rd s.M x) ∧
    Inv (semXIR I (outCpIR src n) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs hsrcr
  have hn:n < 2 ^ 64:=by lia
  set pre:XIR := .blk [.const rCP (toWord src),.const rCN (toWord n)] with hpre
  have e:semXIR I (outCpIR src n) s=semXIR I (.loopK rCC rCN (toWord n) cpBody) (semXIR I pre s):=by
    simp only [outCpIR,hpre,semXIR_seq]
  have wpre:WF pre:=by simp +decide [hpre,WF,Prim.dst,rCP,rCN]
  have hM0:=inv_sem I wpre hM
  have r0:rd (semXIR I pre s).M rCP=toWord src∧rd (semXIR I pre s).M rCN=toWord n ∧
      (semXIR I pre s).o=s.o ∧ ∀ x,regs≤x→ rd (semXIR I pre s).M x=rd s.M x:=by
    simp only [hpre,semXIR,runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,trivial,fun x hx => ?_⟩
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,rCP,rCN]; omega))
        only [rd_set_self,rd_set_ne]
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,rCP,rCN]; omega))
        only [rd_set_self,rd_set_ne]
    · simp only [regs] at hx
      simp (disch:=first | decide | (simp only [rCP,rCN]; omega)) only [rd_set_ne]
  obtain ⟨p0,n0,o0,k0⟩:=r0
  rw [e]
  generalize semXIR I pre s=s0 at hM0 p0 n0 o0 k0
  let P:ℕ→St→Prop:=fun j s' => Inv s'.M∧rd s'.M rCP=toWord (src + j) ∧
    (∀ x,regs≤x→ rd s'.M x=rd s.M x)∧s'.o.toList=s.o.toList ++ wsAt (rd s.M) src j
  have hE : ∀ i,i≠rCC→i≠cTmp→ rd (entryK rCC rCN (toWord n) s0.M) i=rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0:P 0 ⟨entryK rCC rCN (toWord n) s0.M,s0.o⟩:=by
    refine ⟨inv_entryK hM0 (by decide),?_,fun x hx => ?_,?_⟩ <;> dsimp only
    · rw [hE _ (by decide) (by decide),p0,Nat.add_zero]
    · simp only [regs] at hx
      rw [hE _ (by simp only [rCC]; lia) (by simp only [cTmp]; lia),k0 x (by simp only [regs]; lia)]
    · rw [o0]; simp [wsAt]
  have hstep : ∀ j s',j < n→P j s'→P (j + 1) (decS rCC (semXIR I cpBody s')):=by
    rintro j s' hj ⟨i1,i2,i3,i4⟩
    have hs':=i1.1
    have h1:rd s'.M cOne=1:=i1.2 0 (by decide)
    simp only [regs] at hs'
    have wb:WF cpBody:=by simp +decide [cpBody,WF,Prim.dst,rCV,rCP]
    have hd : ∀ y,y≠rCC→ rd (decS rCC (semXIR I cpBody s')).M y=rd (semXIR I cpBody s').M y :=
      fun y hy => rd_decS (Ne.symm hy) _
    refine ⟨inv_decS (inv_sem I wb i1) (by decide),?_,fun x hx => ?_,?_⟩
    · rw [hd _ (by decide)]
      simp only [cpBody,semXIR,runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,rCV,rCP]; omega))
        only [rd_set_self,rd_set_ne,i2,h1,XOp.eval]
      rw [toWord_add_one,Nat.add_assoc]
    · rw [hd _ (by simp only [regs,rCC] at *; lia)]
      simp only [regs] at hx
      simp only [cpBody,semXIR,runPrims,List.foldl,Prim.run]
      simp (disch:=first | decide | (simp only [rCV,rCP]; omega)) only [rd_set_ne]
      exact i3 x (by simp only [regs]; lia)
    · rw [show (decS rCC (semXIR I cpBody s')).o=(semXIR I cpBody s').o from rfl]
      simp only [cpBody,semXIR,runPrims,List.foldl,Prim.run,Array.toList_push]
      simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,rCV,rCP]; omega))
        only [rd_set_self,rd_set_ne,i2,toNat_toWord (show src + j < 2 ^ 64 by lia)]
      rw [i4,i3 _ (by simp only [regs]; lia),wsAt_add,List.append_assoc]
      simp [wsAt]
  have hfin:=loopK_run I cpBody P s0 hM0 (c:=rCC) (n:=rCN) (K:=n)
    (by decide) (by decide) (by decide) n0 hn h0 hstep
  obtain ⟨f1,-,f3,f4⟩:=hfin
  exact ⟨f4,f3,f1⟩
end Sem
def rightOf (n:ℕ) (q:Cols) (σ:Sig):Signed:=⟨WitnessSending.encode (.leaf (xs6 n q)),[],σ⟩
theorem length_leafWords (n:ℕ) (q:Cols):(leafWords n q).length=2 + 4 * n:=by
  simp only [leafWords,List.length_cons,List.length_flatMap,List.length_range,blkW,List.length_nil,
    List.map_const',List.sum_replicate,smul_eq_mul]
  ring
theorem signedWords_rightOf (n:ℕ) (q:Cols) (σ:Sig) :
    signedWords (rightOf n q σ)=toWord (16 + 32 * n) :: leafWords n q ++ [toWord 0] ++ sigWords σ:=by
  simp only [signedWords,rightOf,bytesWords,WitnessSending.encode_data,packBytes_wordsBytes,witWords_xs6,
    wordsBytes_length,length_leafWords,logWords,List.length_nil,List.flatMap_nil,List.cons_append,
    List.append_assoc,List.singleton_append]
  rw [show 8 * (2 + 4 * n)=16 + 32 * n by ring]
def rightOutIR (n colB S sLB:ℕ):XIR :=
  .seq (.blk [.const rLV (toWord (16 + 32 * n))]) (.seq (.out rLV) (.seq (leafOutIR n colB S)
    (.seq (.blk [.const rLV 0]) (.seq (.out rLV) (outCpIR sLB 597)))))
theorem wf_rightOutIR (n colB S sLB:ℕ):WF (rightOutIR n colB S sLB) :=
  ⟨by simp +decide [WF,Prim.dst,rLV],trivial,wf_leafOutIR n colB S,by simp +decide [WF,Prim.dst,rLV],
    trivial,wf_outCpIR sLB 597⟩
theorem noLoopT_rightOutIR (n colB S sLB:ℕ):NoLoopT (rightOutIR n colB S sLB) :=
  ⟨trivial,trivial,noLoopT_leafOutIR n colB S,trivial,trivial,noLoopT_outCpIR sLB 597⟩
theorem cost_rightOutIR (n colB S sLB t:ℕ) (hn:n < 2 ^ 64) :
    cost (rightOutIR n colB S sLB) t=4819 + 28 * n:=by
  simp [rightOutIR,cost,cost_leafOutIR n colB S t hn,cost_outCpIR sLB 597 t (by norm_num),blkSteps]
  omega
theorem outs_rightOutIR (n colB S sLB t:ℕ) (hn:n < 2 ^ 64) :
    outs (rightOutIR n colB S sLB) t=601 + 4 * n:=by
  simp only [rightOutIR,outs,outs_leafOutIR n colB S t hn,outs_outCpIR sLB 597 t (by norm_num)]
  omega
theorem rightOutIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {n colB S sLB:ℕ} (hcol:regs≤colB)
    (hS:colB + 2 * n + 3 * S < 2 ^ 64) (hslr:regs≤sLB) (hsl:sLB + 597 < 2 ^ 64) :
    (semXIR I (rightOutIR n colB S sLB) s).o.toList=s.o.toList ++
      signedWords (rightOf n (fun m r => rd s.M (colB + m * S + r)) (sigOf (rd s.M) sLB)) ∧
    (∀ x,regs≤x→ rd (semXIR I (rightOutIR n colB S sLB) s).M x=rd s.M x) ∧
    Inv (semXIR I (rightOutIR n colB S sLB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  rw [signedWords_rightOf,sigWords_sigOf]
  simp only [rightOutIR,semXIR_seq]
  have hM1:=inv_sem I (P := .blk [.const rLV (toWord (16 + 32 * n))]) (by simp +decide [WF,Prim.dst,rLV]) hM
  have k1 : ∀ x,regs≤x→ rd (semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s).M x=rd s.M x :=
    fun x hx => by
      simp only [regs] at hx
      simp only [semXIR,runPrims,List.foldl,Prim.run]
      exact rd_set_ne (by simp only [rLV]; lia)
  have v1:rd (semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s).M rLV=toWord (16 + 32 * n):=by
    simp only [semXIR,runPrims,List.foldl,Prim.run]
    exact rd_set_self (by simp only [rLV]; lia)
  have o1:(semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s).o=s.o:=rfl
  generalize semXIR I (.blk [.const rLV (toWord (16 + 32 * n))]) s=s1 at hM1 k1 v1 o1
  have e2:semXIR I (.out rLV) s1=⟨s1.M,s1.o.push (toWord (16 + 32 * n))⟩:=by
    simp only [semXIR,v1]
  rw [e2]
  obtain ⟨l1,l2,l3⟩:=leafOutIR_sem I ⟨s1.M,s1.o.push (toWord (16 + 32 * n))⟩ hM1 hcol hS
  dsimp only at l1 l2 l3
  generalize semXIR I (leafOutIR n colB S) ⟨s1.M,s1.o.push (toWord (16 + 32 * n))⟩=s2 at l1 l2 l3
  have hcolr : ∀ m r,rd s1.M (colB + m * S + r)=rd s.M (colB + m * S + r) :=
    fun m r => k1 _ (by simp only [regs] at hcol ⊢; lia)
  simp only [hcolr] at l1
  have hs2:=l3.1
  simp only [regs] at hs2
  have hM3:=inv_sem I (P := .blk [.const rLV 0]) (by simp +decide [WF,Prim.dst,rLV]) l3
  have k3 : ∀ x,regs≤x→ rd (semXIR I (.blk [.const rLV 0]) s2).M x=rd s2.M x:=fun x hx => by
    simp only [regs] at hx
    simp only [semXIR,runPrims,List.foldl,Prim.run]
    exact rd_set_ne (by simp only [rLV]; lia)
  have v3:rd (semXIR I (.blk [.const rLV 0]) s2).M rLV=0:=by
    simp only [semXIR,runPrims,List.foldl,Prim.run]
    exact rd_set_self (by simp only [rLV]; lia)
  have o3:(semXIR I (.blk [.const rLV 0]) s2).o=s2.o:=rfl
  generalize semXIR I (.blk [.const rLV 0]) s2=s3 at hM3 k3 v3 o3
  have e4:semXIR I (.out rLV) s3=⟨s3.M,s3.o.push 0⟩:=by simp only [semXIR,v3]
  rw [e4]
  obtain ⟨c1,c2,c3⟩:=outCpIR_sem I ⟨s3.M,s3.o.push 0⟩ hM3 hslr hsl
  dsimp only at c1 c2 c3
  have hsig:wsAt (rd s3.M) sLB 597=wsAt (rd s.M) sLB 597:=by
    simp only [wsAt]
    refine List.map_congr_left fun j _ => ?_
    have hx:regs≤sLB + j:=by simp only [regs] at hslr ⊢; lia
    exact (k3 _ hx).trans ((l2 _ hx).trans (k1 _ hx))
  refine ⟨?_,fun x hx => (c2 x hx).trans ((k3 x hx).trans ((l2 x hx).trans (k1 x hx))),c3⟩
  rw [c1,Array.toList_push,o3,l1,Array.toList_push,o1,hsig]
  simp [toWord_zero',witWords_xs6]
def readTrace6 (lens:List ℕ) (W:ℕ→Word):Trace :=
  q0Ent W :: (walk 6 lens).map fun x => entAt W x.1 x.2
def piece6 (leafLs:List ℕ) (prev:Digest) (e:ByteArray × Digest):List UInt8 :=
  if e.1.data.toList.length=64 then
    (if e.1.data.toList.take 32=(Multiproof.TruncatedMerkle.trimDigest prev).toList then e.1.data.toList.drop 32 else e.1.data.toList.take 32)
  else if e.1.data.toList.length∈leafLs then e.1.data.toList
  else e.1.data.toList.drop 32
def pieces6 (leafLs:List ℕ):Digest→Trace→List UInt8
  | _,[] => []
  | prev,e :: tr => piece6 leafLs prev e ++ pieces6 leafLs e.2 tr
def reassemble6 (leafLs:List ℕ):Trace→Proof
  | _ :: sd :: tr => bArr (sd.1.data.toList.drop 32 ++ pieces6 leafLs sd.2 tr)
  | _ => bArr []
def leftOf6 (lens leafLs:List ℕ) (W:ℕ→Word) (tB sB:ℕ):Signed :=
  ⟨reassemble6 leafLs (readTrace6 lens fun u => W (tB + u)),readTrace6 lens (fun u => W (tB + u)),sigOf W sB⟩
def nodeWit6 (lens leafLs:List ℕ) (c' L:Digest) (n:ℕ) (q:Cols) (W:ℕ→Word) (tB sB sLB:ℕ):Wit :=
  .node c' L (leftOf6 lens leafLs W tB sB) (rightOf n q (sigOf W sLB))
theorem witWords_nodeWit6 (lens leafLs:List ℕ) (c' L:Digest) (n:ℕ) (q:Cols) (W:ℕ→Word)
    (tB sB sLB:ℕ) :
    witWords (nodeWit6 lens leafLs c' L n q W tB sB sLB)=toWord 1 :: packBytes c'.toList ++
      packBytes L.toList ++ signedWords (leftOf6 lens leafLs W tB sB) ++
      (toWord (16 + 32 * n) :: leafWords n q ++ [toWord 0] ++ wsAt W sLB 597):=by
  rw [nodeWit6,witWords,signedWords_rightOf,sigWords_sigOf]
end Lvm6.X
end

-- Lvm6XLeft.lean
section
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm Lvm.X
def okX:Seg→Bool
  | .nil | .wd _ | .sh8 _ => true
  | .cat x y => okX x && okX y
  | .cp _ n => decide (n < 2 ^ 32)
  | .rep c _ x => decide (c < 2 ^ 32) && okX x
  | .sibc o => decide (4≤o)
  | _ => false
theorem okSeg_of_okX : ∀ (s:Seg),okX s=true→ okSeg s=true
  | .nil,_ => rfl
  | .cat x y,h => by
    simp only [okX,Bool.and_eq_true] at h
    simp only [okSeg,okSeg_of_okX x h.1,okSeg_of_okX y h.2,Bool.and_self]
  | .wd _,_ => rfl
  | .cp _ _,h => h
  | .rep _ _ x,h => by
    simp only [okX,Bool.and_eq_true] at h
    simp only [okSeg,h.1,okSeg_of_okX x h.2,Bool.and_self]
  | .shw _,h => by simp [okX] at h
  | .sh8 _,_ => rfl
  | .kite _ _,h => by simp [okX] at h
  | .sibc _,h => h
theorem cost_segIR_okX (ap:AP) (t:ℕ) : ∀ (s:Seg) (d:ℕ),okX s=true→cost (segIR ap d s) t=segCost s
  | .nil,_,_ => by simp [segIR,cost,segCost,blkSteps]
  | .cat x y,d,h => by
    simp only [okX,Bool.and_eq_true] at h
    simp only [segIR,cost,segCost,cost_segIR_okX ap t x d h.1,cost_segIR_okX ap t y d h.2]
  | .wd _,_,_ => by simp [segIR,cost,segCost,blkSteps]
  | .cp _ n,_,h => by
    simp only [okX,decide_eq_true_eq] at h
    simp [segIR,cpIR,ldw,ldPs,cost,segCost,blkSteps,toNat_toWord (show n < 2 ^ 64 by lia)] <;> lia
  | .rep c _ x,d,h => by
    simp only [okX,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [segIR,cost,segCost,blkSteps,List.length_cons,List.length_nil,cost_segIR_okX ap t x (d + 1) h.2,
      toNat_toWord (show c < 2 ^ 64 by lia)]
    norm_num
    ring
  | .shw _,_,h => by simp [okX] at h
  | .sh8 _,_,_ => by simp [segIR,ldw,ldPs,cost,segCost,blkSteps]
  | .kite _ _,_,h => by simp [okX] at h
  | .sibc _,_,_ => by simp [segIR,sibcIR,cmpW,cmpMask,cpIR,ldw,ldPs,cost,segCost,blkSteps,toNat_toWord]
def entSeg (u len:ℕ):Seg := .cat (.wd (toWord len)) (.cp (u + 1) (len / 8 + 4))
def trSegs6:ℕ→List ℕ→Seg
  | _,[] => .nil
  | u,len :: r => .cat (entSeg u len) (trSegs6 (u + 5 + len / 8) r)
def trSeg6 (lens:List ℕ):Seg :=
  .cat (.wd (toWord (lens.length + 1))) (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4) (trSegs6 6 lens))))
def pieceSeg (leafLs:List ℕ) (u len:ℕ):Seg :=
  if len=64 then .sibc u else if len∈leafLs then .cp (u + 1) (len / 8) else .cp (u + 5) ((len - 32) / 8)
def pSegs6 (leafLs:List ℕ):ℕ→List ℕ→Seg
  | _,[] => .nil
  | u,len :: r => .cat (pieceSeg leafLs u len) (pSegs6 leafLs (u + 5 + len / 8) r)
def pSeg6 (leafLs:List ℕ):List ℕ→Seg
  | [] => .nil
  | len :: r => .cat (.cp (6 + 5) ((len - 32) / 8)) (pSegs6 leafLs (6 + 5 + len / 8) r)
def leftSeg (leafLs lens:List ℕ):Seg :=
  .cat (.wd (toWord (8 * segLen false (pSeg6 leafLs lens)))) (.cat (pSeg6 leafLs lens) (trSeg6 lens))
section Words
variable (W:ℕ→Word)
theorem segOut_cp0 (o n:ℕ):segOut W false 0 (.cp o n)=wsAt W o n:=by
  simp only [segOut,wsAt,Nat.zero_add]
theorem segOut_cat (x y:Seg):segOut W false 0 (.cat x y)=segOut W false 0 x ++ segOut W false 0 y:=rfl
theorem trW6 : ∀ (u:ℕ) (r:List ℕ),(∀ len∈r,len % 8=0) →
    ((walk u r).map fun x => entAt W x.1 x.2).flatMap
        (fun e => bytesWords e.1.data.toList ++ packBytes e.2.toList)=segOut W false 0 (trSegs6 u r)
  | _,[],_ => rfl
  | u,len :: r,h8 => by
    simp only [walk,List.map_cons,List.flatMap_cons]
    rw [entryWords_entAt W u len (h8 len (by simp)),trW6 _ r (fun l hl => h8 l (List.mem_cons_of_mem _ hl))]
    simp only [trSegs6,entSeg,segOut,entW,wsAt,Nat.zero_add,List.cons_append,List.nil_append,
      List.append_assoc]
theorem logWords_readTrace6 (lens:List ℕ) (h8 : ∀ len∈lens,len % 8=0) :
    logWords (readTrace6 lens W)=segOut W false 0 (trSeg6 lens):=by
  rw [logWords,readTrace6,List.flatMap_cons,entryWords_q0,trW6 W 6 lens h8]
  simp only [trSeg6,segOut,List.length_cons,List.length_map,length_walk,wsAt,Nat.zero_add,
    List.cons_append,List.nil_append]
theorem piece6_entAt (leafLs:List ℕ) (u len:ℕ) (h8:len % 8=0) :
    piece6 leafLs (digW (wsAt W (u - 4) 4)) (entAt W u len) =
      wordsBytes (segOut W false 0 (pieceSeg leafLs u len)):=by
  have hq:(entAt W u len).1.data.toList=wordsBytes (wsAt W (u + 1) (len / 8)):=rfl
  have hl:(wordsBytes (wsAt W (u + 1) (len / 8))).length=len:=by
    rw [wordsBytes_length,length_wsAt]; lia
  rw [piece6,hq,hl,pieceSeg]
  by_cases h64:len=64
  · subst h64
    have e8:(64:ℕ) / 8=8:=rfl
    simp only [e8,↓reduceIte]
    have t1:(wordsBytes (wsAt W (u + 1) 8)).take 32=wordsBytes (wsAt W (u + 1) 4):=by
      rw [show (32:ℕ)=8 * 4 from rfl,wordsBytes_take,wsAt_take _ _ _ _ (by norm_num)]
    have t2:(wordsBytes (wsAt W (u + 1) 8)).drop 32=wordsBytes (wsAt W (u + 5) 4):=by
      rw [show (32:ℕ)=8 * 4 from rfl,wordsBytes_drop,wsAt_drop,show u + 1 + 4=u + 5 by lia]
    let d:=digW (wsAt W (u - 4) 4)
    let projected:=(List.range 4).map (fun j => projectSiblingWord j (W (u - 4 + j)))
    have full:packBytes d.toList=wsAt W (u - 4) 4:=by
      rw [show d.toList=wordsBytes (wsAt W (u - 4) 4) from digW_toList (length_wsAt _ _ _),
        packBytes_wordsBytes]
    have pack:packBytes (Multiproof.TruncatedMerkle.trimDigest d).toList=projected:=by
      apply List.ext_getElem
      · simp [projected,packBytes_digest_length]
      · intro k hk hk'
        have k4:k < 4:=by simpa [projected] using hk'
        have eq:=Multiproof.TruncatedMerkle.packed_trim_lane d k k4
        rw [full,List.getD_eq_getElem _ _ hk] at eq
        simp only [projected,List.getElem_map,List.getElem_range,projectSiblingWord]
        rw [eq]
        congr 1
        simp [wsAt,List.getD_eq_getElem?_getD,k4,Multiproof.TruncatedMerkle.projectLane]
    have t3:(Multiproof.TruncatedMerkle.trimDigest d).toList=wordsBytes projected:=by
      rw [← pack,Multiproof.TruncatedMerkle.wordsBytes_pack_digest]
    have hsib:segOut W false 0 (.sibc u) =
        if wsAt W (u + 1) 4=projected then wsAt W (u + 5) 4 else wsAt W (u + 1) 4:=by
      simp only [segOut,wsAt,Nat.zero_add,projected]
      rfl
    rw [t1,t2,t3,hsib]
    by_cases he:wsAt W (u + 1) 4=projected
    · rw [if_pos (congrArg wordsBytes he),if_pos he]
    · rw [if_neg (fun e => he (wordsBytes_inj e)),if_neg he]
  · simp only [h64,↓reduceIte]
    by_cases hL:len∈leafLs
    · simp only [hL,↓reduceIte,segOut_cp0]
    · simp only [hL,↓reduceIte,segOut_cp0]
      rw [show (32:ℕ)=8 * 4 from rfl,wordsBytes_drop,wsAt_drop]
      congr 2 <;> lia
theorem pieces6_walk (leafLs:List ℕ) : ∀ (u:ℕ) (r:List ℕ),4≤u→(∀ len∈r,len % 8=0) →
    pieces6 leafLs (digW (wsAt W (u - 4) 4)) ((walk u r).map fun x => entAt W x.1 x.2) =
      wordsBytes (segOut W false 0 (pSegs6 leafLs u r))
  | _,[],_,_ => rfl
  | u,len :: r,hu,h8 => by
    have hn:(entAt W u len).2=digW (wsAt W (u + 5 + len / 8 - 4) 4):=by
      rw [show u + 5 + len / 8 - 4=u + 1 + len / 8 by lia]; rfl
    simp only [walk,List.map_cons]
    rw [pieces6,hn,pieces6_walk leafLs _ r (by lia) (fun l hl => h8 l (List.mem_cons_of_mem _ hl)),
      piece6_entAt W leafLs u len (h8 len (by simp)),pSegs6,segOut_cat,wordsBytes_append]
theorem reassemble6_words (leafLs lens:List ℕ) (h8 : ∀ len∈lens,len % 8=0) :
    (reassemble6 leafLs (readTrace6 lens W)).data.toList=wordsBytes (segOut W false 0 (pSeg6 leafLs lens)):=by
  cases lens with
  | nil => rfl
  | cons len0 r =>
    show (bArr ((entAt W 6 len0).1.data.toList.drop 32 ++ pieces6 leafLs (entAt W 6 len0).2
        ((walk (6 + 5 + len0 / 8) r).map fun x => entAt W x.1 x.2))).data.toList=_
    have hs:(entAt W 6 len0).1.data.toList.drop 32=wordsBytes (wsAt W (6 + 5) ((len0 - 32) / 8)):=by
      rw [show (entAt W 6 len0).1.data.toList=wordsBytes (wsAt W (6 + 1) (len0 / 8)) from rfl,
        show (32:ℕ)=8 * 4 from rfl,wordsBytes_drop,wsAt_drop]
      congr 2 <;> lia
    have hp:pieces6 leafLs (entAt W 6 len0).2 ((walk (6 + 5 + len0 / 8) r).map fun x => entAt W x.1 x.2) =
        wordsBytes (segOut W false 0 (pSegs6 leafLs (6 + 5 + len0 / 8) r)):=by
      rw [← pieces6_walk W leafLs _ r (by lia) (fun l hl => h8 l (List.mem_cons_of_mem _ hl)),
        show 6 + 5 + len0 / 8 - 4=6 + 1 + len0 / 8 by lia]
      rfl
    rw [bArr_data,hs,hp,pSeg6,segOut_cat,segOut_cp0,wordsBytes_append]
theorem segOut_leftSeg (leafLs lens:List ℕ) (h8 : ∀ len∈lens,len % 8=0) :
    segOut W false 0 (leftSeg leafLs lens) =
      bytesWords (reassemble6 leafLs (readTrace6 lens W)).data.toList ++ logWords (readTrace6 lens W):=by
  rw [logWords_readTrace6 W lens h8,bytesWords,reassemble6_words W leafLs lens h8,packBytes_wordsBytes,
    wordsBytes_length,segOut_length]
  simp only [leftSeg,segOut,List.cons_append,List.nil_append]
end Words
theorem readTrace6_congr {W W':ℕ→Word} (lens:List ℕ) (h : ∀ v < 6 + lanesOf lens,W v=W' v) :
    readTrace6 lens W=readTrace6 lens W':=by
  have hq:q0Ent W=q0Ent W':=by
    have e1:W 1=W' 1:=h 1 (by omega)
    have e2:wsAt W 2 4=wsAt W' 2 4:=List.map_congr_left fun j hj => h _ (by simp at hj; omega)
    simp only [q0Ent,e1,e2]
  rw [readTrace6,readTrace6,hq]
  congr 1
  exact List.map_congr_left fun x hx => entAt_congr fun v hv => h v (by have:=walk_lt 6 lens x hx; omega)
def segsF (f:ℕ→ℕ→Seg):ℕ→List ℕ→Seg
  | _,[] => .nil
  | u,len :: r => .cat (f u len) (segsF f (u + 5 + len / 8) r)
theorem trSegs6_eq : ∀ (u:ℕ) (r:List ℕ),trSegs6 u r=segsF entSeg u r
  | _,[] => rfl
  | u,len :: r => by rw [trSegs6,segsF,trSegs6_eq _ r]
theorem pSegs6_eq (leafLs:List ℕ) : ∀ (u:ℕ) (r:List ℕ),pSegs6 leafLs u r=segsF (pieceSeg leafLs) u r
  | _,[] => rfl
  | u,len :: r => by rw [pSegs6,segsF,pSegs6_eq leafLs _ r]
def rep1 (c s:ℕ) (x:Seg):Seg:=if c=1 then x else .rep c s x
def runLens (rs:List (ℕ × ℕ)):List ℕ:=rs.flatMap fun r => List.replicate r.1 r.2
def runsF (f:ℕ→ℕ→Seg):ℕ→List (ℕ × ℕ)→Seg
  | _,[] => .nil
  | u,r :: rs => .cat (rep1 r.1 (5 + r.2 / 8) (f u r.2)) (runsF f (u + r.1 * (5 + r.2 / 8)) rs)
def blkLens (bs:List (ℕ × List (ℕ × ℕ))):List ℕ :=
  bs.flatMap fun b => (List.replicate b.1 (runLens b.2)).flatten
def blksF (f:ℕ→ℕ→Seg):ℕ→List (ℕ × List (ℕ × ℕ))→Seg
  | _,[] => .nil
  | u,b :: bs => .cat (rep1 b.1 (lanesOf (runLens b.2)) (runsF f u b.2))
      (blksF f (u + b.1 * lanesOf (runLens b.2)) bs)
theorem lanesOf_append (l₁ l₂:List ℕ):lanesOf (l₁ ++ l₂)=lanesOf l₁ + lanesOf l₂:=by
  simp only [lanesOf,List.map_append,List.sum_append]
theorem lanesOf_replicate (c len:ℕ):lanesOf (List.replicate c len)=c * (5 + len / 8):=by
  simp only [lanesOf,List.map_replicate,List.sum_replicate,smul_eq_mul]
theorem lanesOf_flatten_replicate (L:List ℕ) : ∀ t,lanesOf (List.replicate t L).flatten=t * lanesOf L
  | 0 => by simp [lanesOf]
  | t + 1 => by rw [List.replicate_succ,List.flatten_cons,lanesOf_append,lanesOf_flatten_replicate L t]; ring
section Comp
variable (W:ℕ→Word)
def Shift (f:ℕ→ℕ→Seg):Prop := ∀ b u len,segOut W false b (f u len)=segOut W false 0 (f (b + u) len)
theorem shift_entSeg:Shift W entSeg:=fun b u len => by
  simp only [entSeg,segOut,Nat.zero_add,List.cons_append,List.nil_append,List.cons.injEq,true_and]
  exact List.map_congr_left fun j _ => by rw [Nat.add_assoc b u 1]
theorem shift_pieceSeg (leafLs:List ℕ):Shift W (pieceSeg leafLs):=fun b u len => by
  unfold pieceSeg
  split_ifs
  · simp only [segOut,Nat.zero_add,Nat.add_assoc]
  · simp only [segOut,Nat.zero_add,Nat.add_assoc]
  · simp only [segOut,Nat.zero_add,Nat.add_assoc]
theorem segOut_rep_succ (b c s:ℕ) (x:Seg) :
    segOut W false b (.rep (c + 1) s x)=segOut W false b x ++ segOut W false (b + s) (.rep c s x):=by
  simp only [segOut]
  rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.mul_zero,Nat.add_zero]
  congr 1
  exact List.flatMap_congr fun j _ => by congr 1; simp only [Nat.succ_eq_add_one]; ring
theorem segOut_rep1 (b c s:ℕ) (x:Seg):segOut W false b (rep1 c s x)=segOut W false b (.rep c s x):=by
  unfold rep1
  split_ifs with h
  · subst h; rw [segOut_rep_succ]; simp [segOut]
  · rfl
theorem segOut_segsF_append (f:ℕ→ℕ→Seg) : ∀ (u:ℕ) (l₁ l₂:List ℕ),
    segOut W false 0 (segsF f u (l₁ ++ l₂)) =
      segOut W false 0 (segsF f u l₁) ++ segOut W false 0 (segsF f (u + lanesOf l₁) l₂)
  | u,[],l₂ => by simp [segsF,segOut,lanesOf]
  | u,len :: r,l₂ => by
    rw [List.cons_append,segsF,segsF,segOut,segOut,segOut_segsF_append f _ r l₂,List.append_assoc]
    simp only [lanesOf,List.map_cons,List.sum_cons]
    rw [show u + 5 + len / 8 + (List.map (fun len => 5 + len / 8) r).sum =
      u + (5 + len / 8 + (List.map (fun len => 5 + len / 8) r).sum) by omega]
theorem segOut_segsF_shift {f:ℕ→ℕ→Seg} (hf:Shift W f) : ∀ (b u:ℕ) (L:List ℕ),
    segOut W false b (segsF f u L)=segOut W false 0 (segsF f (b + u) L)
  | _,_,[] => rfl
  | b,u,len :: r => by
    rw [segsF,segsF,segOut,segOut,hf,segOut_segsF_shift hf b _ r,
      show b + (u + 5 + len / 8)=b + u + 5 + len / 8 by omega]
theorem segOut_rep_run {f:ℕ→ℕ→Seg} (hf:Shift W f) (u len:ℕ) : ∀ (c b:ℕ),
    segOut W false b (.rep c (5 + len / 8) (f u len))=segOut W false 0 (segsF f (b + u) (List.replicate c len))
  | 0,_ => by simp [segOut,segsF]
  | c + 1,b => by
    rw [segOut_rep_succ,segOut_rep_run hf u len c,hf,List.replicate_succ,segsF,segOut,
      show b + (5 + len / 8) + u=b + u + 5 + len / 8 by lia]
theorem segOut_runsF {f:ℕ→ℕ→Seg} (hf:Shift W f) : ∀ (rs:List (ℕ × ℕ)) (b u:ℕ),
    segOut W false b (runsF f u rs)=segOut W false 0 (segsF f (b + u) (runLens rs))
  | [],_,_ => rfl
  | r :: rs,b,u => by
    have e:runLens (r :: rs)=List.replicate r.1 r.2 ++ runLens rs:=by simp [runLens]
    rw [runsF,segOut,segOut_rep1,segOut_rep_run W hf,segOut_runsF hf rs,e,segOut_segsF_append,
      lanesOf_replicate,show b + (u + r.1 * (5 + r.2 / 8))=b + u + r.1 * (5 + r.2 / 8) by omega]
theorem segOut_rep_blk {f:ℕ→ℕ→Seg} (hf:Shift W f) (u:ℕ) (rs:List (ℕ × ℕ)) : ∀ (t b:ℕ),
    segOut W false b (.rep t (lanesOf (runLens rs)) (runsF f u rs)) =
      segOut W false 0 (segsF f (b + u) (List.replicate t (runLens rs)).flatten)
  | 0,_ => by simp [segOut,segsF]
  | t + 1,b => by
    rw [segOut_rep_succ,segOut_rep_blk hf u rs t,segOut_runsF W hf,List.replicate_succ,List.flatten_cons,
      segOut_segsF_append,show b + lanesOf (runLens rs) + u=b + u + lanesOf (runLens rs) by lia]
theorem segOut_blksF {f:ℕ→ℕ→Seg} (hf:Shift W f) : ∀ (bs:List (ℕ × List (ℕ × ℕ))) (u:ℕ),
    segOut W false 0 (blksF f u bs)=segOut W false 0 (segsF f u (blkLens bs))
  | [],_ => rfl
  | b :: bs,u => by
    have e:blkLens (b :: bs)=(List.replicate b.1 (runLens b.2)).flatten ++ blkLens bs:=by simp [blkLens]
    rw [blksF,segOut,segOut_rep1,segOut_rep_blk W hf,segOut_blksF hf bs,e,segOut_segsF_append,
      lanesOf_flatten_replicate,Nat.zero_add]
end Comp
def pSegB (leafLs:List ℕ) (len0:ℕ) (bs:List (ℕ × List (ℕ × ℕ))):Seg :=
  .cat (.cp (6 + 5) ((len0 - 32) / 8)) (blksF (pieceSeg leafLs) (6 + 5 + len0 / 8) bs)
def trSegB (len0:ℕ) (bs:List (ℕ × List (ℕ × ℕ))):Seg :=
  .cat (.wd (toWord ((len0 :: blkLens bs).length + 1))) (.cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4)
    (.cat (entSeg 6 len0) (blksF entSeg (6 + 5 + len0 / 8) bs)))))
def leftSegB (leafLs:List ℕ) (len0:ℕ) (bs:List (ℕ × List (ℕ × ℕ))):Seg :=
  .cat (.wd (toWord (8 * segLen false (pSegB leafLs len0 bs)))) (.cat (pSegB leafLs len0 bs) (trSegB len0 bs))
theorem segOut_leftSegB (W:ℕ→Word) (leafLs:List ℕ) (len0:ℕ) (bs:List (ℕ × List (ℕ × ℕ))) :
    segOut W false 0 (leftSegB leafLs len0 bs)=segOut W false 0 (leftSeg leafLs (len0 :: blkLens bs)):=by
  have hp : ∀ W,segOut W false 0 (pSegB leafLs len0 bs)=segOut W false 0 (pSeg6 leafLs (len0 :: blkLens bs)) :=
    fun W => by
      rw [pSegB,pSeg6,segOut,segOut,segOut_blksF W (shift_pieceSeg W leafLs),pSegs6_eq]
  have ht:segOut W false 0 (trSegB len0 bs)=segOut W false 0 (trSeg6 (len0 :: blkLens bs)):=by
    simp only [trSegB,trSeg6,segOut_cat,trSegs6_eq,segsF,segOut_blksF W (shift_entSeg W)]
  have hl:segLen false (pSegB leafLs len0 bs)=segLen false (pSeg6 leafLs (len0 :: blkLens bs)):=by
    rw [← segOut_length (fun _ => 0) false _ 0,← segOut_length (fun _ => 0) false _ 0,hp]
  rw [leftSegB,leftSeg,segOut_cat,segOut_cat,segOut_cat,segOut_cat,ht,hp,hl]
def leftPre (tB:ℕ):XIR := .blk [.const oR (toWord tB),.const (oBd 0) (toWord 0),.const oKF 0]
def leftOutIR (sg:Seg) (tB sB:ℕ):XIR :=
  .seq (leftPre tB) (.seq (segIR apC 0 sg) (outCpIR sB 597))
theorem leftOutIR_sem (I:Array Word) (s:St) (hM:Inv s.M) {sg:Seg} {lens leafLs:List ℕ} {tB sB:ℕ}
    (hX:okX sg=true) (hD:depthSeg sg≤9)
    (hsg : ∀ W,segOut W false 0 sg=segOut W false 0 (leftSeg leafLs lens))
    (hl : ∀ len∈lens,len % 8=0∧len < 2 ^ 32) (htr:regs≤tB) (htw:tB + (6 + lanesOf lens) < 2 ^ 40)
    (hsr:regs≤sB) (hsw:sB + 597 < 2 ^ 64) :
    (semXIR I (leftOutIR sg tB sB) s).o.toList =
      s.o.toList ++ signedWords (leftOf6 lens leafLs (rd s.M) tB sB) ∧
    (∀ x,regs≤x→ rd (semXIR I (leftOutIR sg tB sB) s).M x=rd s.M x) ∧
    Inv (semXIR I (leftOutIR sg tB sB) s).M:=by
  have hs:=hM.1
  simp only [regs] at hs
  have wpre:WF (leftPre tB):=by simp +decide [leftPre,WF,Prim.dst,oR,oBd,oKF]
  have r0:rd (semXIR I (leftPre tB) s).M oR=toWord tB∧rd (semXIR I (leftPre tB) s).M (oBd 0)=toWord 0 ∧
      rd (semXIR I (leftPre tB) s).M oKF=0∧(semXIR I (leftPre tB) s).o=s.o ∧
      ∀ x,regs≤x→ rd (semXIR I (leftPre tB) s).M x=rd s.M x:=by
    simp only [leftPre,semXIR,runPrims,List.foldl,Prim.run]
    refine ⟨?_,?_,?_,trivial,fun x hx => ?_⟩
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,oR,oBd,oKF]; omega))
        only [rd_set_self,rd_set_ne]
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,oR,oBd,oKF]; omega))
        only [rd_set_self,rd_set_ne]
    · simp (disch:=first | decide | (simp only [Array.size_setIfInBounds,oR,oBd,oKF]; omega))
        only [rd_set_self,rd_set_ne]
    · simp only [regs] at hx
      simp (disch:=first | decide | (simp only [oR,oBd,oKF]; omega)) only [rd_set_ne]
  obtain ⟨p0,b0,k0,o0,h0⟩:=r0
  have hc1:Ctx s.M tB false (semXIR I (leftPre tB) s) :=
    ⟨inv_sem I wpre hM,size_sem I _ s,h0,p0,by simp [k0]⟩
  have hd:depthSeg sg + 0≤9:=hD
  have e2:=segIR_sem I apC (hA_apC htr (by omega)) sg 0 0 _ (okSeg_of_okX _ hX) hd hc1 b0
  have hc2:=ctx_segIR I apC sg 0 hd hc1
  simp only [leftOutIR,semXIR_seq]
  generalize semXIR I (segIR apC 0 sg) (semXIR I (leftPre tB) s)=s2 at e2 hc2
  obtain ⟨c1,c2,c3⟩:=outCpIR_sem I s2 hc2.inv hsr hsw
  refine ⟨?_,fun x hx => (c2 x hx).trans (hc2.heap x hx),c3⟩
  have hsig:wsAt (rd s2.M) sB 597=wsAt (rd s.M) sB 597:=by
    simp only [wsAt]
    exact List.map_congr_left fun j _ => hc2.heap _ (by simp only [regs] at hsr ⊢; omega)
  have htr':readTrace6 lens (src s.M apC tB)=readTrace6 lens fun u => rd s.M (tB + u) :=
    readTrace6_congr lens fun v hv => src_apC s.M (by omega)
  rw [c1,e2,o0,hsig,hsg,segOut_leftSeg _ leafLs lens fun len h => (hl len h).1,htr']
  simp only [signedWords,leftOf6,sigWords_sigOf,List.append_assoc]
theorem cost_leftOutIR (sg:Seg) (tB sB t:ℕ) (hX:okX sg=true) :
    cost (leftOutIR sg tB sB) t=4795 + segCost sg:=by
  simp only [leftOutIR,leftPre,cost,cost_segIR_okX apC t _ 0 hX,
    cost_outCpIR sB 597 t (by norm_num),blkSteps,List.length_cons,List.length_nil]
  have h5:(if 0 + 1 + 1 + 1=0 then 1 else 2 * (0 + 1 + 1 + 1) - 1)=5:=rfl
  omega
end Lvm6.X
end
