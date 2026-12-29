import LogLoop
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxRecDepth 3000
set_option maxHeartbeats 600000
-- Aligned word slicing from LvmXRead2, recursion.fast 8dc3fb3, Apache 2.0.
theorem cr_pk_getD (l:List UInt8) (j:ℕ) :
    (packBytes l).getD j 0=if 8 * j < l.length then toWord (ofLE ((l.drop (8 * j)).take 8))
      else 0:=by
  by_cases h:8 * j < l.length
  · rw [ite_eq_left h,List.getD_eq_getElem _ _ (by rw [packBytes_length]; omega)]
    simp [packBytes]
  · rw [ite_eq_right h,List.getD_eq_default _ _ (by rw [packBytes_length]; omega)]
theorem cr_pk_drop8 (l:List UInt8) (a j:ℕ) :
    (packBytes (l.drop (8 * a))).getD j 0=(packBytes l).getD (a + j) 0:=by
  rw [cr_pk_getD,cr_pk_getD,List.length_drop,List.drop_drop]
  by_cases h:8 * (a + j) < l.length
  · rw [ite_eq_left (by omega),ite_eq_left h,show 8 * a + 8 * j=8 * (a + j) by ring]
  · rw [ite_eq_right (by omega),ite_eq_right h]
theorem cr_pk_take8 (l:List UInt8) {n j:ℕ} (hj:j < n) :
    (packBytes (l.take (8 * n))).getD j 0=(packBytes l).getD j 0:=by
  rw [cr_pk_getD,cr_pk_getD,List.length_take,List.drop_take,List.take_take]
  by_cases h:8 * j < l.length
  · rw [ite_eq_left (by omega),ite_eq_left h,Nat.min_eq_left (by omega)]
  · rw [ite_eq_right (by omega),ite_eq_right h]
theorem cr_pk_getD' (l:List UInt8) (j:ℕ) :
    (packBytes l).getD j 0=toWord (ofLE ((l.drop (8 * j)).take 8)):=by
  rw [cr_pk_getD]
  split
  · rfl
  · next h =>
    have h':l.length≤8 * j:=by omega
    rw [List.drop_eq_nil_of_le h']; rfl
theorem cr_pk_digest_eq4 (d:Digest):packBytes d.toList =
    [(packBytes d.toList).getD 0 0,(packBytes d.toList).getD 1 0,(packBytes d.toList).getD 2 0,
      (packBytes d.toList).getD 3 0]:=by
  have h:=packBytes_digest_length d
  match e:packBytes d.toList,h with
  | [a0,a1,a2,a3],_ => rfl
theorem parse_data {q:ByteArray} {z:Location} (hp:parse q=some z) :
    ofLE (q.data.toList.take 8)=z.header∧ok q:=by
  unfold parse at hp
  dsimp only at hp
  split at hp
  · rename_i hh
    rw [← Option.some.inj hp]
    exact hh.2
  · contradiction
theorem parse_size {q:ByteArray} {z:Location} (hp:parse q=some z) :
    73≤q.size:=by
  rcases (parse_data hp).2 with ⟨h,_⟩|⟨h,_⟩ <;> omega
theorem parent_valid {z:Location} (hv:z.Valid) (hd:0 < z.depth):z.parent.Valid:=by
  refine ⟨hv.1,le_trans (Nat.sub_le _ _) hv.2.1,?_⟩
  change z.pos / 2 < 2^(z.depth-1)
  have hw:=hv.2.2
  rwa [Nat.div_lt_iff_lt_mul (by decide:0 < 2),← pow_succ,Nat.sub_add_cancel hd]
end ProjectedRow.LogTree.Depth
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
structure Zone where
  level:Nat
  depth:Nat
  form:Fin 3
  valid:Location.Valid ⟨level,depth,0⟩
namespace Zone
variable (u:Zone)
def point (i:Nat):Location:=⟨u.level,u.depth,i⟩
def tag:=(u.point 0).header
def n:ℕ:=if u.form=0 then 73 else if u.form=1 then 225 else 289
def tail:UInt8:=if u.form=0 then 0x45 else 0x44
def width:=labelWidth (u.point 0)
def addr (q:ByteArray):=((packBytes q.data.toList).getD 0 0 - toWord u.tag).toNat
def check (q:ByteArray) :=
  if q.size=u.n∧(packBytes q.data.toList).getD (u.n/8) 0=toWord u.tail.toNat ∧
      u.addr q < 2^u.depth then some (u.point (u.addr q)) else none
theorem valid_point {i:Nat} (h:i < 2^u.depth):(u.point i).Valid :=
  ⟨u.valid.1,u.valid.2.1,h⟩
theorem tag_point (i:Nat):(u.point i).header=u.tag + i:=by
  simp [tag,point,Location.header,Location.height]
  rfl
theorem length:9≤u.n∧u.n=8*(u.n/8)+1∧u.n < 2^10:=by
  unfold n
  split_ifs <;> decide
theorem width_le:u.width≤256:=by
  have h:u.depth≤22:=(bounded u.valid).1
  change Lvm6.ProjectedParser.widthAt (u.point 0).stage u.depth≤256
  generalize (u.point 0).stage=a
  generalize u.depth=d at *
  cases a <;> interval_cases d <;> decide
theorem check_tail {q:ByteArray} (h:q.size=u.n) :
    (packBytes q.data.toList).getD (u.n/8) 0=toWord u.tail.toNat ↔
      q.data.toList.getLast? = some u.tail:=by
  let l:=q.data.toList
  let i:=8 * (u.n/8)
  have e:l.length=i+1:=(cr_size_toList q).trans (h.trans u.length.2.1)
  have hi:i < l.length:=by omega
  have hd:l.drop i=[l[i]]:=by
    rw [List.drop_eq_getElem_cons hi,List.drop_eq_nil_of_le e.le]
  change (packBytes l).getD (u.n/8) 0=_↔l.getLast? = _
  rw [cr_pk_getD',hd,List.getLast?_eq_getElem?,e,Nat.add_sub_cancel,List.getElem?_eq_getElem hi,
    Option.some.injEq]
  simp only [List.take_succ_cons,List.take_nil,ofLE_cons,show ofLE []=0 by rfl,
    Nat.mul_zero,Nat.add_zero]
  rw [← BitVec.toNat_inj,toNat_toWord ((l[i]).toNat_lt.trans (by decide)),
    toNat_toWord (u.tail.toNat_lt.trans (by decide)),UInt8.toNat_inj]
theorem header_of_word (q:ByteArray) :
    (packBytes q.data.toList).getD 0 0=toWord (ofLE (q.data.toList.take 8)):=by
  rw [cr_pk_getD',Nat.mul_zero,List.drop_zero]
theorem decode_addr {q:ByteArray} (h:u.addr q < 2^u.depth) :
    ofLE (q.data.toList.take 8)=(u.point (u.addr q)).header:=by
  have hv:=(u.point _).unpack_header (u.valid_point h)
  have hw:ofLE (q.data.toList.take 8) < 2^64 :=
    (ofLE_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp):_≤256^8)
  have e:toWord (u.addr q)=(packBytes q.data.toList).getD 0 0 - toWord u.tag:=by
    rw [← BitVec.toNat_inj,toNat_toWord (by unfold addr;exact BitVec.isLt _)]
    rfl
  rw [← toNat_toWord hw,← toNat_toWord hv.1,tag_point,← toWord_add,e,header_of_word]
  congr 1
  rw [BitVec.add_comm,BitVec.sub_add_cancel]
theorem parse_complete {q:ByteArray} {z:Location} (hv:z.Valid)
    (hh:ofLE (q.data.toList.take 8)=z.header) (hs:ok q):parse q=some z:=by
  unfold parse
  dsimp only
  rw [hh,(z.unpack_header hv).2,ite_eq_left ⟨hv,rfl,hs⟩]
theorem encode_addr {q:ByteArray} {i:Nat} (hi:i < 2^u.depth)
    (hh:ofLE (q.data.toList.take 8)=(u.point i).header):u.addr q=i:=by
  have hv:=(bounded (u.valid_point hi)).2
  rw [addr,header_of_word,hh,tag_point,← toWord_add,BitVec.add_comm,BitVec.add_sub_cancel]
  exact toNat_toWord (hv.trans (by decide:2^22 < 2^64))
theorem selected {α:Type} {P:Prop} [Decidable P] {a b:α} :
    (if P then some a else none)=some b↔P∧a=b:=by
  by_cases h:P <;> simp [h]
theorem check_spec {q:ByteArray} {z:Location} :
    u.check q=some z ↔
      (q.size=u.n∧(packBytes q.data.toList).getD (u.n/8) 0=toWord u.tail.toNat ∧
        u.addr q < 2^u.depth)∧u.point (u.addr q)=z:=by
  exact selected (P:=q.size=u.n∧(packBytes q.data.toList).getD (u.n/8) 0 =
      toWord u.tail.toNat∧u.addr q < 2^u.depth) (a:=u.point (u.addr q))
attribute [local irreducible] check addr packBytes toWord parse
theorem tag_format {q:ByteArray} (hn:q.size=u.n) (ht:q.data.toList.getLast? = some u.tail) :
    ok q:=by
  unfold n at hn
  unfold tail at ht
  unfold ok
  split at hn
  · exact Or.inr ⟨hn,by simpa [*] using ht⟩
  · rename_i h
    exact Or.inl ⟨by split at hn <;> omega,by simpa [h] using ht⟩
theorem checked_fwd {q:ByteArray} {z:Location} (h:u.check q=some z) :
    parse q=some z∧z.level=u.level∧z.depth=u.depth∧q.size=u.n:=by
  have hc:=u.check_spec.mp h
  have he:=u.decode_addr hc.1.2.2
  have hd:=(u.check_tail hc.1.1).mp hc.1.2.1
  have hp:=parse_complete (q:=q) (z:=u.point (u.addr q)) (u.valid_point hc.1.2.2)
    he (u.tag_format hc.1.1 hd)
  exact ⟨hp.trans (congrArg some hc.2),congrArg Location.level hc.2.symm,
    congrArg Location.depth hc.2.symm,hc.1.1⟩
theorem checked_bwd {q:ByteArray} {z:Location} (hp:parse q=some z)
    (hl:z.level=u.level) (hd:z.depth=u.depth) (hn:q.size=u.n):u.check q=some z:=by
  have hz:u.point z.pos=z:=by
    cases z
    exact congr (congr (congrArg Location.mk hl.symm) hd.symm) rfl
  have hp':parse q=some (u.point z.pos):=hp.trans (congrArg some hz.symm)
  have hi:z.pos < 2^u.depth:=(parsed hp').2.2
  have hh:=parse_data hp'
  have ha:=u.encode_addr hi hh.1
  have ht:q.data.toList.getLast? = some u.tail:=by
    unfold n at hn
    unfold tail
    rcases hh.2 with ⟨he,ht⟩|⟨he,ht⟩ <;> split_ifs at hn ⊢ <;> first | exact ht | omega
  apply u.check_spec.mpr
  exact ⟨⟨hn,(u.check_tail hn).mpr ht,ha.symm ▸ hi⟩,(congrArg u.point ha).trans hz⟩
theorem checked {q:ByteArray} {z:Location} :
    u.check q=some z↔parse q=some z∧z.level=u.level∧z.depth=u.depth∧q.size=u.n :=
  ⟨u.checked_fwd,fun h => u.checked_bwd h.1 h.2.1 h.2.2.1 h.2.2.2⟩
end Zone
end ProjectedRow.LogTree.Depth
