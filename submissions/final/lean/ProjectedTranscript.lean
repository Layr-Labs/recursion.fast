import Lvm6XDom
import BipartiteMerkle
import FullMerkleLog
import RecursionFast.Library.Words
namespace ProjectedTranscript
open RecursionFast Lvm.FS
open scoped NNReal
inductive Counter where
  | nonce | field | index | invalid
  deriving DecidableEq
def counter (x:ℕ):Counter :=
  if x < 2^32 then .nonce
  else if 2^62≤x∧x < 2^62 + 2^32 then .field
  else if 2^63≤x∧x < 2^63 + 2^32 then .index
  else .invalid
inductive Role where
  | coin (c:Counter)
  | setup | leaf | node | seed | front
  | p17 | terminal | chain | other
  deriving DecidableEq
def p17Len (n:ℕ):Prop:=n=64∨n=216∨n=256∨n=512
def pqLen (n:ℕ):Prop:=n=69∨n=365∨n=373
instance (n:ℕ):Decidable (p17Len n):=by unfold p17Len; infer_instance
instance (n:ℕ):Decidable (pqLen n):=by unfold pqLen; infer_instance
def wordAt (q:ByteArray) (i:ℕ):ℕ :=
  ofLE (((qb q).drop i).take 8)
def select (q:ByteArray):Role :=
  if q.size % 8=1 then
    let tag:=(qb q).getLast?
    if q.size=41∧tag=some 0x41 then .coin (counter (wordAt q 32))
    else if q.size=17∧tag=some 0x43 then .setup
    else if (q.size=225∨q.size=289)∧tag=some 0x44 then .leaf
    else if q.size=73∧tag=some 0x45 then .node
    else if 81≤q.size∧tag=some 0x46 then .seed
    else if q.size=6273∧tag=some 0x47 then .front
    else .other
  else if p17Len q.size then .p17
  else if pqLen q.size then .terminal
  else if q.size % 8=0∧32≤q.size∧q.size≤queryCap then .chain
  else .other
theorem select_p17 {q:ByteArray} (h:p17Len q.size):select q = .p17:=by
  have hr:q.size % 8≠1:=by unfold p17Len at h; omega
  simp only [select,ite_eq_right hr,ite_eq_left h]
theorem select_pq {q:ByteArray} (h:pqLen q.size):select q = .terminal:=by
  have hr:q.size % 8≠1:=by unfold pqLen at h; omega
  have hn : ¬p17Len q.size:=by unfold p17Len; unfold pqLen at h; omega
  simp only [select,ite_eq_right hr,ite_eq_right hn,ite_eq_left h]
theorem select_chain {q:ByteArray} (h:q.size % 8=0) (h₀:32≤q.size)
    (h₁:q.size≤queryCap) (hn : ¬p17Len q.size):select q = .chain:=by
  have hr : ¬pqLen q.size:=by unfold pqLen; omega
  simp [select,h,hn,hr,h₀,h₁]
private theorem dg_head (d:Digest) (r:Bytes):dg (d.toList ++ r)=d:=by
  unfold dg; ext i hi
  simp only [Vector.getElem_ofFn,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]; simp [hi]
theorem win_at (d:Digest) (l r:Bytes) {n:ℕ} (hl:l.length=n) :
    win (toQ (l ++ d.toList ++ r)) n=d:=by
  rw [win,qb_toQ,List.append_assoc,List.drop_left' hl,dg_head]
theorem word_at (w:ℕ) (l r:Bytes) {n:ℕ} (hl:l.length=n) (hw:w < 2^64) :
    wordAt (toQ (l ++ enc64 w ++ r)) n=w:=by
  rw [wordAt,qb_toQ,List.append_assoc,List.drop_left' hl,
    List.take_left' (enc64_length w),ofLE_enc64,Nat.mod_eq_of_lt hw]
def coinKey (d:Digest) (i:ℕ):ByteArray:=toQ (d.toList ++ enc64 i ++ [0x41])
@[simp] theorem coin_size (d:Digest) (i:ℕ):(coinKey d i).size=41:=by
  simp [coinKey]
@[simp] theorem coin_parent (d:Digest) (i:ℕ):win (coinKey d i) 0=d:=by
  simp [coinKey,win,List.append_assoc,dg_head]
theorem coin_counter (d:Digest) {i:ℕ} (hi:i < 2^64):wordAt (coinKey d i) 32=i :=
  word_at i d.toList [0x41] (by simp) hi
theorem select_coin (d:Digest) {i:ℕ} (hi:i < 2^64) :
    select (coinKey d i) = .coin (counter i):=by
  have ht:(qb (coinKey d i)).getLast? = some 0x41:=by simp [coinKey]
  simp [select,ht,coin_counter d hi]
theorem select_nonce (d:Digest) {i:ℕ} (hi:i < 2^32) :
    select (coinKey d i) = .coin .nonce:=by
  rw [select_coin d (by omega),counter,ite_eq_left hi]
theorem select_field (d:Digest) {i:ℕ} (hi:i < 2^32) :
    select (coinKey d (2^62+i)) = .coin .field:=by
  rw [select_coin d (by omega),counter,ite_eq_right (by omega),ite_eq_left (by omega)]
theorem select_index (d:Digest) {i:ℕ} (hi:i < 2^32) :
    select (coinKey d (2^63+i)) = .coin .index:=by
  rw [select_coin d (by omega),counter,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
theorem coin_inj {d d':Digest} {i i':ℕ} (hi:i < 2^64) (hi':i' < 2^64)
    (h:coinKey d i=coinKey d' i'):d=d'∧i=i':=by
  exact ⟨by simpa using congrArg (fun q => win q 0) h,
         by rw [← coin_counter d hi,← coin_counter d' hi',h]⟩
def frontKey (d:Digest) (front:Bytes):ByteArray:=toQ (d.toList ++ front ++ [0x47])
theorem select_front (d:Digest) {front:Bytes} (hf:front.length=780*8) :
    select (frontKey d front) = .front∧win (frontKey d front) 0=d:=by
  simp [select,frontKey,hf,win,List.append_assoc,dg_head]
theorem select_setup (x y:ℕ) :
    select (toQ (enc64 x ++ enc64 y ++ [0x43])) = .setup:=by
  simp [select]
theorem select_leaf {body:Bytes} (h:body.length=224∨body.length=288) :
    select (toQ (body ++ [0x44])) = .leaf:=by
  rcases h with h|h <;> simp [select,h]
theorem select_node {body:Bytes} (h:body.length=72) :
    select (toQ (body ++ [0x45])) = .node:=by
  simp [select,h]
def header (lo hi tag bytes:ℕ):Bytes :=
  enc64 0x7657000000000002 ++ enc64 0x39000019 ++ enc64 lo ++ enc64 hi ++
    enc64 tag ++ enc64 bytes
@[simp] theorem header_length (lo hi tag bytes:ℕ) :
    (header lo hi tag bytes).length=48:=by simp [header]
def pad (b:Bytes):Bytes :=
  b ++ List.replicate (8*((b.length + 7)/8)-b.length) 0
theorem pad_len (b:Bytes):(pad b).length=8*((b.length+7)/8):=by
  simp only [pad,List.length_append,List.length_replicate]; omega
def seedKey (lo hi tag:ℕ) (d:Digest) (data:Bytes):ByteArray :=
  toQ (header lo hi tag data.length ++ d.toList ++ (pad data ++ [0x46]))
@[simp] theorem seed_size (lo hi tag:ℕ) (d:Digest) (data:Bytes) :
    (seedKey lo hi tag d data).size=81 + 8*((data.length+7)/8):=by
  simp only [seedKey,size_toQ,List.length_append,header_length,Vector.length_toList,pad_len,
    List.length_cons,List.length_nil]; omega
@[simp] theorem seed_parent (lo hi tag:ℕ) (d:Digest) (data:Bytes) :
    win (seedKey lo hi tag d data) 48=d:=win_at d _ _ (header_length ..)
theorem select_seed (lo hi tag:ℕ) (d:Digest) (data:Bytes) :
    select (seedKey lo hi tag d data) = .seed:=by
  have ht:(qb (seedKey lo hi tag d data)).getLast? = some 0x46:=by
    simp [seedKey,← List.append_assoc]
  have hm:(seedKey lo hi tag d data).size % 8=1:=by rw [seed_size]; omega
  simp only [select,ite_eq_left hm,ht]
  simp
theorem seed_label (lo hi:ℕ) {tag:ℕ} (ht:tag < 2^64) (d:Digest) (data:Bytes) :
    wordAt (seedKey lo hi tag d data) 32=tag:=by
  unfold seedKey header
  rw [List.append_assoc _ (enc64 data.length) d.toList,List.append_assoc _ _ (pad data ++ _)]
  apply word_at _ _ _ _ ht
  simp
theorem seed_exact_length (lo hi tag:ℕ) (d:Digest) {data:Bytes} (h:data.length < 2^64) :
    wordAt (seedKey lo hi tag d data) 40=data.length:=by
  unfold seedKey header
  rw [List.append_assoc _ d.toList _]
  apply word_at _ _ _ _ h
  simp
theorem seed_payload (lo hi tag:ℕ) (d:Digest) {data:Bytes} (h:data.length < 2^64) :
    ((qb (seedKey lo hi tag d data)).drop 80).take
      (wordAt (seedKey lo hi tag d data) 40)=data:=by
  rw [seed_exact_length _ _ _ _ h]
  unfold seedKey
  rw [qb_toQ,List.drop_left' (by simp:(header lo hi tag data.length ++ d.toList).length=80)]
  rw [pad,List.append_assoc,List.take_left]
theorem seed_unique {lo hi lo' hi' tag tag':ℕ} {d d':Digest} {data data':Bytes}
    (ht:tag < 2^64) (ht':tag' < 2^64)
    (h:data.length < 2^64) (h':data'.length < 2^64)
    (he:seedKey lo hi tag d data=seedKey lo' hi' tag' d' data') :
    tag=tag'∧d=d'∧data=data':=by
  refine ⟨?_,by simpa using congrArg (fun q => win q 48) he,?_⟩
  · rw [← seed_label lo hi ht d data,← seed_label lo' hi' ht' d' data',he]
  · exact (seed_payload lo hi tag d h).symm.trans (by rw [he,seed_payload _ _ _ _ h'])
def rustKey (d:Digest) (payload:Bytes):ByteArray:=toQ (d.toList ++ payload)
def pqDomain:Bytes:=[0x70,0x71,0x2d,0x6f,0x6f,0x64,0x73,0x31]
@[simp] theorem rust_size (d:Digest) (p:Bytes):(rustKey d p).size=32+p.length:=by
  simp [rustKey]
@[simp] theorem rust_parent (d:Digest) (p:Bytes):win (rustKey d p) 0=d:=by
  simp [rustKey,win,dg_head]
theorem rust_roles (d:Digest) {p:Bytes}
    (h:p.length=40∨p.length=8∨p.length=0∨p.length=1280∨p.length=48) :
    select (rustKey d p) = .chain:=by
  apply select_chain <;> rw [rust_size] <;> first | omega | unfold queryCap; omega | unfold p17Len; omega
theorem terminal_requests (d r:Digest) {samples:Bytes} (h:samples.length=80*16) :
    select (rustKey d (pqDomain ++ r.toList)) = .chain ∧
    select (rustKey d (enc64 0)) = .chain ∧
    select (rustKey d []) = .chain ∧
    select (rustKey d samples) = .chain:=by
  refine ⟨rust_roles _ (.inl ?_),rust_roles _ (.inr (.inl (enc64_length _))),
    rust_roles _ (.inr (.inr (.inl rfl))),rust_roles _ (.inr (.inr (.inr (.inl h))))⟩
  simp [pqDomain]
theorem terminal_window (d r:Digest):win (rustKey d (pqDomain ++ r.toList)) 40=r:=by
  simpa [rustKey,List.append_assoc] using
    (win_at r (d.toList ++ pqDomain) [] (n:=40) (by simp [pqDomain]))
theorem outer_window (d r:Digest) {scalar:Bytes} (h:scalar.length=16) :
    win (rustKey d (scalar ++ r.toList)) 48=r:=by
  simpa [rustKey,List.append_assoc] using
    (win_at r (d.toList ++ scalar) [] (n:=48) (by simp [h]))
theorem middle_window (lo hi tag:ℕ) (d r:Digest) :
    win (seedKey lo hi tag d r.toList) 80=r:=by
  simpa [seedKey,pad,List.append_assoc] using
    (win_at r (header lo hi tag 32 ++ d.toList) [0x46] (n:=80) (by simp))
open Lvm.Bip (qTag qTagLen IsRootQ BadRootCap)
theorem class_auth (q:ByteArray) :
    (qTag q=0↔select q = .p17)∧(qTag q=1↔select q = .terminal):=by
  by_cases hp:p17Len q.size
  · rw [select_p17 hp]
    unfold p17Len at hp
    simp [qTag,qTagLen,hp]
  by_cases ht:pqLen q.size
  · rw [select_pq ht]
    unfold pqLen at ht
    unfold p17Len at hp
    simp [qTag,qTagLen,hp,ht]
  have h3:qTag q=3:=by
    unfold pqLen at ht
    unfold p17Len at hp
    simp [qTag,qTagLen,hp,ht]
  rw [h3]
  simp only [select,ite_eq_right hp,ite_eq_right ht]
  split_ifs <;> simp
theorem suffixed_class {q:ByteArray} (h:q.size % 8=1):qTag q=3:=by
  unfold qTag qTagLen
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
theorem terminal_root_class {q:ByteArray} (h:IsRootQ q):select q = .terminal:=by
  obtain ⟨b,t,j,bw,hm⟩:=h
  exact (class_auth q).2.mp (Lvm.Bip.mchgMeta_qTag hm)
def label (layer round kind:ℕ):ℕ :=
  0x7072730000000000 + layer*65536 + round*256 + kind
def tickets:List (ℕ × ℕ) :=
  [(label 0 0 6,0),
   (label 0 0 1,154),(label 0 0 2,0),(label 0 0 3,0),(label 0 1 2,0),(label 0 1 3,0),
   (label 0 2 1,84),(label 0 2 2,0),(label 0 2 3,0),(label 0 3 2,0),(label 0 3 3,0),
   (label 1 0 7,32),(label 0 0 4,5),(label 0 0 5,0),
   (label 1 0 1,74),(label 1 0 2,0),(label 1 0 3,0),(label 1 1 2,0),(label 1 1 3,0),
   (label 1 2 1,64),(label 1 2 2,0),(label 1 2 3,0),(label 1 3 2,0),(label 1 3 3,0),
   (label 1 0 4,3),(label 1 0 5,0)]
theorem ticket_spec :
    tickets.length=26∧(tickets.map Prod.fst).Nodup ∧
    (tickets.map Prod.snd).sum=416 ∧
    1 + 2 * tickets.length + (tickets.map Prod.snd).sum=469 ∧
    tickets.all (fun e => decide (e.1 < 2^64∧e.2 < 2^32))=true:=by
  decide +kernel
theorem unique_ticket {i j:ℕ} (hi:i < tickets.length) (hj:j < tickets.length)
    {lo lo' u u':ℕ} {d d':Digest} {p p':Bytes} (hp:p.length < 2^64)
    (hp':p'.length < 2^64)
    (he:seedKey lo u tickets[i].1 d p=seedKey lo' u' tickets[j].1 d' p') :
    i=j∧d=d'∧p=p':=by
  have ht (n:ℕ) (hn:n < tickets.length):tickets[n].1 < 2^64 :=
    (of_decide_eq_true (List.all_eq_true.mp ticket_spec.2.2.2.2 _ (List.getElem_mem hn))).1
  obtain ⟨hij,hd,hp₀⟩:=seed_unique (ht i hi) (ht j hj) hp hp' he
  refine ⟨?_,hd,hp₀⟩
  have hi':i < (tickets.map Prod.fst).length:=by simpa using hi
  have hj':j < (tickets.map Prod.fst).length:=by simpa using hj
  exact (ticket_spec.2.1.getElem_inj_iff (hi:=hi') (hj:=hj')).mp (by simpa only [List.getElem_map] using hij)
def offsets (n:ℕ):List ℕ:=if n=40 then [8] else Lvm6.offsF n
theorem offsets_bound (n:ℕ):(offsets n).length≤32:=by
  unfold offsets; split
  · decide
  · exact Lvm6.offsF_le n
theorem old_offsets {o n:ℕ} (h:o∈Lvm6.offsF n):o∈offsets n:=by
  by_cases he:n=40
  · subst n; simp [Lvm6.offsF] at h
  · rwa [offsets,ite_eq_right he]
theorem terminal_cap (d r:Digest):r∈capsF offsets (rustKey d (pqDomain ++ r.toList)):=by
  refine mem_capsF.mpr ⟨8,?_,(terminal_window d r).symm⟩
  simp [pqDomain,offsets]
def projRoot (q:ByteArray):Prop :=
  q.size=73∧(qb q).getLast? = some 0x45 ∧
    (wordAt q 0=0x6e6f646500000000∨wordAt q 0=0x6e6f646520000000)
instance (q:ByteArray):Decidable (projRoot q):=by unfold projRoot; infer_instance
def rootKey (l:ℕ) (a b:Digest):ByteArray :=
  toQ (enc64 (0x6e6f646500000000 + l*2^29) ++ a.toList ++ b.toList ++ [0x45])
theorem root_key {l:ℕ} (hl:l=0∨l=1) (a b:Digest):projRoot (rootKey l a b):=by
  have hw:wordAt (rootKey l a b) 0=0x6e6f646500000000+l*2^29:=by
    simpa only [rootKey,List.append_assoc,List.nil_append] using
      (word_at (0x6e6f646500000000+l*2^29) [] (a.toList ++ (b.toList ++ [0x45]))
        (n:=0) rfl (by omega))
  refine ⟨by simp [rootKey],by simp [rootKey],?_⟩
  rw [hw]; omega
def baseTargets (q:ByteArray):Finset Digest :=
  {win q 0,win q (if q.size=64 then 32 else if select q = .seed then 48 else 0)}
theorem card_base (q:ByteArray):(baseTargets q).card≤2 :=
  (Finset.card_insert_le _ _).trans (by simp)
theorem base_start (q:ByteArray):win q 0∈baseTargets q:=Finset.mem_insert_self ..
theorem mem_target {d:Digest} {q:ByteArray} (h:InTgt d q):d∈baseTargets q:=by
  rcases h with ⟨_,_,rfl⟩ | ⟨h,rfl⟩
  · exact base_start _
  · simp [baseTargets,h]
theorem seed_target (lo hi tag:ℕ) (d:Digest) (data:Bytes) :
    d∈baseTargets (seedKey lo hi tag d data):=by
  have hn:(seedKey lo hi tag d data).size≠64:=by rw [seed_size]; omega
  simp only [baseTargets,ite_eq_right hn,select_seed]
  simp
def rootSlot (q:ByteArray):Digest:=win q (if q.size=80 then 48 else 80)
theorem outer_slot (d r:Digest) {p:Bytes} (hp:p.length=16) :
    rootSlot (rustKey d (p ++ r.toList))=r:=by
  have h:(rustKey d (p ++ r.toList)).size=80:=by simp [hp]
  rw [rootSlot,ite_eq_left h,outer_window d r hp]
theorem middle_slot (lo hi:ℕ) (d r:Digest) :
    rootSlot (seedKey lo hi (label 1 0 7) d r.toList)=r:=by
  have h:(seedKey lo hi (label 1 0 7) d r.toList).size≠80:=by rw [seed_size]; omega
  rw [rootSlot,ite_eq_right h,middle_window]
open Classical in
noncomputable def fee (q:ByteArray):ℕ :=
  if q.size=64∨IsRootQ q then 32 else if projRoot q then 1 else 0
open Classical in
noncomputable def refs (q earlier:ByteArray):Finset Digest :=
  baseTargets earlier ∪
    (if q.size=64∨IsRootQ q then capsF offsets earlier
     else if projRoot q then {rootSlot earlier} else ∅)
theorem root_other {q:ByteArray} (h:projRoot q) : ¬ (q.size=64∨IsRootQ q):=by
  rintro (h64|hr)
  · have:=h.1; omega
  · have hc:=(class_auth q).2.mpr (terminal_root_class hr)
    rw [suffixed_class (by rw [h.1])] at hc
    contradiction
theorem card_refs (q earlier:ByteArray):(refs q earlier).card≤2 + fee q:=by
  classical
  unfold refs fee
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add (card_base _) ?_)
  split_ifs
  · exact card_capsF_le offsets_bound earlier
  · simp
  · simp
theorem mem_base (q:ByteArray) {v:Digest} {p:ByteArray} (h:v∈baseTargets p) :
    v∈refs q p:=Finset.mem_union_left _ h
theorem mem_auth {q p:ByteArray} {a:Digest} (h:q.size=64∨IsRootQ q)
    (ha:a∈capsF offsets p):a∈refs q p:=by
  classical
  apply Finset.mem_union_right
  rwa [ite_eq_left h]
theorem mem_projected {q:ByteArray} (p:ByteArray) (h:projRoot q) :
    rootSlot p∈refs q p:=by
  classical
  apply Finset.mem_union_right
  simp only [ite_eq_right (root_other h),ite_eq_left h,Finset.mem_singleton]
def Hit (L:Log):Prop :=
  ∃ i j:ℕ,∃ (hij:i≤j) (hj:j < L.length),
    L[j].2∈refs L[j].1 (L[i]'(by omega)).1
def Bad (L:Log):Prop :=
  ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup∨Hit L
theorem clean_nil : ¬Bad []:=by
  simp [Bad,Hit]
theorem clean_prefix {L tail:Log} (h : ¬Bad (L ++ tail)) : ¬Bad L:=by
  rintro (h1|h2|⟨i,j,hij,hj,hm⟩)
  · exact h (.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (.inr (.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (.inr (.inr ⟨i,j,hij,by rw [List.length_append]; omega,?_⟩))
    rwa [List.getElem_append_left hj,List.getElem_append_left (by omega)]
theorem clean_full {L:Log} (h : ¬Bad L) : ¬FullBad L:=by
  rintro (h1|h2|⟨i,j,hij,hj,hm⟩)
  · exact h (.inl h1)
  · exact h (.inr (.inl h2))
  · exact h (.inr (.inr ⟨i,j,hij,hj,mem_base _ (mem_target hm)⟩))
theorem clean_caps {L:Log} (h : ¬Bad L) : ¬CapHit offsets L:=by
  rintro ⟨i,j,hij,hj,h64,o,ho,he⟩
  exact h (.inr (.inr ⟨i,j,hij,hj,mem_auth (.inl h64) (mem_capsF.mpr ⟨o,ho,he⟩)⟩))
theorem clean_terminal_caps {L:Log} (h : ¬Bad L) : ¬BadRootCap offsets L:=by
  rintro ⟨i,j,hij,hj,hr,o,ho,he⟩
  exact h (.inr (.inr ⟨i,j,hij,hj,mem_auth (.inr hr) (mem_capsF.mpr ⟨o,ho,he⟩)⟩))
theorem earlier {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    (hm:L[j].2∈refs L[j].1 L[i].1):j < i:=by
  by_contra! hle
  exact h (.inr (.inr ⟨i,j,hle,hj,hm⟩))
theorem unique_answer {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    (he:L[i].2=L[j].2):i=j:=by
  have hn:(L.map Prod.snd).Nodup:=by by_contra hn; exact h (.inr (.inl hn))
  exact (hn.getElem_inj_iff (hi:=by simpa using hi) (hj:=by simpa using hj)).mp
    (by simpa only [List.getElem_map] using he)
theorem find_predecessor {L:Log} {i:ℕ} (h : ¬Bad L) (hi:i < L.length)
    {d:Digest} (hm:d∈baseTargets L[i].1) (hp:d∈L.map Prod.snd) :
    ∃! j:Fin L.length,j.val < i∧L[j.val].2=d:=by
  obtain ⟨j,hj,hj'⟩:=List.getElem_of_mem hp
  have hjL:j < L.length:=by simpa using hj
  rw [List.getElem_map] at hj'
  refine ⟨⟨j,hjL⟩,⟨earlier h hi hjL (mem_base _ ?_),hj'⟩,?_⟩
  · rw [hj']; exact hm
  · intro k hk
    exact Fin.ext (unique_answer h k.isLt hjL (hk.2.trans hj'.symm))
theorem seed_before {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    {lo hi' tag:ℕ} {data:Bytes} (he:L[i].1=seedKey lo hi' tag L[j].2 data):j < i:=by
  apply earlier h hi hj
  rw [he]
  exact mem_base _ (seed_target ..)
theorem coin_before {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    {c:ℕ} (he:L[i].1=coinKey L[j].2 c):j < i:=by
  apply earlier h hi hj
  rw [he]
  apply mem_base
  simpa using base_start (coinKey L[j].2 c)
theorem rust_before {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    {p:Bytes} (he:L[i].1=rustKey L[j].2 p):j < i:=by
  apply earlier h hi hj
  rw [he]
  apply mem_base
  simpa using base_start (rustKey L[j].2 p)
theorem terminal_root_before {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    (hr:IsRootQ L[j].1) {d:Digest} (he:L[i].1=rustKey d (pqDomain ++ L[j].2.toList)) :
    j < i:=by
  apply earlier h hi hj
  rw [he]
  exact mem_auth (.inr hr) (terminal_cap ..)
theorem projected_root_before {L:Log} {i j:ℕ} (h : ¬Bad L) (hi:i < L.length) (hj:j < L.length)
    (hr:projRoot L[j].1) (he:rootSlot L[i].1=L[j].2):j < i:=by
  apply earlier h hi hj
  rw [← he]
  exact mem_projected _ hr
noncomputable def exceptions (L:Log) (q:ByteArray):Finset Digest :=
  (L.map Prod.snd).toFinset∪(q :: L.map Prod.fst).toFinset.biUnion (refs q)
theorem card_exceptions (L:Log) (q:ByteArray) :
    (exceptions L q).card≤L.length + (L.length+1)*(2+fee q):=by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (List.toFinset_card_le _).trans (by simp)
  · exact (Finset.card_biUnion_le_card_mul _ _ _ fun p _ => card_refs q p).trans
      (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (by simp)))
theorem bad_snoc {L:Log} {q:ByteArray} {a:Digest} (h : ¬Bad L) (hq:q∉L.map Prod.fst) :
    Bad (L ++ [(q,a)])→a∈exceptions L q:=by
  have hn1:(L.map Prod.fst).Nodup:=by by_contra hn; exact h (.inl hn)
  have hn2:(L.map Prod.snd).Nodup:=by by_contra hn; exact h (.inr (.inl hn))
  rintro (h1|h2|⟨i,j,hij,hj,hm⟩)
  · exfalso
    apply h1
    rw [List.map_append,List.nodup_append]
    refine ⟨hn1,by simp,?_⟩
    intro x hx y hy hxy
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
    subst hy; subst hxy
    exact hq hx
  · apply Finset.mem_union_left
    by_contra ha
    apply h2
    rw [List.map_append,List.nodup_append]
    refine ⟨hn2,by simp,?_⟩
    intro x hx y hy hxy
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
    subst hy; subst hxy
    exact ha (List.mem_toFinset.mpr hx)
  · have hlen:(L ++ [(q,a)]).length=L.length+1:=by simp
    by_cases hj₀:j < L.length
    · exfalso
      refine h (.inr (.inr ⟨i,j,hij,hj₀,?_⟩))
      rwa [List.getElem_append_left hj₀,List.getElem_append_left (by omega)] at hm
    have he:j=L.length:=by omega
    subst j
    rw [List.getElem_concat_length rfl] at hm
    apply Finset.mem_union_right
    by_cases hi₀:i < L.length
    · rw [List.getElem_append_left hi₀] at hm
      exact Finset.mem_biUnion.mpr ⟨L[i].1,List.mem_toFinset.mpr
        (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.getElem_mem hi₀))),hm⟩
    · have hei:i=L.length:=by omega
      subst i
      rw [List.getElem_concat_length rfl] at hm
      exact Finset.mem_biUnion.mpr ⟨q,by simp,hm⟩
open Classical in
noncomputable def badAnswers (L:Log) (q:ByteArray):Finset Digest :=
  Finset.univ.filter fun a => Bad (L ++ [(q,a)])
set_option linter.constructorNameAsVariable false in
theorem bad_step {L:Log} {q:ByteArray} (h : ¬Bad L) (hq:q∉L.map Prod.fst)
    (hl:L.length < logCap):(badAnswers L q).card≤(3+fee q)*2^120:=by
  have hs:badAnswers L q ⊆ exceptions L q:=by
    intro a ha
    simp only [badAnswers,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    exact bad_snoc h hq ha
  refine (Finset.card_le_card hs).trans ((card_exceptions L q).trans ?_)
  unfold logCap at hl
  calc
    _≤2^120 + 2^120*(2+fee q) :=
      Nat.add_le_add hl.le (Nat.mul_le_mul_right _ hl)
    _=_:=by ring
theorem fee_plain {q:ByteArray} (h:qTag q=3) (hr : ¬projRoot q) :
    fee q=0:=by
  classical
  have hn : ¬(q.size=64∨IsRootQ q):=by
    rintro (h64|ht)
    · have h₀:qTag q=0:=by rw [qTag,h64]; rfl
      rw [h] at h₀
      contradiction
    · have h₁:=(class_auth q).2.mpr (terminal_root_class ht)
      rw [h] at h₁
      contradiction
  rw [fee,ite_eq_right hn,ite_eq_right hr]
theorem fee_root {q:ByteArray} (hr:projRoot q):fee q=1:=by
  classical
  rw [fee,ite_eq_right (root_other hr),ite_eq_left hr]
theorem fee_inherited {q:ByteArray} (ha:q.size=64∨IsRootQ q):fee q=32:=by
  classical
  rw [fee,ite_eq_left ha]
theorem fee_coin (d:Digest) (c:ℕ):fee (coinKey d c)=0:=by
  exact fee_plain (suffixed_class (by rw [coin_size])) (by simp [projRoot])
theorem fee_seed (lo hi tag:ℕ) (d:Digest) (p:Bytes):fee (seedKey lo hi tag d p)=0:=by
  apply fee_plain (suffixed_class (by rw [seed_size]; omega))
  intro h
  have:=h.1
  rw [seed_size] at this
  omega
theorem fee_rust {q:ByteArray} (h:select q = .chain):fee q=0:=by
  have ht:qTag q=3:=by
    have hp : ¬p17Len q.size:=fun e => by have:=select_p17 e; rw [h] at this; contradiction
    have hpq : ¬pqLen q.size:=fun e => by have:=select_pq e; rw [h] at this; contradiction
    unfold p17Len at hp
    unfold pqLen at hpq
    simp [qTag,qTagLen,hp,hpq]
  apply fee_plain ht
  intro hr
  simp [select,hr.1,hr.2.1] at h
/-- Per fresh request, the three ordinary slots cost 24 units. A projected
    root costs 32 units including its root slot. Each unit is 1/(2048·2¹²⁸). -/
theorem budget {L:Log} {q:ByteArray} (h : ¬Bad L) (hq:q∉L.map Prod.fst)
    (hl:L.length < logCap) :
    ((badAnswers L q).card:ℝ≥0) / Fintype.card Digest ≤
      (24 + 8 * fee q) / (2048 * 2^128):=by
  rw [fintype_card_digest]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (bad_step h hq hl)) (by positivity)).trans ?_
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)
section Leader
open Lvm6 Lvm LeanVM.Parameters LeanVM.Protocol.Compile
theorem fmtP17:fmtOk id 8 (V.capOfL (P17.levs ++ levsB P17B)) offsets false
    (opsOf P17.levs (sched6 P17)) (V.widths (sched6 P17))=true:=by
  rw [opsOf_P17,sched6_P17_eq]
  decide +kernel
theorem fmtP17B:fmtOk (max 1) 8 (V.capOfL (P17.levs ++ levsB P17B)) offsets false
    (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B))=true:=by
  decide +kernel
theorem clean_inherited {L:Log} (h : ¬Bad L) :
    ¬FullBad L ∧ ¬CapHit offsF L ∧ ¬BadRootCap offsF L:=by
  refine ⟨clean_full h,?_,?_⟩
  · rintro ⟨i,j,hij,hj,ha,o,ho,he⟩
    exact clean_caps h ⟨i,j,hij,hj,ha,o,old_offsets ho,he⟩
  · rintro ⟨i,j,hij,hj,ha,o,ho,he⟩
    exact clean_terminal_caps h ⟨i,j,hij,hj,ha,o,old_offsets ho,he⟩
end Leader
def previous (q:ByteArray):Digest :=
  win q (if select q = .seed then 48 else 0)
theorem previous_mem (q:ByteArray):previous q∈baseTargets q:=by
  by_cases h:q.size=64
  · have hs:=select_p17 (q:=q) (.inl h)
    simpa [previous,hs] using base_start q
  · simp [previous,baseTargets,h]
@[simp] theorem previous_seed (lo hi tag:ℕ) (d:Digest) (p:Bytes) :
    previous (seedKey lo hi tag d p)=d:=by simp [previous,select_seed]
@[simp] theorem previous_coin (d:Digest) (i:ℕ) :
    previous (coinKey d i)=d:=by
  have hs:select (coinKey d i) ≠ .seed:=by simp [select]; split <;> simp
  simp [previous,hs]
theorem previous_front (d:Digest) {p:Bytes} (h:p.length=780*8) :
    previous (frontKey d p)=d:=by
  obtain ⟨hs,hw⟩:=select_front d h
  simp [previous,hs,hw]
theorem previous_rust (d:Digest) {p:Bytes} (h:select (rustKey d p) = .chain) :
    previous (rustKey d p)=d:=by simp [previous,h]
def history (L:Log):Digest→List (Fin L.length)→Prop
  | _,[] => True
  | d,i::is => L[i.val].2=d∧history L (previous L[i.val].1) is
theorem history_unique {L:Log} (h : ¬Bad L) {d:Digest} {is js:List (Fin L.length)}
    (hi:history L d is) (hj:history L d js) (hlen:is.length=js.length):is=js:=by
  induction is generalizing js d with
  | nil => cases js <;> simp_all
  | cons i is ih =>
    cases js with
    | nil => simp at hlen
    | cons j js =>
      have he:i=j:=Fin.ext (unique_answer h i.isLt j.isLt (hi.1.trans hj.1.symm))
      subst j
      exact congrArg (i :: ·) (ih hi.2 hj.2 (by simpa using hlen))
theorem history_before {L:Log} (h : ¬Bad L) {d:Digest} {is:List (Fin L.length)}
    (hi:history L d is):is.Pairwise (· > ·):=by
  induction is generalizing d with
  | nil => simp
  | cons i is ih =>
    have ht:=ih hi.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,ht⟩
    cases is with
    | nil => simp
    | cons j js =>
      have hprev:L[j.val].2=previous L[i.val].1:=hi.2.1
      have hji:j < i:=earlier h i.isLt j.isLt (mem_base _ (by rw [hprev]; exact previous_mem _))
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk'
      · exact hji
      · exact lt_trans ((List.pairwise_cons.mp ht).1 k hk') hji
def terminalPayloads (root:Digest) (samples:Bytes):List Bytes :=
  (pqDomain ++ root.toList) :: enc64 0 :: (List.replicate 159 [] ++ [samples])
@[simp] theorem terminal_length (root:Digest) (samples:Bytes) :
    (terminalPayloads root samples).length=162:=by
  rw [terminalPayloads,List.length_cons,List.length_cons,List.length_append,List.length_replicate]
  rfl
def terminalLengths:List ℕ :=
  72 :: 40 :: (List.replicate 159 32 ++ [1312])
theorem terminal_sizes (root:Digest) {samples:Bytes} (h:samples.length=1280) :
    (terminalPayloads root samples).map (fun p => 32+p.length)=terminalLengths:=by
  simp [terminalPayloads,terminalLengths,pqDomain,h]
def continuationLengths:List ℕ :=
  80 :: (List.replicate 11 72 ++ [296,280] ++ List.replicate 95 32 ++ [1056,40,32])
def allowedLength (n:ℕ):Prop :=
  n % 8=0∧32≤n∧n≤queryCap ∧ ¬p17Len n
instance (n:ℕ):Decidable (allowedLength n):=by
  unfold allowedLength
  infer_instance
theorem continuation_spec :
    continuationLengths.length=112 ∧
    (terminalLengths ++ continuationLengths).all (fun n => decide (allowedLength n))=true:=by
  decide +kernel
theorem chain_select {q:ByteArray} (hs:q.size∈terminalLengths ++ continuationLengths) :
    select q = .chain:=by
  have h:=of_decide_eq_true (List.all_eq_true.mp continuation_spec.2 q.size hs)
  exact select_chain h.1 h.2.1 h.2.2.1 h.2.2.2
def rustTrace (L:Log):Digest→List Bytes→List (Fin L.length)→Digest→Prop
  | d,[],[],endState => d=endState
  | d,p::ps,i::is,endState =>
      L[i.val].1=rustKey d p∧rustTrace L L[i.val].2 ps is endState
  | _,_,_,_ => False
theorem rustTrace_length {L:Log} {d f:Digest} {payloads:List Bytes}
    {is:List (Fin L.length)} (h:rustTrace L d payloads is f):is.length=payloads.length:=by
  induction payloads generalizing is d with
  | nil => cases is <;> simp_all [rustTrace]
  | cons p ps ih =>
    cases is with
    | nil => exact False.elim h
    | cons i is => exact congrArg Nat.succ (ih h.2)
theorem history_append {L:Log} {d:Digest} {is:List (Fin L.length)} (hi:history L d is)
    {f:Digest} {payloads:List Bytes} {js:List (Fin L.length)}
    (h:rustTrace L d payloads js f)
    (hl : ∀ p∈payloads,32+p.length∈terminalLengths ++ continuationLengths) :
    history L f (js.reverse ++ is):=by
  induction payloads generalizing js d is with
  | nil =>
    cases js with
    | nil => change d=f at h; subst f; simpa using hi
    | cons => exact False.elim h
  | cons p ps ih =>
    cases js with
    | nil => exact False.elim h
    | cons j js =>
      have hs:select (rustKey d p) = .chain:=chain_select (by rw [rust_size]; exact hl p (by simp))
      have he:previous L[j.val].1=d:=by rw [h.1,previous_rust d hs]
      have hi':history L L[j.val].2 (j::is):=⟨rfl,he.symm ▸ hi⟩
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ih hi' h.2 (fun p hp => hl p (List.mem_cons_of_mem _ hp))
theorem terminal_history {L:Log} {d f root:Digest} {samples:Bytes}
    {is:List (Fin L.length)} (hs:samples.length=1280)
    (h:rustTrace L d (terminalPayloads root samples) is f) :
    history L f is.reverse:=by
  have hp (p:Bytes) (hmem:p∈terminalPayloads root samples) :
      32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_left
    rw [← terminal_sizes root hs]
    exact List.mem_map_of_mem hmem
  simpa using history_append (is:=[]) (d:=d) (L:=L) (by trivial) h hp
theorem terminal_chronology {L:Log} {d f root:Digest} {samples:Bytes}
    {is:List (Fin L.length)} (hb : ¬Bad L) (hs:samples.length=1280)
    (h:rustTrace L d (terminalPayloads root samples) is f) :
    is.length=162∧is.Pairwise (· < ·):=by
  have hc:=history_before hb (terminal_history hs h)
  rw [List.pairwise_reverse] at hc
  exact ⟨(rustTrace_length h).trans (terminal_length ..),hc⟩
theorem terminal_unique {L:Log} {d d' f root root':Digest} {samples samples':Bytes}
    {is js:List (Fin L.length)} (hb : ¬Bad L)
    (hs:samples.length=1280) (hs':samples'.length=1280)
    (h:rustTrace L d (terminalPayloads root samples) is f)
    (h':rustTrace L d' (terminalPayloads root' samples') js f):is=js:=by
  have he:=history_unique hb (terminal_history hs h) (terminal_history hs' h')
    (by rw [List.length_reverse,List.length_reverse,(terminal_chronology hb hs h).1,
          (terminal_chronology hb hs' h').1])
  simpa using congrArg List.reverse he
end ProjectedTranscript
