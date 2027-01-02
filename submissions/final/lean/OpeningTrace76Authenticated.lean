import OpeningTrace76Openings
import OpeningTrace76Digits
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 650000
def Authenticated (L : Log) (l : Layer) (s z : PartialOpening) (a : Pairs) :=
  ∃ ss y high next w d e size out t r,
    Success L advance w d e ∧ Auth.Openings L l s.next.1 a #[] e (size,out) t ∧
    z = advanceClaim l s a ss y high next out r
theorem Early.authenticated {L : Log} {l : Layer} {s z : PartialOpening} {a : Pairs} {c t : Cursor}
    (h : Early L l s c z t a) : Authenticated L l s z a := by
  obtain ⟨ss,y,_,high,_,next,w,d,e,n,out,u,r,_,_,_,_,adv,rows,_,eq⟩ := h
  exact ⟨ss,y,high,next,w,d,e,n,out,u,r,adv,Auth.openings rows,eq⟩
theorem Run.authenticated {L : Log} {target : FE2} {initial : Digest × Array Sample}
    {v : Pending} {c t : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    (run : Run L target initial c v t a b)
    (last : (Opening.rows v t tag check).runLog L = some true) :
    ∃ answers u w j x k y result stop,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start initial target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v t ∧
      Authenticated L .first (start initial target answers v.eq.lambda) j a ∧
      Authenticated L .middle j k b ∧
      Auth.Openings L .last k.next.1 v.cs (tailPoly v.high) {t with st := tag,pending := .empty}
        result stop ∧ stop.k = Transport.paths ∧ stop.path = stop.pi.size ∧ check v.eq = true := by
  obtain ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr⟩ := run
  obtain ⟨result,stop,ok,len,done,eq⟩ := rows_ok last
  refine ⟨answers,u,w,j,x,k,y,result,stop,ha,hg,hf,hm,hr,hf.authenticated,hm.authenticated,?_,len,done,eq⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he,_⟩ := hr
  rw [← he]
  exact Auth.openings ok
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
open Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Layer (parent_index child_log halves)
theorem leaf_range (l : Layer) (p : Nat) (hp : p < (sites l)) :
    (sites l) ≤ (leaf l) p ∧ (leaf l) p < 2 * (sites l) := by
  unfold leaf
  split <;> cases l <;> simp [deep,sites,depth,Recovered.domains,Layer.idx] at * <;> omega
theorem sibling_width (l : Layer) {i : Nat} (hi : 0 < i) :
    (width l) (2*i+1) = (width l) (2*i) := by
  have same : Nat.log2 (2*i+1) = Nat.log2 (2*i) := by
    have hb := (Nat.log2_eq_iff (n := 2*i) (by omega)).mp rfl
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ] at hb ⊢
    constructor <;> omega
  simp only [width,same]
def NodeRequest (l : Layer) (i : Nat) (q : ByteArray) :=
  (∃ x y, q = (pair l) i x y) ∨ ∃ row : ByteArray, row.size = payloadSize l ∧ q = row ++ (header l) i
def LateEdge (l : Layer) (root : Digest) (L : Log) (cutoff child : Nat) :=
  ∃ i a b d q, NodeRequest l child q ∧ ((pair l) i a b,d) ∈ L.take cutoff ∧ Linked l root (L.take cutoff) i d ∧
    ((child = 2*i ∧ (q,a) ∈ L ∧ (q,a) ∉ L.take cutoff) ∨
     (child = 2*i+1 ∧ (q,b) ∈ L ∧ (q,b) ∉ L.take cutoff))
variable {l : Layer} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}
theorem freeze_link (link : Linked l root L i d)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (leaf l) p / 2^s = j → 0 < j → ¬LateEdge l root L cutoff j)
    (shift : Nat) (hid : (leaf l) p / 2^shift = i) :
    Linked l root (L.take cutoff) i d ∧ ∀ q, NodeRequest l i q → (q,d) ∈ L → (q,d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top,fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.left mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inl ⟨rfl,hq,late⟩⟩
  | @right i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.right mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inr ⟨rfl,hq,late⟩⟩
theorem Opened.freeze {row : ByteArray} (op : Opened l root L p row)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (leaf l) p / 2^s = j → 0 < j → ¬LateEdge l root L cutoff j) :
    Opened l root (L.take cutoff) p row := by
  obtain ⟨hp,hr,d,hm,hl⟩ := op
  obtain ⟨h,e⟩ := freeze_link hl early clean 0 (by simp)
  exact ⟨hp,hr,d,e _ (.inr ⟨_,payload_size l hr.1,rfl⟩) hm,h⟩
end Trial.Entry.Opening.Trace.Auth
end
