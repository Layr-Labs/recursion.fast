import PublicRecover76
import PublicTips76Scan
section
namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open _root_.Trial.Entry (firstAnswer follow)
open _root_.Trial.Entry.ChainEnds (bytes_size bytes_exact)
open Machine.PolyLog (room pos)
open Lvm.FS
def next : XIR := .seq scan (copy 4)
def many : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq next (many n)
theorem next_static : SafeStage next ∧ hasOut next = false ∧ sizeIR next = 180 ∧
    ∀ t, cost next t = 85 + (t/5)*91 := by
  obtain ⟨_,ho,hz,hc⟩ := scan_static
  obtain ⟨wf,nl,_,out,sz,ct⟩ := copy_static 4
  have sc : SafeStage (copy 4) :=
    ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  refine ⟨safe.seq sc,?_⟩
  simp [next,hasOut,sizeIR,cost,ho,hz,hc,out,sz,ct]
  omega
theorem many_static (n : Nat) : SafeStage (many n) ∧ hasOut (many n) = false ∧
    sizeIR (many n) = 181*n+1 ∧ ∀ t, cost (many n) t = (86+(t/5)*91)*n+1 := by
  induction n with
  | zero =>
    refine ⟨⟨by simp [many,WF],fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (by simp [many,NoLoopT]) s⟩,?_⟩
    simp [many,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih
    obtain ⟨w,o,z,h⟩ := next_static
    refine ⟨w.seq a,?_⟩
    simp [many,hasOut,sizeIR,cost,b,c,d,o,z,h,Nat.mul_succ]
    constructor <;> intros <;> omega
variable (c : Digest) (π : Proof) (L : Log)
  (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
  (ht : (extractorInput c π L).length ≤ 2 ^ 64) (clean : ¬ FullBad L)
include hp hq ht clean in
theorem next_sem (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {x : Nat} {d : Digest} (seen : firstAnswer L (Trial.bytes 32 x) = some d)
    (input : hasQuery s.M (Trial.bytes 32 x)) :
    let t := semXIR (crTape c π L) next s
    hasQuery t.M (Trial.bytes 32 (Trial.number ⟨d.toArray⟩)) ∧
    ∀ z, regs ≤ z → (z < ticketWord ∨ ticketWord+4 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨k, hk, eq⟩ := List.getElem_of_mem (Trial.Entry.Opening.Trace.Route.first_mem seen)
  have size : L[k].1.size = 32 := by rw [eq]; exact bytes_size _ _
  have unique : (L.map Prod.fst).Nodup := by
    by_contra hn
    exact clean (Or.inl hn)
  have hit := occurs_of_unique c π L ⟨k,hk⟩ hq ht (bytes_size 32 x) (congrArg Prod.fst eq) unique
  obtain ⟨hv,ptr,fr⟩ := scan_sem c π L hq ht (hp.trans_lt (by unfold outCap; decide)) s hs ⟨k,hk⟩ hit input
  have bd := room c π L hk ht
  rw [size] at bd
  obtain ⟨_,put,keep⟩ := copy_sem (crTape c π L) _ hv _ ptr 4
    (by rw [size_sem]; exact le_trans (by decide) hz) (by decide) bd
  dsimp only [next,semXIR_seq]
  refine ⟨?_,fun z hz' ho => (keep z hz' ho).trans (fr z hz')⟩
  rw [bytes_exact]
  intro i hi
  rw [put i hi,crTape,getD_toArray]
  have answer := tape_answer4 c π L (pL := posL π.size) rfl hk hi
  rw [size,eq] at answer
  exact answer
include hp hq ht clean in
theorem many_sem (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {n x : Nat} {xs : List Nat} (seen : follow L n x = some xs)
    (input : hasQuery s.M (Trial.bytes 32 x)) :
    let t := semXIR (crTape c π L) (many n) s
    hasQuery t.M (Trial.bytes 32 xs.toArray[n]!) ∧
    ∀ z, regs ≤ z → (z < ticketWord ∨ ticketWord+4 ≤ z) → rd t.M z = rd s.M z := by
  induction n generalizing s x xs with
  | zero =>
    simp [follow] at seen
    subst xs
    exact ⟨input,fun _ _ _ => rfl⟩
  | succ n ih =>
    simp only [follow,bind,Option.bind_eq_some_iff] at seen
    obtain ⟨d,hd,ys,hy,hx⟩ := seen
    change some (x::ys) = some xs at hx
    cases hx
    obtain ⟨mid,f⟩ := next_sem c π L hp hq ht clean s hs hz hd input
    have hu := inv_sem (crTape c π L) next_static.1.wf hs
    obtain ⟨tip,g⟩ := ih _ hu (by rw [size_sem]; exact hz) hy mid
    dsimp only [many,semXIR_seq]
    refine ⟨?_,fun z hz' ho => (g z hz' ho).trans (f z hz' ho)⟩
    simpa only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
      List.getElem?_cons_succ] using tip
end Packed674.Columns14.PublicTips
end
section
namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open _root_.Trial.Entry (firstAnswer follow)
open Lvm.FS
def branch (src dst n : Nat) : XIR :=
  .seq (mcpIR 4 src 1 ticketWord) (.seq (many n) (mcpIR 4 ticketWord 1 dst))
def code : XIR :=
  .seq (branch (denseBase+2048) (denseBase+2040) 6)
    (branch (denseBase+2052) (denseBase+2044) 3)
theorem move_static (a b : Nat) : SafeStage (mcpIR 4 a 1 b) ∧
    hasOut (mcpIR 4 a 1 b) = false ∧ sizeIR (mcpIR 4 a 1 b) ≤ 40 ∧
    ∀ t, cost (mcpIR 4 a 1 b) t = 68 := by
  refine ⟨⟨wf_mcpIR .., fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_mcpIR ..) s⟩,
    rfl,?_,fun t => cost_mcpIR _ _ _ _ t (by decide)⟩
  simp [mcpIR,mcpLoop,mcpBody,sizeIR,blkSteps]
theorem branch_static (a b n : Nat) : SafeStage (branch a b n) ∧
    hasOut (branch a b n) = false ∧ sizeIR (branch a b n) ≤ 181*n+83 ∧
    ∀ t, cost (branch a b n) t = (86+(t/5)*91)*n+139 := by
  obtain ⟨i,o,z,h⟩ := move_static a ticketWord
  obtain ⟨i',o',z',h'⟩ := move_static ticketWord b
  obtain ⟨im,om,zm,hm⟩ := many_static n
  refine ⟨i.seq (im.seq i'),?_,?_,?_⟩
  · simp [branch,hasOut,o,o',om]
  · simp only [branch,sizeIR,zm]; omega
  · intro t
    simp only [branch,cost,h,h',hm]
    omega
theorem tight : SafeStage code ∧ hasOut code = false ∧ sizeIR code ≤ 1796 ∧
    ∀ t, cost code t = 1053+819*(t/5) := by
  obtain ⟨i,o,z,h⟩ := branch_static (denseBase+2048) (denseBase+2040) 6
  obtain ⟨i',o',z',h'⟩ := branch_static (denseBase+2052) (denseBase+2044) 3
  refine ⟨i.seq i',?_,?_,?_⟩
  · simp [code,hasOut,o,o']
  · simp only [code,sizeIR]; omega
  · intro t
    simp only [code,cost,h,h']
    omega
theorem static : SafeStage code ∧ hasOut code = false ∧ sizeIR code ≤ 14000 ∧
    ∀ t, cost code t ≤ 36000+1500*t := by
  obtain ⟨safe,empty,sz,ct⟩ := tight
  refine ⟨safe,empty,sz.trans (by decide),fun t => ?_⟩
  rw [ct]
  omega
theorem branch_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (clean : ¬FullBad L) (src dst : Nat) (a : regs ≤ src) (b : src+4 ≤ ticketWord)
    (d : regs ≤ dst) (e : dst+4 ≤ ticketWord)
    {n x : Nat} {xs : List Nat} (seen : follow L n x = some xs)
    (input : ∀ i < 4, rd s.M (src+i) = (packBytes (Trial.bytes 32 x).data.toList).getD i 0) :
    let t := semXIR (crTape c π L) (branch src dst n) s
    (∀ i < 4, rd t.M (dst+i) = (packBytes (Trial.bytes 32 xs.toArray[n]!).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < dst ∨ dst+4 ≤ z) → (z < ticketWord ∨ ticketWord+4 ≤ z) →
      rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I (mcpIR 4 src 1 ticketWord) s
  let v := semXIR I (many n) u
  have room : ticketWord+4 < 2^64 := by decide
  have low : regs ≤ ticketWord := by decide
  obtain ⟨put,fr,hu⟩ := mcpIR_sem I s hs (n := 4) (src := src) (str := 1) (dst := ticketWord)
    (by decide) (by omega) (by decide) low room (le_trans (by decide) hz)
    (fun i hi => .inl (by omega)) (fun i hi => by omega)
  have carry : hasQuery u.M (Trial.bytes 32 x) := fun i hi => by
    unfold u
    rw [put i hi,one_mul,input i hi]
  obtain ⟨out,keep⟩ := many_sem c π L hp hq ht clean u hu (by unfold u; rw [size_sem]; exact hz) seen carry
  have hv := inv_sem I (many_static n).1.wf hu
  obtain ⟨write,rest,_⟩ := mcpIR_sem I v hv (n := 4) (src := ticketWord) (str := 1) (dst := dst)
    (by decide) room (by decide) d (by omega)
    (by unfold v u;rw [size_sem,size_sem];exact (e.trans (by decide : ticketWord ≤ XB.mem6B)).trans hz)
    (fun i hi => .inr (by omega)) (fun i hi => by omega)
  dsimp only [branch,semXIR_seq]
  refine ⟨fun i hi => (write i hi).trans ?_,fun z hz' h1 h2 =>
    (rest z hz' h1).trans ((keep z hz' h2).trans (fr z hz' h2))⟩
  rw [one_mul]
  exact out i hi
theorem run (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (_pl : rd s.M pLSlot = toWord (posL π.size)) (clean : ¬ FullBad L)
    {x y : Nat} {xs ys : List Nat} (left : follow L 6 x = some xs) (right : follow L 3 y = some ys)
    (h1 : ∀ i < 4, rd s.M (denseBase+2048+i) = (packBytes (Trial.bytes 32 x).data.toList).getD i 0)
    (h2 : ∀ i < 4, rd s.M (denseBase+2052+i) = (packBytes (Trial.bytes 32 y).data.toList).getD i 0) :
    let t := semXIR (crTape c π L) code s
    (∀ i < 4, rd t.M (denseBase+2040+i) = (packBytes (Trial.bytes 32 xs.toArray[6]!).data.toList).getD i 0) ∧
    (∀ i < 4, rd t.M (denseBase+2044+i) = (packBytes (Trial.bytes 32 ys.toArray[3]!).data.toList).getD i 0) ∧
    ∀ z, regs ≤ z → (z < denseBase+2040 ∨ denseBase + 2236 ≤ z) → rd t.M z = rd s.M z := by
  let u := semXIR (crTape c π L) (branch (denseBase+2048) (denseBase+2040) 6) s
  obtain ⟨p,f⟩ := branch_sem c π L s hp hq ht hs hz clean (denseBase+2048) (denseBase+2040)
    (by decide) (by decide) (by decide) (by decide) left h1
  have low : regs ≤ denseBase := by decide
  have mid : ∀ i < 4, rd u.M (denseBase+2052+i) = (packBytes (Trial.bytes 32 y).data.toList).getD i 0 :=
    fun i hi => (f _ (by omega) (by omega) (by unfold ticketWord; omega)).trans (h2 i hi)
  obtain ⟨q,g⟩ := branch_sem c π L u hp hq ht (inv_sem _ (branch_static ..).1.wf hs)
    (by unfold u; rw [size_sem];exact hz) clean (denseBase+2052) (denseBase+2044)
    (by decide) (by decide) (by decide) (by decide) right mid
  dsimp only [code,semXIR_seq]
  refine ⟨fun i hi => (g _ (by omega) (by omega) (by unfold ticketWord; omega)).trans (p i hi),q,?_⟩
  intro z hz' ho
  have away : z < ticketWord ∨ ticketWord+4 ≤ z := by unfold ticketWord; omega
  exact (g z hz' (by omega) away).trans (f z hz' (by omega) away)
end Packed674.Columns14.PublicTips
end
