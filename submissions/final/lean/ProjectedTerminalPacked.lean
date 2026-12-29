import ProjectedTerminalIngest
namespace Lvm6.ProjectedTerminalIngest
open RecursionFast Lvm.FS Lvm.X
open ProjectedTerminalPrep ProjectedTerminalWire ProjectedFront.Tape
open ProjectedParser ProjectedTranscript
open ProjectedRow.LogTree (pos)
open Lvm.Replay (bl)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
noncomputable section
variable {M:Mem} {π:Proof} {L:Log} {o:Opening}
  {c:Digest} {s:St} {pub:Public} {prev:Digest} {packet:ByteArray}
theorem header_flatten (a:Samples) :
    (terminalPayloads a.root a.values).flatten=pqDomain ++ bl (headerBytes a):=by
  have hn (n:ℕ):(List.replicate n ([]:Bytes)).flatten=[]:=by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.flatten_cons,ih]; rfl
  simp only [terminalPayloads,List.flatten_cons,List.flatten_append,hn,List.flatten_nil,
    List.append_nil,List.nil_append,bl,headerBytes,List.toList_toArray,List.append_assoc]
theorem wide:(∀ n∈terminalLengths,n % 8=0) ∧
    (∀ n∈continuationLengths,n % 8=0):=by
  constructor
  · intro n hn
    exact (of_decide_eq_true (List.all_eq_true.mp continuation_spec.2 n
      (List.mem_append_left _ hn))).1
  · intro n hn
    exact (of_decide_eq_true (List.all_eq_true.mp continuation_spec.2 n
      (List.mem_append_right _ hn))).1
theorem packed (h:ParsedLog L pub prev packet o) (hd:RdDom (pos π) c π L)
    (hs:2^34≤s.M.size) (ht:Terminal π L s.M o) :
    Packed o slots (semXIR (crTape c π L) run s).M ∧
    ∀ y,y < data true-1∨data false + 254≤y →
      rd (semXIR (crTape c π L) run s).M y=rd s.M y:=by
  let a:=o.core.samples
  let r:=o.core.suffix
  let xs:=terminalPayloads a.root a.values
  let ys:=tailPayloads r
  obtain ⟨_,_,_,ha,_⟩:=h.core.stage
  have hx:widths xs=terminalLengths:=terminal_sizes a.root ha.size
  have hy:widths ys=continuationLengths:=tail_lengths r
  have h₁:=chunks_sem (high:=277) (s:=s) (dst:=data true-1) (ps:=xs) (by decide)
    (by rw [hx,totals.1]; exact le_trans (by decide) hs)
    (hx.symm ▸ wide.1) (entries_of_stored hd ht.head)
  rw [hx,totals.1] at h₁
  obtain ⟨fx,vx⟩:=h₁
  let u:=semXIR (crTape c π L) (chunks 277 (data true-1) terminalLengths) s
  have ht':Terminal π L u.M o:=ht.frame (fun i _ hi =>
    fx i (.inl (hi.trans_le (by decide))))
  have h₂:=chunks_sem (high:=111) (s:=u) (dst:=data false) (ps:=ys) (by decide)
    (by rw [hy,totals.2.1]; unfold u; rw [size_sem]; exact le_trans (by decide) hs)
    (hy.symm ▸ wide.2) (entries_of_stored hd ht'.tail)
  rw [hy,totals.2.1] at h₂
  obtain ⟨fy,vy⟩:=h₂
  rw [run,semXIR_seq]
  have hgap:data true-1+166≤data false:=by decide
  refine ⟨?_,fun y hy => (fy _ (by omega)).trans (fx _ (by omega))⟩
  constructor
  · intro phase i hi
    cases phase with
    | true =>
      change i < 165 at hi
      change rd _ (data true + i)=(packBytes (bl (headerBytes a))).getD i 0
      rw [fy _ (.inl (by unfold data; simp; omega)),
        show data true+i=data true-1+(1+i) by unfold data; simp; omega,vx _ (by omega)]
      unfold xs
      rw [header_flatten,packBytes_appendK _ _ (k:=1) rfl,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    | false =>
      change i < 254 at hi
      change rd _ (data false + i)=(packBytes (bl (suffixBytes o))).getD i 0
      rw [vy _ hi]
      simp only [bl,suffixBytes,List.toList_toArray,packBytes_appendK _ _ (k:=254)
        (payload_length o.core.suffix),ite_eq_left hi]
      rfl
  · have ht'':Terminal π L (semXIR (crTape c π L) (chunks 111 (data false) continuationLengths) u).M o :=
      ht'.frame (fun i _ hi => fy i (.inl (hi.trans_le (by decide))))
    intro phase i hi m hm
    cases phase with
    | true =>
      obtain ⟨_,_,_,_,_,hval⟩:=ht''.head.2.2 i hi
      exact hval m hm
    | false =>
      obtain ⟨_,_,_,_,_,hval⟩:=ht''.tail.2.2 i hi
      exact hval m hm
end
end Lvm6.ProjectedTerminalIngest
