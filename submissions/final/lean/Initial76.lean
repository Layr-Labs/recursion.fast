import Recover76
section
namespace Trial.Entry.Initial
open RecursionFast Lvm
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
def frontEnd := 3864 - 96
def table := frontEnd + 1264 + 256 - 64
def root (w : Proof) := w.extract frontEnd (frontEnd+32)
def nonce (w : Proof) := number (w.extract table (table+3)) % 2^23
def targets (w : Proof) := w.extract (frontEnd+40) (frontEnd+152)
def question (w : Proof) (st : Digest) :=
  digestBytes st ++ root w ++ bytes 8 (nonce w)
def eligible (d : Digest) : Bool :=
  decide (Packed674.Layer.little (digestBytes d) 16 8 < Recovered.threshold 57318)
theorem layout :
    frontEnd = 3768 ∧ table = 5224 ∧ Recovered.threshold 57318 = 297788523460940 ∧
    (Recovered.nonces true).head? = some (Recovered.threshold 57318) ∧
    Recovered.widths.head? = some 23 ∧
    frontEnd + 152 ≤ 4872 ∧ 4872 + 16 ≤ table := by decide +kernel
structure Data where
  cap : Digest
  samples : Array Packed674.Sample
  pending : ByteArray
  state : Digest
def build (w : Proof) (ds : Array Digest) (last : Digest) : Data :=
  let ys := targets w
  let val := fun i => Packed674.readE (digestBytes ds[i]!) 0
  let samples := (Array.range 7).map fun i =>
    (⟨val (5*i), (List.range 4).map (fun j => val (5*i+1+j)),
      Packed674.readE ys (16*i)⟩ : Packed674.Sample)
  ⟨Vector.ofFn (fun i => (root w)[i.val]!), samples, ys, last⟩
abbrev Tail := Digest → Digest → Proof → Array Nat → Array Nat → Data → OProg Bool
def draws (w : Proof) : Nat → Array Digest → Digest → OProg Data
  | 0, acc, d => .ret (build w acc d)
  | n+1, acc, d => .query (digestBytes d) (fun x => draws w n (acc.push x) x)
def block (w : Proof) (st : Digest) : OProg (Option Data) :=
  if w.size < table+3 then .ret none else
    .query (question w st) fun d =>
      if eligible d then (draws w 34 #[d] d).bind (fun v => .ret (some v))
      else .ret none
def reader (k : Tail) : Reader := fun vk c w a b st =>
  (block w st).bind fun
    | none => .ret false
    | some s => k vk c w a b s
def recover (c : Digest) (pi : Proof) (L : Log) : Option (PrefixData × Data) := do
  let p ← recoverPrefix true c pi L
  let some d ← (block (pi.extract 0 (pi.size-59)) p.state).runLog L | none
  return (p,d)
theorem recover_complete {k : Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    ∃ p s, recover c pi L = some (p,s) ∧ p.left.size = 7 ∧ p.right.size = 4 ∧
      (k vk c (pi.extract 0 (pi.size-59)) p.left p.right s).runLog L = some true := by
  obtain ⟨p,hp,ha,hb,h⟩ := recoverPrefix_complete ok
  rw [reader,Lvm6.CompactB.OProg.runLog_bind] at h
  cases e : (block (pi.extract 0 (pi.size-59)) p.state).runLog L with
  | none => simp [e] at h
  | some v =>
    cases v with
    | none => simp [e,OProg.runLog] at h
    | some s =>
      exact ⟨p,s,by simp [recover,hp,e],ha,hb,by simpa [e] using h⟩
def sequence : Digest → List Digest → Trace
  | _, [] => []
  | d, x::xs => (digestBytes d,x) :: sequence x xs
def lastState : Digest → List Digest → Digest
  | d, [] => d
  | _, x::xs => lastState x xs
theorem draws_seq (w : Proof) (d : Digest) (xs : List Digest) (acc : Array Digest)
    (tail : Trace) (k : Data → OProg Bool) :
    ((draws w xs.length acc d).bind k).runSeq (sequence d xs ++ tail) =
      (k (build w (acc ++ xs.toArray) (lastState d xs))).runSeq tail := by
  induction xs generalizing d acc with
  | nil => simp [draws,sequence,lastState,OProg.bind]
  | cons x xs ih =>
    simp only [List.length_cons,draws,OProg.bind,sequence,List.cons_append,
      OProg.runSeq,ite_true,lastState]
    rw [List.toArray_cons,Array.append_singleton_assoc]
    exact ih x (acc.push x)
theorem reader_seq (k : Tail) (vk c : Digest) (w : Proof) (a b : Array Nat)
    (st d : Digest) (xs : List Digest) (tail : Trace) (size : table+3 ≤ w.size)
    (len : xs.length = 34) (valid : eligible d = true) :
    (reader k vk c w a b st).runSeq
      ((question w st,d) :: (sequence d xs ++ tail)) =
    (k vk c w a b (build w (#[d] ++ xs.toArray) (lastState d xs))).runSeq tail := by
  simp only [reader,block,ite_eq_right (Nat.not_lt.mpr size),OProg.bind,
    OProg.runSeq,ite_true,valid,OProg.bind_assoc]
  rw [← len]
  exact draws_seq w d xs #[d] tail (k vk c w a b)
end Trial.Entry.Initial
end
section
namespace Trial.Entry.Front
open RecursionFast Lvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def stream (w : Proof) :=
  number (w.extract 1 7 ++ w.extract (Initial.frontEnd-80) (Initial.frontEnd-79))
def payload (bits : Nat) (ys : ByteArray) (i : Nat) : ByteArray :=
  if i = 0 then ys ++ bytes 8 (bits % 2048)
  else if i < 27 then .empty
  else bytes 8 ((bits >>> (11 + (i-27)*6)) % 64)
def valid (i : Nat) (d : Digest) : Bool :=
  let v := Packed674.Layer.little (digestBytes d) 16 8
  if i = 0 then decide (v < 2^58)
  else if i < 27 then true
  else decide (v < 2^63) && (i != 32 || Packed674.readE (digestBytes d) 0 != 0)
structure Point where
  state : Digest
  values : Array FE2
def step (s : Point) (d : Digest) : Point :=
  ⟨d,s.values.push (Packed674.readE (digestBytes d) 0)⟩
def walk (bits : Nat) (ys : ByteArray) : Nat → Point → OProg (Option Point)
  | 0, s => .ret (some s)
  | n+1, s =>
    .query (digestBytes s.state ++ payload bits ys s.values.size) fun d =>
      if valid s.values.size d then walk bits ys n (step s d) else .ret none
def block (w : Proof) (s : Initial.Data) :=
  walk (stream w) s.pending 34 ⟨s.state,#[]⟩
abbrev Tail := Digest → Digest → Proof → Array Nat → Array Nat → Initial.Data → Point → OProg Bool
def after (k : Tail) : Initial.Tail := fun vk c w a b s =>
  (block w s).bind fun
    | none => .ret false
    | some t => k vk c w a b s t
def reader (k : Tail) := Initial.reader (after k)
def recover (c : Digest) (pi : Proof) (L : Log) : Option (PrefixData × Initial.Data × Point) := do
  let (p,s) ← Initial.recover c pi L
  let some t ← (block (pi.extract 0 (pi.size-59)) s).runLog L | none
  return (p,s,t)
theorem walk_length {bits : Nat} {ys : ByteArray} {L : Log} {t : Point}
    (n : Nat) (s : Point) (ok : (walk bits ys n s).runLog L = some (some t)) :
    t.values.size = s.values.size + n := by
  induction n generalizing s with
  | zero =>
    simp [walk,OProg.runLog] at ok
    subst t
    simp
  | succ n ih =>
    rw [walk,OProg.runLog] at ok
    cases e : L.find? (fun p => decide
      (p.1 = digestBytes s.state ++ payload bits ys s.values.size)) with
    | none => simp [e] at ok
    | some p =>
      rw [e] at ok
      simp only [Option.bind_some] at ok
      by_cases good : valid s.values.size p.2 = true
      · simp [good] at ok
        have h := ih (step s p.2) ok
        simp [step] at h
        omega
      · simp [good,OProg.runLog] at ok
theorem recover_complete {k : Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    ∃ p s t, recover c pi L = some (p,s,t) ∧ p.left.size = 7 ∧ p.right.size = 4 ∧
      t.values.size = 34 ∧
      (k vk c (pi.extract 0 (pi.size-59)) p.left p.right s t).runLog L = some true := by
  obtain ⟨p,s,hp,ha,hb,h⟩ := Initial.recover_complete ok
  rw [after,Lvm6.CompactB.OProg.runLog_bind] at h
  cases e : (block (pi.extract 0 (pi.size-59)) s).runLog L with
  | none => simp [e] at h
  | some v =>
    cases v with
    | none => simp [e,OProg.runLog] at h
    | some t =>
      have len := walk_length (bits := stream (pi.extract 0 (pi.size-59))) (ys := s.pending)
        34 ⟨s.state,#[]⟩ e
      exact ⟨p,s,t,by simp [recover,hp,e],ha,hb,len,by simpa [e] using h⟩
end Trial.Entry.Front
end
