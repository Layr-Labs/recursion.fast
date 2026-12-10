import MultiproofCodec

set_option autoImplicit false

namespace RecursionFast.Multiproof

def logDigest (L : Log) (query : ByteArray) : Option Digest :=
  (L.find? fun pair => decide (pair.1 = query)).map Prod.snd

def walkLog (L : Log) (position : Nat) : List Digest → Nat → Digest → Option Digest
  | [], _, digest => some digest
  | sibling::rest, h, digest =>
    (logDigest L (branchInput (position.testBit h) digest sibling)).bind
      (walkLog L position rest (h+1))

theorem walkLog_append (L : Log) (p : Nat) (ss ts : List Digest) (h : Nat) (a : Digest) :
    walkLog L p (ss++ts) h a =
      (walkLog L p ss h a).bind (walkLog L p ts (h+ss.length)) := by
  induction ss generalizing h a with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append, walkLog, Option.bind_assoc, List.length_cons]
    apply congrArg (Option.bind (logDigest L (branchInput (p.testBit h) a s)))
    funext v
    rw [ih, show h + 1 + ss.length = h + (ss.length + 1) by omega]

def verifyOpeningLog (L : Log) (p : Opening) : Option Digest :=
  (logDigest L p.row).bind (walkLog L p.position p.siblings 0)

def Prefix.Good (L : Log) (h : Nat) (p : Prefix) : Prop :=
  p.siblingsRev.length = h ∧ verifyOpeningLog L p.toOpening = some p.current

private theorem runLog_query {α : Type} (L : Log) (q : ByteArray) (f : Digest → α) :
    (OProg.query q (fun a => OProg.ret (f a))).runLog L = (logDigest L q).map f := by
  unfold OProg.runLog logDigest
  cases L.find? (fun pair => decide (pair.1 = q)) <;> rfl

theorem hashLeaf_good (L : Log) (p : Opening) (q : Prefix)
    (ok : (hashLeaf p).runLog L = some q) : q.Good L 0 := by
  rw [hashLeaf, runLog_query] at ok
  obtain ⟨answer, h, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl, by simp [verifyOpeningLog, Prefix.toOpening, h, walkLog]⟩

theorem hashParent_good (L : Log) (h : Nat) (p : Prefix) (s : Digest) (q : Prefix)
    (hp : p.Good L h) (ok : (hashParent h (p,s)).runLog L = some q) : q.Good L (h+1) := by
  rw [hashParent, runLog_query] at ok
  obtain ⟨answer, he, rfl⟩ := Option.map_eq_some_iff.mp ok
  refine ⟨by simp [hp.1], ?_⟩
  obtain ⟨n, replay⟩ := hp
  change (logDigest L p.row).bind (walkLog L p.position p.siblingsRev.reverse 0) = some p.current at replay
  change verifyOpeningLog L ⟨p.position,p.row,(s :: p.siblingsRev).reverse⟩ = some answer
  rw [List.reverse_cons, verifyOpeningLog]
  dsimp only at he ⊢
  have path : walkLog L p.position (p.siblingsRev.reverse ++ [s]) 0 = fun d =>
      (walkLog L p.position p.siblingsRev.reverse 0 d).bind
        (walkLog L p.position [s] (0 + p.siblingsRev.reverse.length)) :=
    funext (walkLog_append L p.position p.siblingsRev.reverse [s] 0)
  rw [path, ← Option.bind_assoc, replay, Option.bind_some, List.length_reverse, n, Nat.zero_add, walkLog, he]
  rfl

private theorem mapOption_mem {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    cases ok
    simp
  | cons x xs ih =>
    cases hf : f x with
    | none => simp [List.mapM_cons,hf] at ok
    | some y =>
      cases hr : xs.mapM f with
      | none => simp [List.mapM_cons,hf,hr] at ok
      | some rest =>
        have eq : y::rest = ys := by simpa [List.mapM_cons,hf,hr] using ok
        subst ys
        intro a h
        rcases List.mem_cons.mp h with h | h
        · subst a
          exact ⟨x, List.mem_cons_self, hf⟩
        · obtain ⟨z, hz, ha⟩ := ih _ hr a h
          exact ⟨z, List.mem_cons_of_mem _ hz, ha⟩

theorem mapO_mem {α β : Type} (f : α → OProg β) (L : Log) (xs : List α) (ys : List β)
    (ok : (mapO f xs).runLog L = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, (f x).runLog L = some y :=
  mapOption_mem _ _ _ (by simpa only [mapO_runLog] using ok)

theorem climb_good (L : Log) (d h : Nat) (ps : List Prefix) (r : Reader) (out : List Prefix)
    (final : Reader) (hs : ∀ p ∈ ps, p.Good L h)
    (ok : (climb d h ps r).runLog L = some (some (out,final))) :
    ∀ p ∈ out, p.Good L (h+d) := by
  induction d generalizing h ps r out final with
  | zero =>
    cases ok
    simpa using hs
  | succ d ih =>
    cases hin : readSiblings h ps r with
    | none => simp [climb, hin, OProg.runLog] at ok
    | some input =>
      obtain ⟨pairs, next⟩ := input
      rw [climb, hin, runLog_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨hashes, hh, ht⟩ := ok
      have allGood : ∀ p ∈ hashes, p.Good L (h+1) := by
        intro p hp
        obtain ⟨⟨q,s⟩, hmem, hquery⟩ := mapO_mem _ _ _ _ hh p hp
        have member : q ∈ ps := by
          have mapped := List.mem_map_of_mem (f := Prod.fst) hmem
          rwa [readSiblings_firsts h ps r pairs next hin] at mapped
        exact hashParent_good L h q s p (hs q member) hquery
      have result := ih _ _ _ _ _ allGood ht
      simpa [Nat.add_assoc,Nat.add_comm 1 d] using result

theorem openCompressed_good (L : Log) (d zeros tailBytes rowBytes : Nat)
    (fillTail : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader)
    (out : List Prefix) (final : Reader)
    (ok : (openCompressed d zeros tailBytes rowBytes fillTail ps r).runLog L = some (some (out,final))) :
    ∀ p ∈ out, p.Good L d := by
  cases h : readRows zeros tailBytes rowBytes fillTail ps r with
  | none => simp [openCompressed,h,OProg.runLog] at ok
  | some input =>
    obtain ⟨rows, next⟩ := input
    rw [openCompressed, h, runLog_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨hashed, hh, ht⟩ := ok
    have good : ∀ p ∈ hashed, p.Good L 0 := by
      intro p hp
      obtain ⟨o, _, hq⟩ := mapO_mem _ _ _ _ hh p hp
      exact hashLeaf_good L o p hq
    simpa using climb_good L d 0 hashed next out final good ht


private theorem mapOption_projection {α β γ : Type} (f : α → Option β) (g : β → γ) (h : α → γ)
    (preserves : ∀ a b, f a = some b → g b = h a) (as : List α) (bs : List β)
    (ok : as.mapM f = some bs) : bs.map g = as.map h := by
  induction as generalizing bs with
  | nil => cases ok; rfl
  | cons a as ih =>
    cases hf : f a with
    | none => simp [List.mapM_cons,hf] at ok
    | some b =>
      cases tail : as.mapM f with
      | none => simp [List.mapM_cons,hf,tail] at ok
      | some ys =>
        have eq : b :: ys = bs := by simpa [List.mapM_cons,hf,tail] using ok
        subst bs
        rw [List.map_cons, List.map_cons, preserves a b hf, ih _ tail]

theorem climb_positions (L : Log) (d h : Nat) (ps : List Prefix) (r : Reader) (out : List Prefix)
    (final : Reader) (ok : (climb d h ps r).runLog L = some (some (out,final))) :
    out.map Prefix.position = ps.map Prefix.position := by
  induction d generalizing h ps r out final with
  | zero => cases ok; rfl
  | succ d ih =>
    cases hin : readSiblings h ps r with
    | none => simp [climb, hin, OProg.runLog] at ok
    | some input =>
      obtain ⟨pairs,next⟩ := input
      rw [climb, hin, runLog_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨hashes, hh, ht⟩ := ok
      have projection : hashes.map Prefix.position = pairs.map (fun p => p.1.position) := by
        rw [mapO_runLog] at hh
        apply mapOption_projection _ _ _ _ _ _ hh
        intro p q H
        rw [hashParent, runLog_query] at H
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp H
        rfl
      rw [ih _ _ _ _ _ ht, projection]
      have mapped := congrArg (List.map Prefix.position) (readSiblings_firsts h ps r pairs next hin)
      simpa only [List.map_map, Function.comp_def] using mapped

theorem openCompressed_positions (L : Log) (d zeros tailBytes rowBytes : Nat)
    (fillTail : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader)
    (out : List Prefix) (final : Reader)
    (ok : (openCompressed d zeros tailBytes rowBytes fillTail ps r).runLog L = some (some (out,final))) :
    out.map Prefix.position = ps := by
  cases h : readRows zeros tailBytes rowBytes fillTail ps r with
  | none => simp [openCompressed,h,OProg.runLog] at ok
  | some input =>
    obtain ⟨rows,next⟩ := input
    rw [openCompressed,h,runLog_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨hashes, hh, ht⟩ := ok
    rw [climb_positions L d 0 hashes next out final ht]
    rw [mapO_runLog] at hh
    refine (mapOption_projection _ Prefix.position Opening.position ?_ _ _ hh).trans
      (readRowsAux_positions _ _ _ _ _ _ _ _ _ h)
    intro p q H
    rw [hashLeaf, runLog_query] at H
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp H
    rfl

theorem climb_queries_le (H : ByteArray → Digest) (d h : Nat) (ps : List Prefix) (r : Reader) :
    ((climb d h ps r).queries H).length ≤ ps.length*d := by
  induction d generalizing h ps r with
  | zero => simp [climb,OProg.queries]
  | succ d ih =>
    cases hex : readSiblings h ps r with
    | none => simp [climb,hex,OProg.queries]
    | some input =>
      obtain ⟨pairs,next⟩ := input
      have count : pairs.length = ps.length := by
        simpa using congrArg List.length (readSiblings_firsts h ps r pairs next hex)
      rw [climb, hex, OProg.queries_bind, List.length_append,
          mapO_queries_length _ _ 1 (fun _ => rfl)]
      calc
        pairs.length*1 + ((climb d (h+1) ((mapO (hashParent h) pairs).run H) next).queries H).length
            ≤ pairs.length*1 + ((mapO (hashParent h) pairs).run H).length*d :=
          Nat.add_le_add_left (ih _ _ _) _
        _ = ps.length*(d+1) := by
          rw [mapO_run_length, count]
          simp [Nat.mul_succ, Nat.add_comm]

theorem openCompressed_queries_le (H : ByteArray → Digest) (d zeros tailBytes rowBytes : Nat)
    (fillTail : Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressed d zeros tailBytes rowBytes fillTail ps r).queries H).length ≤ ps.length*(d+1) := by
  cases h : readRows zeros tailBytes rowBytes fillTail ps r with
  | none => simp [openCompressed,h,OProg.queries]
  | some input =>
    obtain ⟨rows,next⟩ := input
    have count : rows.length = ps.length := by
      simpa using congrArg List.length (readRowsAux_positions zeros tailBytes rowBytes fillTail ps {} r rows next h)
    rw [openCompressed,h,OProg.queries_bind,List.length_append,
        mapO_queries_length hashLeaf H 1 (fun _ => rfl)]
    calc
      rows.length*1 + ((climb d 0 ((mapO hashLeaf rows).run H) next).queries H).length
          ≤ rows.length*1 + ((mapO hashLeaf rows).run H).length*d :=
        Nat.add_le_add_left (climb_queries_le _ _ _ _ _) _
      _ = ps.length*(d+1) := by
        rw [mapO_run_length, count]
        simp [Nat.mul_succ, Nat.add_comm]

end RecursionFast.Multiproof
