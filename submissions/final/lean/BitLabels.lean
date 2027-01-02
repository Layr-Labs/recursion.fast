import Std
import Disclosure76
import UnifiedSimulation
import CompactBVerify
section
namespace BitLabels
def pack : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | w :: ws, v :: vs =>
    if v < 2 ^ w then (pack ws vs).map (fun tail => v + 2 ^ w * tail)
    else none
  | _, _ => none
def read : List Nat → Nat → Option (List Nat)
  | [], n => if n = 0 then some [] else none
  | w :: ws, n => (read ws (n / 2 ^ w)).map (fun vs => n % 2 ^ w :: vs)
theorem read_pack {ws vs : List Nat} {n : Nat} (h : pack ws vs = some n) :
    read ws n = some vs := by
  induction ws generalizing vs n with
  | nil => cases vs <;> simp [pack] at h; subst n; rfl
  | cons w ws ih =>
    cases vs with
    | nil => simp [pack] at h
    | cons v vs =>
      simp only [pack] at h
      split at h
      · rename_i hv
        cases e : pack ws vs with
        | none => simp [e] at h
        | some t =>
          simp [e] at h
          subst n
          rw [read, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
              Nat.div_eq_of_lt hv, Nat.zero_add, ih e, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hv]
          rfl
      · contradiction
theorem pack_read {ws vs : List Nat} {n : Nat} (h : read ws n = some vs) :
    pack ws vs = some n := by
  induction ws generalizing vs n with
  | nil =>
    simp only [read] at h
    split at h
    · rename_i hn
      subst n
      cases h
      rfl
    · contradiction
  | cons w ws ih =>
    rw [read] at h
    cases e : read ws (n / 2 ^ w) with
    | none => simp [e] at h
    | some tail =>
      simp [e] at h
      subst vs
      rw [pack, ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos w)), ih e, Option.map_some,
          Nat.mod_add_div]
def decode (ws : List Nat) (bytes n : Nat) :=
  if bytes = (ws.sum + 7) / 8 then read ws n else none
theorem canonical {ws vs : List Nat} {bytes n : Nat} :
    decode ws bytes n = some vs ↔ bytes = (ws.sum + 7) / 8 ∧ pack ws vs = some n := by
  unfold decode
  split
  · rename_i h
    exact ⟨fun r => ⟨h,pack_read r⟩, fun s => read_pack s.2⟩
  · simp_all
end BitLabels
namespace BitLabels
structure Layer where
  height : Nat
  draws : Nat
  allowance : Nat
  ticket : Nat
def layers : List Layer :=
  [⟨24,15,112020,4902385640642⟩, ⟨22,12,8120,5553547296460⟩, ⟨22,9,770,4780808441939⟩]
def shortOK (bank : Nat) (l : Layer) (r b : Nat) : Bool :=
  let a := l.allowance
  decide (1895 * 2^238 * ((a + 2^r)^l.draws - a^l.draws) ≤ bank * 2^b * a^l.draws ∧
    (33 * 2^51 * l.ticket + 4440) * 2^139 ≤ (1895 - bank) * 2^b)
def valid (bank : Nat) (rows : List (List Nat)) : Bool :=
  rows.length == layers.length && (layers.zip rows).all fun (l, row) =>
    row.length == l.height && row.zipIdx.all fun (b,r) =>
      229 ≤ b && b ≤ 248 && (b == 248 || shortOK bank l r b) && !shortOK bank l r (b-1)
def widths1841 : List (List Nat) :=
  [[232, 232, 232, 232, 232, 232, 232, 233, 234, 235, 236, 237, 238, 239, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 232, 232, 232, 233, 234, 235, 236, 237, 239, 240, 242, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 237, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]
theorem valid1841 : valid 1841 widths1841 = true := by decide +kernel
def widths1583 : List (List Nat) :=
  [[229, 229, 229, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 242, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [230, 230, 231, 232, 233, 234, 235, 236, 238, 239, 240, 243, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 238, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]
theorem valid1583 : valid 1583 widths1583 = true := by decide +kernel
def widths1600 : List (List Nat) :=
  [[229, 229, 229, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248],
   [230, 230, 231, 232, 233, 234, 235, 236, 238, 239, 240, 243, 246, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 238, 239, 240, 242, 245, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]
theorem valid1600 : valid 1600 widths1600 = true := by decide +kernel
end BitLabels
end
section
namespace Recovered
open BitLabels
def layersFor (fourteen : Bool) : List Layer :=
  [if fourteen then ⟨25,14,119020,1394684029809⟩ else ⟨25,15,119020,245744685351426⟩,
   ⟨24,11,9720,26588181893486⟩, ⟨22,9,1042,13915192232371⟩]
def domains := [20971520, 9175040, 4194304]
def widths := [23,9,23,23,23,24,17,30,12,18,18,18,17,12,26,12,13,13,13,13,27]
def grades (fourteen : Bool) : List (List Nat) :=
  [(if fourteen then [229, 229, 229, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248, 248] else [235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 236, 237, 238, 240, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248, 248]),
   [232, 232, 232, 232, 233, 234, 235, 236, 237, 238, 240, 242, 244, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248],
   [232, 233, 234, 235, 236, 237, 238, 240, 241, 244, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248, 248]]
def priceOK (l : Layer) (n : Nat) : Bool :=
  let mass := (l.allowance * ((2^40+n-1)/n))^l.draws * 2^139
  let budget := 1895 * 2^(64 + 40*l.draws)
  decide (l.ticket * mass ≤ budget ∧ budget < (l.ticket+1)*mass)
def validProfile (b : Bool) : Bool :=
  let ls := layersFor b
  ls.length == domains.length && ls.length == (grades b).length &&
  (ls.zip domains).all (fun (l,n) => priceOK l n) &&
  (ls.zip (grades b)).all fun (l,row) =>
    row.length == l.height && row.zipIdx.all fun (w,r) =>
      229 ≤ w && w ≤ 248 && (w == 248 || shortOK 1600 l r w) &&
      (33 * 2^51 * l.ticket + 4440) * 2^139 ≤ 295 * 2^w
theorem prices (b : Bool) : validProfile b = true := by cases b <;> decide +kernel
def traceBound (b : Bool) :=
  let fixed := 9 + 157 + 1 + 24 + 25 + 60 + 11 + 2
  fixed + ((layersFor b).map fun l => l.draws * (2 + l.height)).sum
theorem trace_budget (b : Bool) :
    traceBound b = (if b then 1169 else 1196) ∧ traceBound b ≤ 16384 := by
  cases b <;> decide +kernel
def threshold (price : Nat) := (1895 * 2^53) / price
def nonces (b : Bool) : List Nat :=
  let ls := layersFor b
  have : ls.length = 3 := rfl
  [57318,4,57321,57321,57321,171979,1149].map threshold ++ [ls[0].ticket] ++
  [9+ls[0].draws,2339,2431,2531,1488,20].map threshold ++ [ls[1].ticket] ++
  [20,35,41,49,42].map threshold ++ [ls[2].ticket]
theorem capacity (b : Bool) :
    widths.sum = 384 ∧ (nonces b).length = widths.length ∧
    ((nonces b).zip widths).zipIdx.all (fun ((t,w),i) =>
      0 < t && t * (2^w - if [7,14,20].contains i then 8 * 2^20 else 0) ≥ 80 * 2^64) = true := by
  cases b <;> decide +kernel
end Recovered
open Recovered in
def main : IO Unit := do
  IO.println widths
  for b in [true,false] do
    IO.println (nonces b)
    for l in layersFor b, n in domains, row in grades b do
      IO.println ([n, l.draws, l.allowance, l.ticket] ++ row)
end
section
section
namespace Trial.Entry
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.Inner4Ary Packed674
open Packed674.Unified Trial.Replay
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem child_queries (h : Header) (H : ByteArray → Digest) :
    ((replay76 h).queries H).length ≤ 1624 := by
  simp only [replay76]
  split
  · simp only [OProg.queries,List.length_cons]
    have n : ((items cfg.shape).map (Shape4.queriesI4 cfg.shape.levels)).sum = 1622 := by
      decide +kernel
    generalize H (Lvm.digestBytes (H ⟨q0Inner4.toArray⟩) ++ transcriptHeader h) = st
    apply Nat.succ_le_succ
    apply Nat.succ_le_succ
    rw [← n, ← Nat.add_zero (((items cfg.shape).map (Shape4.queriesI4 cfg.shape.levels)).sum)]
    apply queries_walk4_le
    intro
    simp [OProg.queries]
  · exact Nat.zero_le _
def budget : Nat → OProg Bool → OProg Bool
  | _, .ret b => .ret b
  | 0, .query _ _ => .ret false
  | n+1, .query q f => .query q fun d => budget n (f d)
theorem budget_queries (H : ByteArray → Digest) (n : Nat) (p : OProg Bool) :
    ((budget n p).queries H).length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [budget,OProg.queries]
  | succ n ih =>
    cases p with
    | ret => exact Nat.zero_le _
    | query q f => exact Nat.succ_le_succ (ih (f (H q)))
theorem budget_seq (n : Nat) (p : OProg Bool) (t : Trace) :
    (budget n p).runSeq t = some true ↔ t.length ≤ n ∧ p.runSeq t = some true := by
  induction n generalizing p t with
  | zero => cases p <;> cases t <;> simp [budget,OProg.runSeq]
  | succ n ih =>
    cases p with
    | ret => cases t <;> simp [budget,OProg.runSeq]
    | query q f =>
      cases t with
      | nil => simp [budget,OProg.runSeq]
      | cons e t =>
        rcases e with ⟨x,d⟩
        by_cases hx : x = q <;> simp [budget,OProg.runSeq,hx,ih]
abbrev Reader := Digest → Digest → Proof → Array Nat → Array Nat → Digest → OProg Bool
def seed (fourteen : Bool) (c : Digest) (wire : ByteArray) : ByteArray :=
  (if fourteen then "WHIR-P76-R14" else "WHIR-P76-R15").toUTF8 ++
  ByteArray.mk #[83,108,118,109,54,0,0,3,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0] ++
  digestBytes c ++ wire
def bindEnds (q : ByteArray) (a b : Array Nat) :=
  q ++ ByteArray.mk #[0] ++ Trial.bytes 32 a[6]! ++ Trial.bytes 32 b[3]!
def boundSeed (fourteen : Bool) (c : Digest) (wire : ByteArray) (a b : Array Nat) :=
  bindEnds (seed fourteen c wire) a b
def terminal (fourteen : Bool) (read : Reader) : SProg := fun vk c pi =>
  let endAt := pi.size - 59
  let wire := pi.extract endAt pi.size
  Auth.disclosed wire fun a b =>
    .query ⟨q0Inner4.toArray⟩ fun d =>
      .query (digestBytes d ++ boundSeed fourteen c wire a b) fun st =>
        budget (Recovered.traceBound fourteen - 11) (read vk c (pi.extract 0 endAt) a b st)
def dispatch (fourteen : Bool) (read : Reader) : SProg := fun vk c pi =>
  if Cert.isB pi then terminal fourteen read vk c pi
  else if Unified.tag pi then Unified.verify replay76 vk c pi
  else if JointInner.tag pi then JointInner.verify vk c pi
  else VInner4Fast (guardGate4 Node.FInner4Concrete) vk c pi
theorem dispatch_eq (fourteen : Bool) (read : Reader) (vk c : Digest) (pi : Proof) :
    dispatch fourteen read vk c pi =
      if Cert.isB pi then terminal fourteen read vk c pi
      else if Unified.tag pi then Unified.verify replay76 vk c pi
      else JointInner.dispatch vk c pi := by
  cases h : Cert.isB pi with
  | true => simp only [dispatch,h,ite_true]
  | false =>
    rw [dispatch,h,JointInner.dispatch,sparse_unchanged vk c pi h,CombinedWire.VScFinal_notB vk c pi h]
theorem queries (b : Bool) (r : Reader) (vk : Digest) (H : ByteArray → Digest)
    (c : Digest) (pi : Proof) :
    ((Vwith (dispatch b r) vk c pi).queries H).length ≤ qVlvm := by
  refine V_queries_le _ H ?_ vk c pi
  intro k d p hs
  rw [dispatch_eq]
  split
  · apply Auth.disclosed_queries
    intro a z
    simp only [OProg.queries,List.length_cons]
    apply Nat.succ_le_succ
    apply Nat.succ_le_succ
    exact (budget_queries _ _ _).trans (by have := (Recovered.trace_budget b).2; omega)
  split
  · unfold Unified.verify
    cases Unified.parse p with
    | none => exact Nat.zero_le _
    | some h =>
      simp only [Joint.select]
      split_ifs <;> first | exact (child_queries _ _).trans (by decide) | exact Nat.zero_le _
  · rename_i ht
    have old := Unified.query_bound k H d p
    rw [V_S Unified.dispatch k d p hs,Unified.dispatch,ite_eq_right ht] at old
    exact old
theorem fallback (b : Bool) (r : Reader) (S : Submission)
    (hv : S.V = Vwith (dispatch b r)) (hq : S.qV = qVlvm)
    (hp : S.P = fun _ _ w => .ret (encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  Lvm.T.complete _ S hv hq hp vk
theorem signed_child (b : Bool) (r : Reader) (S : Submission)
    (hv : S.V = Vwith (dispatch b r)) (h : Header) (J : Signed)
    (parsed : Unified.parse J.π = some h) :
    Rel (S.acc h.vk) (nodeStmt h.A h.B) (.node h.A h.B J J) ↔
      J.π.size < 2^64 ∧ J.tr.length ≤ S.qV ∧ (∀ e ∈ J.tr, e.1.size ≤ queryCap) ∧
      SigOk h.vk (traceDigest J.tr) J.σ = true ∧ (replay76 h).runSeq J.tr = some true := by
  apply Unified.outer S _ h J parsed
  intro c
  unfold Unified.parse at parsed
  split_ifs at parsed with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have byte (i : ℕ) (hi : i < 8) : J.π.data.getD i 0 = "SUniWH02".toUTF8.get! i := by
    rw [← bad.2, Packed674.Machine.extract_getBang_lt hi (by omega)]
  have hs : isS J.π = true := by rw [isS, byte 0 (by decide)]; decide
  have ht : Unified.tag J.π = true := by rw [Unified.tag, byte 7 (by decide)]; decide
  have hn : Cert.isB J.π = false := by rw [Cert.isB, byte 7 (by decide)]; decide
  rw [hv, V_S _ _ _ _ hs, dispatch, hn, ht]
  rfl
end Trial.Entry
end
section
namespace Trial.Entry
open RecursionFast Lvm Lvm6 Lvm6.CompactB Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1000000
theorem seed_injective {b b' : Bool} {c c' d d' : Digest} {w w' : ByteArray}
    (h : digestBytes d ++ seed b c w = digestBytes d' ++ seed b' c' w') :
    d = d' ∧ b = b' ∧ c = c' ∧ w = w' := by
  obtain ⟨hd,h⟩ := Whir4Ext.Transcript.digestBytes_append_inj h
  let header (f : Bool) := seed f zeroDigest ByteArray.empty |>.extract 0 36
  have eq (f : Bool) (x : Digest) (y : ByteArray) :
      seed f x y = header f ++ (digestBytes x ++ y) := by
    unfold seed
    rw [ByteArray.append_assoc]
    cases f <;> rfl
  rw [eq,eq] at h
  have sz (f : Bool) : (header f).size = 36 := by cases f <;> decide
  have head : header b = header b' := by
    have front (f : Bool) (y : ByteArray) : (header f ++ y).extract 0 36 = header f := by
      rw [ByteArray.extract_append_left_exact _ _ _ _ (sz f).ge, ← sz f, ByteArray.extract_zero_size]
    simpa only [front] using congrArg (fun z : ByteArray => z.extract 0 36) h
  have hb : b = b' := by
    revert head
    cases b <;> cases b' <;> decide
  subst b'
  have tail (y : ByteArray) : (header b ++ y).extract 36 (header b ++ y).size = y := by
    rw [ByteArray.extract_append_right_exact _ _ _ _ (sz b).le, ByteArray.size_append,
      sz, Nat.sub_self, Nat.add_sub_cancel_left, ByteArray.extract_zero_size]
  have rest := congrArg (fun z : ByteArray => z.extract 36 z.size) h
  simp only [tail] at rest
  exact ⟨hd,rfl,Whir4Ext.Transcript.digestBytes_append_inj rest⟩
theorem seed_size (b : Bool) (c d : Digest) (w : ByteArray) (hw : w.size = 59) :
    (digestBytes d ++ seed b c w).size = 159 := by
  have sz (x : Digest) : (digestBytes x).size = 32 := x.size_toArray
  cases b <;> simp only [seed, ByteArray.size_append, sz, hw] <;> decide
theorem bindEnds_size (q : ByteArray) (a b : Array Nat) :
    (bindEnds q a b).size = q.size + 65 := by
  have n (v : Nat) : (Trial.bytes 32 v).size = 32 := by simp [Trial.bytes,ByteArray.size]
  simp only [bindEnds,ByteArray.size_append,n,show (ByteArray.mk #[0]).size = 1 from rfl]
theorem boundSeed_query (b : Bool) (c d : Digest) (w : ByteArray) (a z : Array Nat) :
    digestBytes d ++ boundSeed b c w a z = bindEnds (digestBytes d ++ seed b c w) a z := by
  simp only [boundSeed,bindEnds,ByteArray.append_assoc]
theorem boundSeed_size (b : Bool) (c d : Digest) (w : ByteArray) (hw : w.size = 59)
    (a z : Array Nat) : (digestBytes d ++ boundSeed b c w a z).size = 224 := by
  rw [boundSeed_query,bindEnds_size,seed_size b c d w hw]
theorem boundSeed_injective {b b' : Bool} {c c' d d' : Digest} {w w' : ByteArray}
    {a z a' z' : Array Nat}
    (h : digestBytes d ++ boundSeed b c w a z = digestBytes d' ++ boundSeed b' c' w' a' z') :
    d = d' ∧ b = b' ∧ c = c' ∧ w = w' := by
  rw [boundSeed_query,boundSeed_query] at h
  have size := congrArg ByteArray.size h
  rw [bindEnds_size,bindEnds_size] at size
  apply seed_injective
  have key {x y : ByteArray} (eq : bindEnds x a z = bindEnds y a' z')
      (sz : x.size = y.size) : x = y := by
    simp only [bindEnds,ByteArray.append_assoc] at eq
    exact ByteArray.append_inj_left eq sz
  exact key h (Nat.add_right_cancel size)
theorem budget_log (p : OProg Bool) (n : Nat) (L : Log)
    (ok : (budget n p).runLog L = some true) : p.runLog L = some true := by
  induction n generalizing p with
  | zero => cases p <;> simp [budget,OProg.runLog] at ok ⊢; assumption
  | succ n ih =>
    cases p with
    | ret => exact ok
    | query q f =>
      simp only [budget,OProg.runLog] at ok ⊢
      cases he : L.find? (fun e => decide (e.1 = q)) <;> simp [he] at ok ⊢
      exact ih _ ok
end Trial.Entry
end
end
