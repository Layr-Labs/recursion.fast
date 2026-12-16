-- Focus fast log replay. Adapted from ArthurOstapenko bdf611d.
import FocusBridge
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm.FS
open Lvm6.CompactB (Reader Prefix readRows readRowsAux_props mapO mapOF_eq)
def pathQueryMchg (tree d j : Nat) (cur sib : Digest) (side : Nat) :=
  branchInputMchg tree d j (side == 1) cur sib
def leafQueryMchg (tree j : Nat) (row : List UInt8) :=
  leafInputMchg tree j ⟨row.toArray⟩
theorem branchInputMchg_eq (tree d j : Nat) (side : Bool) (cur sib : Digest) :
    branchInputMchg tree d j side cur sib =
      pathQueryMchg tree d j cur sib (if side then 1 else 0) := by cases side <;> rfl
theorem leafInputMchg_eq (tree p : Nat) (row : ByteArray) :
    leafInputMchg tree p row = leafQueryMchg tree p row.data.toList := by simp [leafQueryMchg]
def climbNBip (π : ByteArray) (tree ht : Nat) :
    Nat → Nat → Digest → Nat → Nat → (Digest → Nat → OProg Bool) → OProg Bool
  | _, 0, d, _, off, k => k d off
  | level, n + 1, d, q, off, k =>
    if π.size < off + 32 then .ret false else
    let sib := Lvm.FS.dg ((π.extract off (off + 32)).data.toList)
    .query (pathQueryMchg tree (ht - 1 - level) (q / 2) d sib (q % 2)) fun d' =>
      climbNBip π tree ht (level + 1) n d' (q / 2) (off + 32) k

/-- Open positions in order under the MCHG-Merkle tree `tree`: leaf query is
`leafQueryMchg tree (p % 2^ht) row`, followed by `climbNBip π tree ht 0 (ht - lv)` and cap check. -/
def openNBip (π : ByteArray) (tree co ht lv lb : Nat) :
    List Nat → Nat → (Nat → List Nat → OProg Bool) → OProg Bool
  | [], off, k => k off []
  | p :: ps, off, k =>
    if π.size - off < lb then .ret false else
    .query (leafQueryMchg tree (p % 2 ^ ht) ((π.extract off (off + lb)).data.toList)) fun d₀ =>
      climbNBip π tree ht 0 (ht - lv) d₀ (p % 2 ^ ht) (off + lb) fun top off' =>
        if capHit π co ht lv p top then openNBip π tree co ht lv lb ps off' fun off'' os => k off'' (off :: os)
        else .ret false

/-- MCHG driver primitives: identical to `Lvm6.V.PN` except `opn` uses `openNBip`. -/
def PNBip (π : ByteArray) (L : List Lev) : Prims NStep where
  skip := (PN π L).skip
  seq := (PN π L).seq
  rd := (PN π L).rd
  draw := (PN π L).draw
  cap := (PN π L).cap
  reset := (PN π L).reset
  opn := fun i ns k =>
    match ns.caps[i]? with
    | none => .ret false
    | some (co, ht, w) =>
      let lv := capOfL L ht w
      let oc := occL L ht w
      let lb := 8 * min oc w
      openNBip π i co ht lv lb ns.ps ns.off fun off' os =>
        k { ns with off := off', acc := .rows i ns.ps w oc lb os :: ns.acc }

def driveNBip (π : ByteArray) (L : List Lev) (s : List Lvm6.V.Item) : NStep := (PNBip π L).walk L s

/-- Unpacked bipartite Shape-B driver (`VS6M` with `driveNBip`). -/
def VS6MBip (m : List UInt8) (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (π : Proof) : OProg Bool :=
  if V.hdrLen sh ≤ π.size then
    if hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (V.hdrLen sh)) &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (V.hdrLen sh))
          fun st => driveNBip π sh.levs sh.sched ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

def ClimbLog (L : Log) (tree ht : Nat) : Nat → Nat → Nat → Digest → List Digest → Digest → Prop
  | 0, _, _, cur, [], top => cur = top
  | n + 1, level, pos, cur, s :: ss, top =>
    ∃ e, (L.find? fun x => x.1 = branchInputMchg tree (ht - 1 - level) (pos >>> (level + 1)) (pos.testBit level) cur s) = some e ∧
      ClimbLog L tree ht n (level + 1) pos e.2 ss top
  | _, _, _, _, _, _ => False

theorem ClimbLog.snoc {L : Log} {tree ht : Nat} :
    ∀ {n level pos cur ss mid s e},
      ClimbLog L tree ht n level pos cur ss mid →
      (L.find? fun x => x.1 = branchInputMchg tree (ht - 1 - (level + n)) (pos >>> (level + n + 1)) (pos.testBit (level + n)) mid s) = some e →
      ClimbLog L tree ht (n + 1) level pos cur (ss ++ [s]) e.2
  | 0, level, pos, cur, [], mid, s, e, h, he => by
    subst h
    exact ⟨e, by simpa using he, rfl⟩
  | n + 1, level, pos, cur, s₀ :: ss, mid, s, e, ⟨e₀, h0, hrest⟩, he => by
    refine ⟨e₀, h0, ClimbLog.snoc hrest ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

/-- A reconstructed `Prefix` at depth `level` replays cleanly in `L` under MCHG `hdr5` queries. -/
def PrefixOk (L : Log) (tree ht rowBytes level : Nat) (p : Prefix) : Prop :=
  p.row.size = rowBytes ∧ p.siblingsRev.length = level ∧
    ∃ e₀, (L.find? fun x => x.1 = leafInputMchg tree p.position p.row) = some e₀ ∧
      ClimbLog L tree ht level 0 p.position e₀.2 p.siblingsRev.reverse p.current

theorem mapO_runLog {α β : Type} (L : Log) (f : α → OProg β) :
    ∀ (xs : List α) (ys : List β),
      (mapO f xs).runLog L = some ys →
      List.Forall₂ (fun x y => (f x).runLog L = some y) xs ys
  | [], ys, h => by
    simp [mapO, OProg.runLog] at h; subst h; exact .nil
  | x :: xs, ys, h => by
    simp only [mapO, Lvm6.CompactB.OProg.runLog_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys', hys, hret⟩ := h
    simp [OProg.runLog] at hret
    subst hret
    exact .cons hy (mapO_runLog L f xs ys' hys)

theorem climb_runLog_ok (L : Log) (tree ht rowBytes : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader) (out : List Prefix) (r' : Reader),
      (∀ p ∈ ps, PrefixOk L tree ht rowBytes level p) →
      (climb tree ht left level ps r).runLog L = some (some (out, r')) →
      out.map Prefix.position = ps.map Prefix.position ∧
        ∀ p ∈ out, PrefixOk L tree ht rowBytes (level + left) p
  | 0, level, ps, r, out, r', hok, hrun => by
    simp [climb, OProg.runLog] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨rfl, hok⟩
  | left + 1, level, ps, r, out, r', hok, hrun => by
    unfold climb at hrun
    rw [mapOF_eq] at hrun
    dsimp only at hrun
    cases hs : readSiblings (bits tree (ht - 1 - level + 1)) level ps r with
    | none => simp [hs, OProg.runLog] at hrun
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      rw [hs, Lvm6.CompactB.OProg.runLog_bind] at hrun
      obtain ⟨hashed, hmap, hrest⟩ := Option.bind_eq_some_iff.mp hrun
      have hf := mapO_runLog L (hashParent tree ht level) next hashed hmap
      have hfirsts := readSiblings_firsts _ level ps r next reader hs
      have hpos : hashed.map Prefix.position = ps.map Prefix.position := by
        rw [← hfirsts, List.map_map]
        clear hrest hs hfirsts hok hmap hrun
        induction hf with
        | nil => rfl
        | cons hp _ ih =>
          simp only [hashParent, OProg.runLog, Option.bind_eq_some_iff] at hp
          obtain ⟨e, _, he⟩ := hp
          cases he
          simp [ih]
      have hnextOk : ∀ p ∈ hashed, PrefixOk L tree ht rowBytes (level + 1) p := by
        intro p hp
        have hmem : ∀ {xs : List (Prefix × Digest)} {ys : List Prefix},
            List.Forall₂ (fun x y => (hashParent tree ht level x).runLog L = some y) xs ys →
            (∀ x ∈ xs, PrefixOk L tree ht rowBytes level x.1) →
            ∀ y ∈ ys, PrefixOk L tree ht rowBytes (level + 1) y := by
          intro xs ys hfa hall y hy
          induction hfa with
          | nil => cases hy
          | cons hx hfa' ih' =>
            rename_i x₀ y₀ xs' ys'
            rcases List.mem_cons.mp hy with rfl | hy'
            · obtain ⟨hrsz, hlen, e₀, he₀, hcl⟩ := hall x₀ (by simp)
              simp only [hashParent, OProg.runLog, Option.bind_eq_some_iff] at hx
              obtain ⟨e, he, hret⟩ := hx
              cases hret
              refine ⟨hrsz, by simp [hlen], e₀, he₀, ?_⟩
              simp only [List.reverse_cons]
              exact ClimbLog.snoc hcl (by simpa using he)
            · exact ih' (fun x hx' => hall x (List.mem_cons_of_mem _ hx')) hy'
        refine hmem hf (fun x hx => hok x.1 ?_) p hp
        rw [← hfirsts]
        exact List.mem_map_of_mem hx
      obtain ⟨hpos', hok'⟩ := climb_runLog_ok L tree ht rowBytes left (level + 1) hashed reader out r' hnextOk hrest
      refine ⟨hpos'.trans hpos, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hok'

/-- **Main replay theorem for `openCompressed`**: every accepted compact batch yields
prefixes in exact query order whose leaves and MCHG Merkle paths replay in `L`. -/
theorem openCompressed_runLog_ok (L : Log) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader)
    (out : List Prefix) (r' : Reader)
    (hrun : (openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).runLog L = some (some (out, r'))) :
    out.map Prefix.position = ps ∧ ∀ p ∈ out, PrefixOk L tree ht rowBytes depth p := by
  unfold openCompressed at hrun
  rw [mapOF_eq] at hrun
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [hr, OProg.runLog] at hrun
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    rw [hr, Lvm6.CompactB.OProg.runLog_bind] at hrun
    obtain ⟨heads, hmap, hclimb⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨hpos0, hsz0⟩ := readRowsAux_props rowBytes zeros omitted restoreRow 0 ps [] r rows next hr
    have hf := mapO_runLog L (hashLeaf tree) rows heads hmap
    have hpos1 : heads.map Prefix.position = rows.map Prod.fst := by
      clear hclimb hr hpos0 hsz0 hmap hrun
      induction hf with
      | nil => rfl
      | cons hx _ ih =>
        simp only [hashLeaf, OProg.runLog, Option.bind_eq_some_iff] at hx
        obtain ⟨e, _, he⟩ := hx
        cases he
        simp [ih]
    have hok0 : ∀ p ∈ heads, PrefixOk L tree ht rowBytes 0 p := by
      have hmem : ∀ {xs : List (Nat × ByteArray)} {ys : List Prefix},
          List.Forall₂ (fun x y => (hashLeaf tree x).runLog L = some y) xs ys →
          (∀ x ∈ xs, x.2.size = rowBytes) →
          ∀ y ∈ ys, PrefixOk L tree ht rowBytes 0 y := by
        intro xs ys hfa hall y hy
        induction hfa with
        | nil => cases hy
        | cons hx _ ih' =>
          rcases List.mem_cons.mp hy with rfl | hy'
          · simp only [hashLeaf, OProg.runLog, Option.bind_eq_some_iff] at hx
            obtain ⟨e, he, hret⟩ := hx
            cases hret
            exact ⟨hall _ (by simp), rfl, e, he, rfl⟩
          · exact ih' (fun x hx' => hall x (List.mem_cons_of_mem _ hx')) hy'
      exact hmem hf hsz0
    obtain ⟨hpos2, hok2⟩ := climb_runLog_ok L tree ht rowBytes depth 0 heads next out r' hok0 hclimb
    exact ⟨by rw [hpos2, hpos1, hpos0], by simpa using hok2⟩

/-! ## Bridging `ClimbLog` to `climbNBip` -/

theorem testBit_eq_div_mod (pos level : Nat) :
    (pos.testBit level = false ↔ (pos / 2 ^ level) % 2 = 0) := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private theorem dg_digestBytes_eq (s : Digest) : Lvm.FS.dg (Lvm.digestBytes s).data.toList = s := by
  unfold Lvm.FS.dg Lvm.digestBytes
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  have hlt : i < s.toList.length := by simpa using hi
  rw [show s.toArray.toList = s.toList from rfl, List.getElem?_eq_getElem hlt, Option.getD_some,
    Vector.getElem_toList]

theorem climbNBip_of_ClimbLog (L : Log) (raw : ByteArray) (tree ht : Nat) :
    ∀ (n level pos : Nat) (cur top : Digest) (sibs : List Digest) (off : Nat)
      (k : Digest → Nat → OProg Bool),
      ClimbLog L tree ht n level pos cur sibs top →
      off + 32 * n ≤ raw.size →
      (∀ j < n, raw.extract (off + 32 * j) (off + 32 * j + 32) = Lvm.digestBytes (sibs.getD j Lvm.zeroDigest)) →
      (climbNBip raw tree ht level n cur (pos / 2 ^ level) off k).runLog L = (k top (off + 32 * n)).runLog L
  | 0, level, pos, cur, top, sibs, off, k, hcl, _, _ => by
    cases sibs with
    | nil =>
      cases hcl
      simp [climbNBip]
    | cons _ _ => exact False.elim hcl
  | n + 1, level, pos, cur, top, sibs, off, k, hcl, hsz, hex => by
    cases sibs with
    | nil => exact False.elim hcl
    | cons s ss =>
      obtain ⟨e, he, hrest⟩ := hcl
      unfold climbNBip
      rw [ite_eq_right (by omega)]
      dsimp only
      have hex0 : raw.extract off (off + 32) = Lvm.digestBytes s := by
        simpa using hex 0 (Nat.zero_lt_succ n)
      have hdiv : (pos / 2 ^ level) / 2 = pos / 2 ^ (level + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hshr : pos >>> (level + 1) = (pos / 2 ^ level) / 2 := by
        rw [Nat.shiftRight_eq_div_pow, hdiv]
      have hbit : (if pos.testBit level then 1 else 0) = (pos / 2 ^ level) % 2 := by
        cases hb : pos.testBit level
        · exact ((testBit_eq_div_mod pos level).mp hb).symm
        · have hne : (pos / 2 ^ level) % 2 ≠ 0 := fun h0 => by
            have := (testBit_eq_div_mod pos level).mpr h0; rw [hb] at this; cases this
          have hlt2 : (pos / 2 ^ level) % 2 < 2 := Nat.mod_lt _ (by decide)
          simp only [↓reduceIte]
          omega
      have hq : pathQueryMchg tree (ht - 1 - level) ((pos / 2 ^ level) / 2) cur
            (Lvm.FS.dg (raw.extract off (off + 32)).data.toList) ((pos / 2 ^ level) % 2) =
          branchInputMchg tree (ht - 1 - level) (pos >>> (level + 1)) (pos.testBit level) cur s := by
        rw [hex0, dg_digestBytes_eq, branchInputMchg_eq, hshr, hbit]
      simp only [OProg.runLog, hq, he, Option.bind_some]
      rw [hdiv]
      have ih := climbNBip_of_ClimbLog L raw tree ht n (level + 1) pos e.2 top ss (off + 32) k hrest (by omega)
        (fun j hj => by
          have h1 := hex (j + 1) (Nat.succ_lt_succ hj)
          have ha : off + 32 + 32 * j = off + 32 * (j + 1) := by omega
          rw [ha]
          simpa using h1)
      have hend : off + 32 + 32 * n = off + 32 * (n + 1) := by omega
      rwa [hend] at ih

theorem foldl_append_size (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).size = acc.size + 32 * ds.length := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, digestBytes_size', List.length_cons]
    omega

theorem foldl_append_prefix (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract 0 acc.size = acc := by
  induction ds generalizing acc with
  | nil => exact ByteArray.extract_self acc
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have h1 := ih (acc ++ Lvm.digestBytes d)
    have h2 : ((ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract 0 acc.size =
        (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 acc.size := by
      have := ByteArray.extract_extract (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d))
        0 0 (acc ++ Lvm.digestBytes d).size acc.size (by simp [ByteArray.size_append])
        (by rw [foldl_append_size]; omega)
      simpa using this
    rw [← h2, h1, ByteArray.extract_append_left_exact _ _ _ _ (le_refl _), ByteArray.extract_self]

theorem foldl_append_at (acc : ByteArray) (ds : List Digest) :
    ∀ j < ds.length,
      (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract (acc.size + 32 * j) (acc.size + 32 * j + 32) =
        Lvm.digestBytes (ds.getD j Lvm.zeroDigest) := by
  induction ds generalizing acc with
  | nil => intro j hj; cases hj
  | cons d ds ih =>
    intro j hj
    simp only [List.foldl_cons]
    cases j with
    | zero =>
      have h1 := foldl_append_prefix (acc ++ Lvm.digestBytes d) ds
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      have h2 : ((ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract acc.size (acc.size + 32) =
          (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract acc.size (acc.size + 32) := by
        have := ByteArray.extract_extract (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d))
          0 acc.size (acc ++ Lvm.digestBytes d).size 32 (by omega) (by rw [foldl_append_size]; omega)
        simpa using this
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [← h2, h1, ByteArray.extract_append_right_exact _ _ _ _ (le_refl _),
          Nat.sub_self, Nat.add_sub_cancel_left, ← digestBytes_size' d, ByteArray.extract_self]
      rfl
    | succ j =>
      have h1 := ih (acc ++ Lvm.digestBytes d) j (Nat.lt_of_succ_lt_succ hj)
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      rw [hsz] at h1
      have ha : acc.size + 32 + 32 * j = acc.size + 32 * (j + 1) := by omega
      rw [ha] at h1
      simpa using h1

theorem encodeOpening_size (p : Prefix) :
    (encodeOpening p).size = p.row.size + 32 * p.siblingsRev.length := by
  unfold encodeOpening
  rw [foldl_append_size, List.length_reverse]

theorem ByteArray.append_empty_left (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem ByteArray.append_empty_right (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem foldl_openings_append (acc : ByteArray) (ps : List Prefix) :
    ps.foldl (fun a q => a ++ encodeOpening q) acc =
      acc ++ encodeOpenings ps := by
  unfold encodeOpenings
  induction ps generalizing acc with
  | nil => exact (ByteArray.append_empty_right acc).symm
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ encodeOpening p), ih (ByteArray.empty ++ encodeOpening p),
        ByteArray.append_empty_left, ByteArray.append_assoc']

theorem openNBip_of_prefixes (L : Log) (front raw : ByteArray) (hM : FrontMatches front raw)
    (tree co ht lv lb : Nat) :
    ∀ (ps : List Prefix) (off : Nat) (k : Nat → List Nat → OProg Bool),
      (∀ o ∈ ps, PrefixOk L tree ht lb (ht - lv) o ∧ o.position < 2 ^ ht ∧ capHitFront front co ht lv o.position o.current = true) →
      off + (encodeOpenings ps).size ≤ raw.size →
      raw.extract off (off + (encodeOpenings ps).size) = encodeOpenings ps →
      (openNBip raw tree co ht lv lb (ps.map Prefix.position) off k).runLog L =
        (k (off + ps.length * (lb + 32 * (ht - lv)))
          ((List.range ps.length).map fun idx => off + idx * (lb + 32 * (ht - lv)))).runLog L
  | [], off, k, _, _, _ => by
    simp [openNBip]
  | o :: os, off, k, hall, hsz, hex => by
    have ho := hall o (by simp)
    obtain ⟨⟨hrsz, hslen, e₀, he₀, hcl⟩, hlt, hcap⟩ := ho
    have hrec : (encodeOpening o).size = lb + 32 * (ht - lv) := by
      rw [encodeOpening_size, hrsz, hslen]
    have hcons : encodeOpenings (o :: os) = encodeOpening o ++ encodeOpenings os := by
      unfold encodeOpenings
      simp only [List.foldl_cons]
      rw [ByteArray.append_empty_left, foldl_openings_append]
      rfl
    rw [hcons, ByteArray.size_append, hrec] at hsz hex
    have hexO : raw.extract off (off + (lb + 32 * (ht - lv))) = encodeOpening o := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size))
        (lb + 32 * (ht - lv)) (by omega) hsz
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hex, ByteArray.extract_append_left_exact _ _ _ _ (by omega), ← hrec, ByteArray.extract_self]
    have hexRest : raw.extract (off + (lb + 32 * (ht - lv)))
        (off + (lb + 32 * (ht - lv)) + (encodeOpenings os).size) = encodeOpenings os := by
      have h1 := ByteArray.extract_extract raw off (lb + 32 * (ht - lv))
        (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size)) (encodeOpenings os).size (by omega) hsz
      rw [← h1, hex, ByteArray.extract_append_right_exact _ _ _ _ (by omega)]
      have h2 : lb + 32 * (ht - lv) + (encodeOpenings os).size - (encodeOpening o).size = (encodeOpenings os).size := by omega
      have h3 : lb + 32 * (ht - lv) - (encodeOpening o).size = 0 := by omega
      rw [h2, h3, ByteArray.extract_self]
    have hexRow : raw.extract off (off + lb) = o.row := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv))) lb (by omega) (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hexO, encodeOpening, ← hrsz, foldl_append_prefix]
    have hexSib : ∀ j < ht - lv,
        raw.extract (off + lb + 32 * j) (off + lb + 32 * j + 32) =
          Lvm.digestBytes (o.siblingsRev.reverse.getD j Lvm.zeroDigest) := by
      intro j hj
      have h1 := ByteArray.extract_extract raw off (lb + 32 * j) (off + (lb + 32 * (ht - lv))) 32
        (by omega) (by omega)
      have ha : off + (lb + 32 * j) = off + lb + 32 * j := by omega
      rw [ha] at h1
      rw [← h1, hexO, encodeOpening]
      have h2 := foldl_append_at o.row o.siblingsRev.reverse j (by rw [List.length_reverse]; omega)
      simpa [hrsz, Nat.add_assoc] using h2
    simp only [List.map_cons, openNBip]
    rw [ite_eq_right (by omega), hexRow]
    have hmod : o.position % 2 ^ ht = o.position := Nat.mod_eq_of_lt hlt
    rw [hmod, ← leafInputMchg_eq]
    simp only [OProg.runLog, he₀, Option.bind_some]
    have hclRun := climbNBip_of_ClimbLog L raw tree ht (ht - lv) 0 o.position e₀.2 o.current o.siblingsRev.reverse (off + lb)
      (fun top off' => if Lvm6.V.capHit raw co ht lv o.position top then
        openNBip raw tree co ht lv lb (os.map Prefix.position) off' fun off'' oss => k off'' (off :: oss)
        else .ret false)
      hcl (by omega) hexSib
    simp only [Nat.pow_zero, Nat.div_one] at hclRun
    rw [hclRun, ite_eq_left (capHit_of_capHitFront hM hcap)]
    have hoff : off + lb + 32 * (ht - lv) = off + (lb + 32 * (ht - lv)) := by omega
    rw [hoff]
    have ih := openNBip_of_prefixes L front raw hM tree co ht lv lb os (off + (lb + 32 * (ht - lv)))
      (fun off'' oss => k off'' (off :: oss)) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (by omega) hexRest
    rw [ih]
    have hlen : off + (lb + 32 * (ht - lv)) + os.length * (lb + 32 * (ht - lv)) =
        off + (os.length + 1) * (lb + 32 * (ht - lv)) := by ring
    have hrange : off :: ((List.range os.length).map fun idx => off + (lb + 32 * (ht - lv)) + idx * (lb + 32 * (ht - lv))) =
        (List.range (os.length + 1)).map fun idx => off + idx * (lb + 32 * (ht - lv)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    rw [hlen, hrange]; rfl

/-! ### Step-by-step walk replay from `primsC` to `PN` -/

/-- `ops` is a prefix of `opsAll`. -/
def IsPrefixArr (ops opsAll : Array ByteArray) : Prop :=
  ops.size ≤ opsAll.size ∧ ∀ i < ops.size, ops[i]! = opsAll[i]!

theorem IsPrefixArr.push_eq {ops opsAll : Array ByteArray} {x : ByteArray}
    (hp : IsPrefixArr (ops.push x) opsAll) :
    IsPrefixArr ops opsAll ∧ ops.size < opsAll.size ∧ opsAll[ops.size]! = x := by
  have hlt : ops.size < opsAll.size := by
    have := hp.1; simp [Array.size_push] at this; omega
  have heq : opsAll[ops.size]! = x := by
    have h1 := hp.2 ops.size (by simp [Array.size_push])
    have h2 : (ops.push x)[ops.size]! = x := by
      rw [getElem!_pos (ops.push x) ops.size (by simp [Array.size_push]), Array.getElem_push_eq]
    rw [h2] at h1; exact h1.symm
  refine ⟨⟨by omega, fun i hi => ?_⟩, hlt, heq⟩
  have h1 := hp.2 i (by simp [Array.size_push]; omega)
  have h2 : (ops.push x)[i]! = ops[i]! := by
    rw [getElem!_pos (ops.push x) i (by simp [Array.size_push]; omega),
        getElem!_pos ops i hi, Array.getElem_push_lt hi]
  rw [← h2]; exact h1

/-- Continuation invariant: whenever the compact continuation accepts some `(raw, opsAll, acc)`,
it satisfies `FrontMatches`, `FramesMatch`, `IsPrefixArr`, and the unpacked continuation accepts on `raw`. -/
def ContSim (L : Log) (front : ByteArray) (kc : Driver → OProg (Option Decoded))
    (kn : ByteArray → NS → OProg Bool) : Prop :=
  ∀ s raw opsAll acc,
    (kc s).runLog L = some (some (raw, opsAll, acc)) →
    FrontMatches front raw ∧ FramesMatch opsAll raw ∧ IsPrefixArr s.openings opsAll ∧
      (kn raw s.cursor).runLog L = some true

private theorem sim_rep (L : Log) (front : ByteArray) (P : Prims StepC) (Q : ByteArray → Prims NStep)
    (hseqP : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskipP : P.skip = fun s k => k s)
    (hseqQ : ∀ raw, (Q raw).seq = fun a b ns k => a ns fun ns' => b ns' k)
    (hskipQ : ∀ raw, (Q raw).skip = fun ns k => k ns)
    (fc : StepC) (fn : ByteArray → NStep)
    (hstep : ∀ kc kn, ContSim L front kc kn → ContSim L front (fun s => fc s kc) (fun raw ns => fn raw ns (kn raw))) :
    ∀ m kc kn, ContSim L front kc kn →
      ContSim L front (fun s => P.rep fc m s kc) (fun raw ns => (Q raw).rep (fn raw) m ns (kn raw))
  | 0, kc, kn, h => by simpa [Prims.rep, hskipP, hskipQ] using h
  | m + 1, kc, kn, h => by
    simp only [Prims.rep, hseqP, hseqQ]
    exact hstep _ _ (sim_rep L front P Q hseqP hskipP hseqQ hskipQ fc fn hstep m kc kn h)

private theorem sim_rd (L : Log) (front : ByteArray) (levs : List Lev) (w : Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).rd w s kc)
      (fun raw ns => (PNBip raw levs).rd w ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsC] at hrun
  cases hr : readField front s.cursor.off w with
  | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
  | some bs =>
    rw [hr] at hrun
    obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
    obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
    refine ⟨hFM, hFr, hPref, ?_⟩
    simp only [PNBip, PN]
    rw [ite_eq_right (by omega), hex]
    exact hkn

private theorem sim_draw (L : Log) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).draw chk upd s kc)
      (fun raw ns => (PNBip raw levs).draw chk upd ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsC] at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog, Option.bind_eq_some_iff] at hrun
    obtain ⟨e, he, hrest⟩ := hrun
    split at hrest
    · rename_i hchk
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrest
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [PNBip, PN, ite_eq_left hcap, OProg.runLog, he, Option.bind_some]
      rw [ite_eq_left hchk]
      exact hkn
    · simp [OProg.runLog] at hrest
  · simp [OProg.runLog] at hrun

private theorem sim_posRest (L : Log) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ cs kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsC front levs).posRest ht cs s kc)
        (fun raw ns => (PNBip raw levs).posRest ht cs ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.posRest, primsC, PNBip, PN] using h
  | c :: cs, kc, kn, h => by
    simp only [Prims.posRest, primsC, PNBip, PN]
    exact sim_draw L front levs tt (addPs ht c) _ _ (sim_posRest L front levs ht cs kc kn h)

private theorem sim_item (L : Log) (front : ByteArray) (levs : List Lev) (it : Item)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).item levs it s kc)
      (fun raw ns => (PNBip raw levs).item levs it ns (kn raw)) := by
  cases it with
  | E n =>
    exact sim_rep L front (primsC front levs) (fun raw => PNBip raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).rd 16) (fun raw => (PNBip raw levs).rd 16)
      (sim_rd L front levs 16) n kc kn hk
  | K n =>
    exact sim_rep L front (primsC front levs) (fun raw => PNBip raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).rd 8) (fun raw => (PNBip raw levs).rd 8)
      (sim_rd L front levs 8) n kc kn hk
  | cap i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsC] at hrun
    cases hr : readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
    | some bs =>
      rw [hr] at hrun
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
      obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [Prims.item, PNBip, PN]
      rw [ite_eq_right (by omega), hex]
      exact hkn
  | B => exact sim_draw L front levs tt keepPs kc kn hk
  | G g => exact sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) keepPs kc kn hk)
  | D n =>
    exact sim_rep L front (primsC front levs) (fun raw => PNBip raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).draw tt keepPs) (fun raw => (PNBip raw levs).draw tt keepPs)
      (sim_draw L front levs tt keepPs) n kc kn hk
  | pos i g =>
    simp only [Prims.item, primsC, PNBip, PN]
    intro s raw opsAll acc hrun
    exact (sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) _ _ _ (sim_posRest L front levs _ _ kc kn hk)))
      { s with cursor := { s.cursor with ps := [] } } raw opsAll acc hrun
  | «open» i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsC] at hrun
    cases hc : s.cursor.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => rw [hc, hf] at hrun; simp [OProg.runLog] at hrun
      | some f =>
        rw [hc, hf] at hrun
        dsimp only at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hcond
          have hiEq : s.openings.size = i := by omega
          have hoffEq : s.cursor.off = f.1 := by omega
          rw [Lvm6.CompactB.OProg.runLog_bind] at hrun
          obtain ⟨res, hopen, hcont⟩ := Option.bind_eq_some_iff.mp hrun
          cases res with
          | none => simp [OProg.runLog] at hcont
          | some pair =>
            obtain ⟨opened, next⟩ := pair
            dsimp only at hcont
            split at hcont
            · rename_i hallB
              rw [encodeOpeningsFast_eq] at hcont
              split at hcont
              · simp [OProg.runLog] at hcont
              · rename_i hszCond
                have hOutF : (encodeOpenings opened).size = f.2 := by omega
                have hOutRec : (encodeOpenings opened).size =
                    s.cursor.ps.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)) := by omega
                obtain ⟨hFM, hFr, hPrefPush, hkn⟩ := hk _ raw opsAll acc hcont
                obtain ⟨hPref, hltAll, hOpsEq⟩ := IsPrefixArr.push_eq hPrefPush
                obtain ⟨hposEq, hOk⟩ := openCompressed_runLog_ok L i ht (ht - capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) 0
                  (rowRecoveryOf front s.read.input s.cursor.acc i).bytes (rowRecoveryOf front s.read.input s.cursor.acc i).fill
                  s.cursor.ps s.read opened next hopen
                have hlt3 : i < 3 := by
                  have : opsAll.size = 3 := by
                    have := congrArg List.length hFr.1
                    simpa [frameSizes] using this
                  omega
                have hFrameRaw : raw.extract f.1 (f.1 + f.2) = encodeOpenings opened := by
                  rw [hFr.2 i hlt3 f hf, ← hiEq, hOpsEq]
                have hfBound : f.1 + f.2 ≤ raw.size := by
                  rw [hFM.2.1]
                  have : i < 3 := hlt3
                  interval_cases i <;> simp [frames] at hf <;> subst hf <;> decide
                have hall : ∀ o ∈ opened,
                    PrefixOk L i ht (8 * min (occL levs ht wd) wd) (ht - capOfL levs ht wd) o ∧
                    o.position < 2 ^ ht ∧
                    capHitFront front co ht (capOfL levs ht wd) o.position o.current = true := by
                  intro o ho
                  have h1 := List.all_eq_true.mp hallB o ho
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  exact ⟨hOk o ho, h1.1.2, h1.2⟩
                refine ⟨hFM, hFr, hPref, ?_⟩
                simp only [Prims.item, PNBip, hc]
                have hopenRun := openNBip_of_prefixes L front raw hFM i co ht (capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) opened f.1
                  (fun off' os => kn raw { s.cursor with
                    off := off'
                    acc := .rows i s.cursor.ps wd (occL levs ht wd) (8 * min (occL levs ht wd) wd) os :: s.cursor.acc })
                  hall (by rw [hOutF]; exact hfBound) (by rw [hOutF]; exact hFrameRaw)
                rw [hposEq, ← hoffEq] at hopenRun
                rw [hopenRun]
                have hlenEq : opened.length = s.cursor.ps.length := by
                  have := congrArg List.length hposEq; simpa using this
                rw [hlenEq, ← hOutRec]
                exact hkn
            · simp [OProg.runLog] at hcont

theorem sim_walk (L : Log) (front : ByteArray) (levs : List Lev) :
    ∀ sched kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsC front levs).walk levs sched s kc)
        (fun raw ns => (PNBip raw levs).walk levs sched ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.walk, primsC, PNBip, PN] using h
  | it :: rest, kc, kn, h => by
    simp only [Prims.walk, primsC, PNBip, PN]
    exact sim_item L front levs it _ _ (sim_walk L front levs rest kc kn h)

/-- Helper: replay `verifyCompactWith` for an abstract decision function `F` against `VS6MBip`. -/
theorem verifyCompactWith_replays (L : Log) (F : ByteArray → List NV → Bool) (vk c : Digest) (front payload : Proof)
    (dec : Decoded)
    (hfrontB1 : front.extract 8 16 = putLE64 1)
    (hver : (verifyCompactWith (toVB focusShape) F vk c front payload).runLog L =
      some (some dec)) :
    let raw := dec.1
    isS raw = true ∧ Cert.isB raw = true ∧ raw.size = pzB ∧
      FrontMatches front raw ∧
      (Lvm.u64At raw 8 == 1) = true ∧
      (VS6MBip Cert.magicB (toVB focusShape) F vk c raw).runLog L = some true := by
  obtain ⟨raw, opsAll, acc⟩ := dec
  unfold verifyCompactWith at hver
  split at hver
  · rename_i hfront
    dsimp only at hver
    split at hver
    · rename_i hhdr
      simp only [OProg.runLog, Option.bind_eq_some_iff] at hver
      obtain ⟨e₀, he₀, e₁, he₁, hwalk⟩ := hver
      have hfin : ContSim L front (finishC front F)
          (fun raw' ns => .ret (F raw' ns.acc && decide (raw'.size ≤ ns.off))) := by
        intro s raw' ops' acc' hrun
        unfold finishC at hrun
        rw [weaveFast_eq] at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hokF
          dsimp only at hrun
          simp only [OProg.runLog, Option.some.injEq] at hrun
          split at hrun
          · rename_i hFB
            have hEq : (weave front s.openings, s.openings, s.cursor.acc) = (raw', ops', acc') :=
              Option.some.inj hrun
            have hrw : raw' = weave front s.openings := (congrArg Prod.fst hEq).symm
            have hops : ops' = s.openings := (congrArg (fun x => x.2.1) hEq).symm
            subst hops
            have hsizes : s.openings.toList.map ByteArray.size = frameSizes := by
              by_contra hne; exact hokF (Or.inl hne)
            have hoff : s.cursor.off = pzB := by
              by_contra hne; exact hokF (Or.inr (Or.inl hne))
            obtain ⟨hFM, hFr⟩ := weave_matches front s.openings hfront.1 hsizes
            rw [hrw]
            refine ⟨hFM, hFr, ⟨le_refl _, fun _ _ => rfl⟩, ?_⟩
            simp [OProg.runLog, hFB, hFM.2.1, hoff]
          · cases hrun
      obtain ⟨hFM, -, -, hdrive⟩ := sim_walk L front (toVB focusShape).levs (toVB focusShape).sched _ _ hfin
        _ raw opsAll acc hwalk
      have hreg0 : raw.extract 0 8200 = front.extract 0 8200 :=
        hFM.2.2 (0, 8200, 0) (by simp [regions])
      have hhl : V.hdrLen (toVB focusShape) = 824 := rfl
      have hhdrRaw : raw.extract 0 (V.hdrLen (toVB focusShape)) = front.extract 0 (V.hdrLen (toVB focusShape)) := by
        have h1 := ByteArray.extract_extract raw 0 0 8200 824 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 0 8200 824 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.add_zero, Nat.zero_add] at h1 h2
        rw [hhl, ← h1, hreg0, h2]
      have hrawB1 : raw.extract 8 16 = putLE64 1 := by
        have h1 := ByteArray.extract_extract raw 0 8 8200 8 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 8 8200 8 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.zero_add] at h1 h2
        rw [← h1, hreg0, h2, hfrontB1]
      have hbyteB1 : ∀ k < 8, raw.get! (8 + k) = (putLE64 1).get! k := fun k hk => by
        have h1 : (raw.extract 8 16).data.toList[k]! = (putLE64 1).data.toList[k]! := by rw [hrawB1]
        simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!] at h1 ⊢
        have hrSz : raw.data.size = pzB := hFM.2.1
        rw [getElem!_pos _ k (by simp [hrSz, pzB]; omega), List.getElem_take, List.getElem_drop,
            getElem!_pos (putLE64 1).data.toList k (by simp [putLE64]; omega)] at h1
        rw [getElem!_pos raw.data (8 + k) (by unfold pzB at hrSz; omega), getElem!_pos (putLE64 1).data k (by simp [putLE64]; omega)]
        simpa using h1
      have hb1Raw : (Lvm.u64At raw 8 == 1) = true := by
        unfold Lvm.u64At
        dsimp only
        rw [hbyteB1 0 (by decide), hbyteB1 1 (by decide), hbyteB1 2 (by decide), hbyteB1 3 (by decide),
            hbyteB1 4 (by decide), hbyteB1 5 (by decide), hbyteB1 6 (by decide), hbyteB1 7 (by decide)]
        decide
      have h7raw : raw.data.getD 7 0 = 0x03 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB focusShape).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h7 := List.all_eq_true.mp hokRaw.1.1.1.1.1 7 (by decide)
        simp only [beq_iff_eq] at h7
        have hg := V.get7_extract raw 824 (by decide) (by rw [hFM.2.1]; decide)
        rw [hg] at h7
        simpa [Cert.magicB] using h7
      have h0raw : raw.data.getD 0 0 = 0x53 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB focusShape).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h0 := List.all_eq_true.mp hokRaw.1.1.1.1.1 0 (by decide)
        simp only [beq_iff_eq] at h0
        have hg0 : (raw.extract 0 824).get! 0 = raw.data.getD 0 0 := by
          have hszR : raw.data.size = pzB := hFM.2.1
          show (raw.extract 0 824).data[0]! = raw.data.getD 0 0
          rw [ByteArray.data_extract, getElem!_pos _ 0 (by simp [hszR, pzB]), Array.getElem_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by unfold pzB at hszR; omega)]
          rfl
        rw [hg0] at h0
        simpa [Cert.magicB] using h0
      have hSraw : isS raw = true := by unfold isS; rw [h0raw]; decide
      have hBraw : Cert.isB raw = true := by unfold Cert.isB; rw [h7raw]; decide
      refine ⟨hSraw, hBraw, hFM.2.1, hFM, hb1Raw, ?_⟩
      unfold VS6MBip driveNBip
      rw [ite_eq_left (by rw [hFM.2.1, hhl]; decide), hhdrRaw, ite_eq_left hhdr]
      simp only [OProg.runLog, he₀, Option.bind_some, he₁]
      exact hdrive
    · simp [OProg.runLog] at hver
  · simp [OProg.runLog] at hver


#print axioms verifyCompactWith_replays

def arithmetic := Lvm6.Subfield32.Fast.FocusWire.FBcBD iBfast phiFast6 Lvm6.FocusPhi.phiFastPairG

theorem focus_replays (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (verify vk c π).runLog L = some true) :
    isSizeBC π.size = true ∧
      ∃ front raw : Proof, expandFront π = some front ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = pzB ∧
        FrontMatches front raw ∧
        (VS6MBip Cert.magicB (toVB focusShape) arithmetic vk c raw).runLog L = some true := by
  unfold verify at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [Lvm6.CompactB.OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L
            arithmetic vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩

          exact h.2.2.2.2.2
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc
#print axioms focus_replays
end Lvm6.FocusWire
