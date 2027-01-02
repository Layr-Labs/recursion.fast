import OpeningTrace76Root
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Packed674 Packed674.Wire Initial
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
private theorem cap_eq (cap : ByteArray) (hc : cap.size = 32) :
    (Vector.ofFn fun i : Fin 32 => cap[i.val]!).toList = cap.data.toList := by
  apply List.ext_getElem
  · simp [show cap.data.size = 32 from hc]
  intro i hi hj
  have hl : i < cap.size := by simpa using hj
  simp only [Vector.getElem_toList,Vector.getElem_ofFn]
  exact getElem!_pos cap i hl
private theorem initial_window {w : Proof} (st : Digest) (ds : Array Digest) (last : Digest)
    (size : ¬w.size < table+3) : InWins (Initial.build w ds last).cap (question w st) := by
  let cap := Initial.root w
  let n := Trial.bytes 8 (Initial.nonce w)
  have hc : cap.size = 32 := by
    unfold cap Initial.root
    unfold table frontEnd at size
    rw [ByteArray.size_extract]
    unfold frontEnd
    omega
  have hn : n.size = 8 := by simp [n,Trial.bytes,ByteArray.size]
  have root : (Initial.build w ds last).cap.toList = cap.data.toList := by
    simp only [Initial.build]
    unfold cap at *
    generalize Initial.root w = x at hc ⊢
    exact cap_eq x hc
  have query : question w st = toQ (st.toList ++ (cap ++ n).data.toList) := by
    change digestBytes st ++ cap ++ n = _
    rw [ByteArray.append_assoc]
    apply ByteArray.ext
    simp only [ByteArray.data_append,Lvm.digestBytes,toQ,Vector.toList,← Array.toList_append,
      Array.toArray_toList]
  rw [query]
  apply Scheme.inWins_of_inMsg
  · rw [Array.length_toList]
    change 32 + (cap ++ n).size ≤ queryCap
    rw [ByteArray.size_append,hc,hn]
    decide
  · left
    have hl : n.data.toList.length = 8 := by simpa using hn
    rw [ByteArray.data_append,Array.toList_append,← root,List.length_append,Vector.length_toList,hl]
    refine ⟨by decide,?_⟩
    rw [show 32 + 8 - 40 = 0 by decide,List.drop_zero,Scheme.dg_toList_append]
theorem initial_entry {L : Log} {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ i : Fin L.length, L[i.val].1 = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
      Wire.ticket L[i.val].2 < fee (Opening.seedPrice .first) ∧ InWins s.cap L[i.val].1 := by
  obtain ⟨seg,_,_,_,out,_⟩ := recovered_seed hp
  have cap := congrArg Initial.Data.cap out
  unfold Initial.recover at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨p',_,s',hb,rest⟩ := hp
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    unfold Initial.block at hb
    split at hb
    · cases hb
    rename_i size
    obtain ⟨d,mem,h⟩ := Layer.query_inv hb
    split at h
    · rename_i eligible
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
      refine ⟨⟨i,hi⟩,?_⟩
      dsimp only
      rw [eq,cap]
      exact ⟨rfl,of_decide_eq_true eligible,initial_window _ _ _ size⟩
    · cases h
end Trial.Entry.Opening.Trace.Auth
