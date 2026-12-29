import Lvm6XLeaf
import Lvm6StmtTree
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast RecursionFast.Keccak Lvm.X LeanVM.Parameters
def colsOf (k:ℕ) (q:Stack):Cols:=fun s r => (slot k q r s).toBitVec
theorem u64_colsOf (k:ℕ) (q:Stack) (s r:ℕ):u64 (colsOf k q s r)=slot k q r s:=rfl
theorem xs6_colsOf (k:ℕ) (q:Stack):xs6 (2 ^ k) (colsOf k q)=blocksOfAt k q:=by
  simp only [xs6,blocksOfAt]
  refine List.map_congr_left fun i _ => digest_ext_dLane fun j hj => ?_
  rw [dLane_digW (by simp [blkW]) hj,dLane_ofWords _ hj]
  interval_cases j <;> rfl
theorem xs6_blocksOf (q:Stack) :
    xs6 (2 ^ 17) (fun s r => (K.lane (q (r + 2 ^ 18 * s))).toBitVec)=blocksOf q :=
  xs6_colsOf 17 q
theorem inLanes6_colsOf (k:ℕ) (q:Stack) (κ:ℕ):inLanes6 (2 ^ k) (colsOf k q) κ=rowIn k q κ:=by
  simp only [inLanes6,rowIn,u64_colsOf]
theorem dLane_outD6 (k:ℕ) (q:Stack) (κ:ℕ) {m:ℕ} (hm:m < 4) :
    dLane (outD6 (2 ^ k) (colsOf k q) κ) m=rowOut k q κ m:=by
  rw [outD6,dLane_outDigest _ hm,inLanes6_colsOf,rowOut,laneOf]
  simp [Array.getD,show m < 25 by omega]
theorem colTreeOk_iff (k:ℕ) (q:Stack) (h:Digest):ColTreeOk (2 ^ k) (colsOf k q) h↔TreeOkAt k q h:=by
  constructor
  · intro H
    refine ⟨fun r h1 h2 m hm => (H.wl r h1 h2 m hm).trans (dLane_outD6 k q _ hm),
      fun r h2 m hm => ?_,fun m hm => ?_⟩
    · have h0:=(H.wr r h2 m hm).trans (dLane_outD6 k q _ hm)
      rwa [u64_colsOf] at h0
    · have h0:=H.root m hm
      rwa [u64_colsOf] at h0
  · intro H
    refine ⟨fun r h1 h2 m hm => (H.left r h1 h2 m hm).trans (dLane_outD6 k q _ hm).symm,
      fun r h2 m hm => ?_,fun m hm => ?_⟩
    · have h0:=(H.right r h2 m hm).trans (dLane_outD6 k q _ hm).symm
      rwa [u64_colsOf]
    · have h0:=H.root m hm
      rwa [u64_colsOf]
theorem dataRoot_blocksOfAt {k:ℕ} {q:Stack} {h:Digest} (hT:TreeOkAt k q h) :
    dataRoot (blocksOfAt k q)=h:=by
  rw [← xs6_colsOf]; exact colTree_sound rfl ((colTreeOk_iff k q h).2 hT)
end Lvm6.X
