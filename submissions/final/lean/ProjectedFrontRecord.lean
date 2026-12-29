import ProjectedFront
import LogIter
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm.X Lvm.FS
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (pos)
def addr (p:ℕ):=2^24 + 5*p
def Record (π:Proof) (L:Log) (M:Mem) (p:ℕ) (e:ByteArray × Digest):Prop :=
  ∃ (i:ℕ) (hi:i < L.length),L[i]=e ∧
    rd M (addr p)=toWord (posE4 (pos π) L i + 1) ∧
    ∀ j < 4,rd M (addr p + 1 + j)=(packBytes e.2.toList).getD j 0
def Stored (π:Proof) (L:Log) (M:Mem) (n high:ℕ) (ps:List Bytes) (ds:List Digest) :=
  ps.length=n∧ds.length=n ∧ ∀ i < n,∃ d:Digest,
    Record π L M (high-i) (rustKey d (ps.getD i []),ds.getD i default)
structure Terminal (π:Proof) (L:Log) (M:Mem) (o:Opening):Prop where
  tail:Stored π L M 112 111 (tailPayloads o.core.suffix) o.terminalDraws
  head:Stored π L M 162 277
      (terminalPayloads o.core.samples.root o.core.samples.values) o.core.samples.replies
theorem Record.frame {π L M n e} (h:Record π L M n e) {N:Mem}
    (hf : ∀ i,addr n≤ i→i < addr (n+1)→ rd N i=rd M i) :
    Record π L N n e:=by
  obtain ⟨i,hi,he,ha,hv⟩:=h
  refine ⟨i,hi,he,(hf _ le_rfl (by unfold addr; omega)).trans ha,?_⟩
  intro j hj
  exact (hf _ (by omega) (by unfold addr; omega)).trans (hv j hj)
theorem Stored.frame {π L M n high ps ds} (h:Stored π L M n high ps ds) {N:Mem}
    (hf : ∀ i,addr 0≤ i→i < addr (high+1)→ rd N i=rd M i) :
    Stored π L N n high ps ds:=by
  refine ⟨h.1,h.2.1,fun i hi => ?_⟩
  obtain ⟨d,hd⟩:=h.2.2 i hi
  exact ⟨d,hd.frame (fun j hj h' => hf j (by unfold addr at *; omega) (by unfold addr at *; omega))⟩
theorem Terminal.frame {π L M o} (h:Terminal π L M o) {N:Mem}
    (hf : ∀ i,addr 0≤ i→i < addr 278→ rd N i=rd M i) :
    Terminal π L N o :=
  ⟨h.tail.frame (fun i hi h' => hf i hi (by unfold addr at *; omega)),h.head.frame hf⟩
end Lvm6.ProjectedFront.Tape
