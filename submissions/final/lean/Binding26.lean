import WideVerifier
import Params
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 150000
namespace Wide.Ladder
open RecursionFast LeanVM.Parameters Lvm6
open Lvm6.Params17B (listOf)

def levels : List (ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  [(17, 9, 6, 3100005, [(17, 3885, 3099521), (17, 3885, 3099521), (17, 3885, 3099521), (17, 3885, 3099521), (17, 3885, 3099521), (17, 3885, 3099521)]),
    (13, 10, 4, 265715, [(119, 104886, 265531), (119, 104741, 265526), (119, 104596, 265537),
      (119, 104452, 265532)]),
    (8, 14, 5, 34856, [(159, 136554, 34812), (157, 135662, 34812), (156, 134143, 34818),
      (155, 132734, 34818), (153, 131905, 34818)])]

def queries : List ℕ := [24, 21, 15]
def qS : ℕ := 1931
theorem lists_eq : levels.map listOf = [244,1162,1169] := by decide +kernel

theorem linked :
    levels = Wide.Params.wide :: Params17BS.levels.tail ∧
    queries = 24 :: Params17BS.queries.tail ∧
    qS = qSOfB P17Bwide ∧ qS = P17Bwide.qS ∧
    shapeOKB P17Bwide = true ∧ Params17B.qV ≤ 2^16 ∧ qS * 3 / 2 ≤ Params17B.qV ∧
    seedLen P17Bwide = 856 ∧ hdrLen P17Bwide = 824 ∧
    V.widths (sched6B P17Bwide) = V.widths (sched6B P17B) ∧
    sizesBCwide = [65006,64949,64892,64835,64778,64721,64636,64550,64465,64322] := by
  refine ⟨rfl, ?_⟩
  repeat' first | apply And.intro | decide +kernel

theorem caps_agree_P17Bwide :
    (levsB P17Bwide).all (fun l => (V.levOf P17.levs l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc) = true := by
  decide +kernel

theorem P17Bwide_params :
    P17Bwide.M = Params17B.stackLog ∧ P17Bwide.lanes = Params17B.leaf0Lanes ∧ P17Bwide.tail = Params17B.residualLog ∧
    P17Bwide.J₀ = Params17BS.stackedClaims ∧
    P17Bwide.L₀ = Params17B.listOf (levels.getD 0 (0, 0, 0, 0, [])) ∧
    P17Bwide.levels.map (fun l => (l.ht, l.fold)) =
      levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17Bwide.levels.map (·.nOpen) = queries ∧ P17Bwide.levels.map (·.lv) = Params17B.logCaps ∧
    P17Bwide.levels.map (·.gFold) = [0, 0, 0] ∧ P17Bwide.levels.map (·.gOod) = [0, 0, 0] ∧
    P17Bwide.levels.map (·.gQuery) = [0, 0, 0] ∧ P17Bwide.gRing = 0 ∧ Params17BS.oodT = [2 ^ 64, 2 ^ 64, 2 ^ 64] ∧
    P17Bwide.gr.tail = (Params17B.groups.getD 19 (0, 0)).2 := by
  decide +kernel

theorem sections_P17Bwide :
    V.bytesOf (levsB P17Bwide) (spongePartB P17Bwide) = 136 + 5352 + 152 ∧ V.bytesOf (levsB P17Bwide) subTB.typed = 2064 ∧
      V.bytesOf (levsB P17Bwide) subTB.bus = 1320 ∧ V.queriesOf (levsB P17Bwide) subTB.typed = 82 ∧
      V.queriesOf (levsB P17Bwide) subTB.bus = 16 ∧ V.noncesOf subTB.typed = 68 ∧ V.noncesOf subTB.bus = 13 ∧
      V.bytesOf (levsB P17Bwide) (openPartB P17Bwide) = 29408 + 21264 + 23104 ∧
      V.queriesOf (levsB P17Bwide) (openPartB P17Bwide) = 702 + 545 + 367 := by
  decide +kernel

theorem widths_P17Bwide :
    (V.widths (sched6B P17Bwide)).length = 1095 ∧ (V.widths (sched6B P17Bwide)).count 16 = 855 ∧
      (V.widths (sched6B P17Bwide)).count 8 = 240 := by
  decide +kernel

end Wide.Ladder
