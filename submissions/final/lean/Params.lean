import Lvm6Params17BS
namespace Wide.Params
open Lvm6.Params17BS
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000
abbrev LV := ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)
def wide : LV := (17,9,6,3100005,List.replicate 6 (17,3885,3099521))
def queryTwide : List ℕ := 5269947945457 :: queryT.tail
def checks (w b : ℕ) : Bool :=
  shapeOKOf 9 (wide :: levels.tail) &&
  levelRoundsOKB wide b && admitsT b (foldT.getD 0 0) &&
  listOKS stackedClaims true wide (oodT.getD 0 0) &&
  queryOKT wide w oodSamples (nextList 0) (queryTwide.getD 0 0) &&
  levelOKS stackedClaims oodSamples 1 && levelOKS stackedClaims oodSamples 2
theorem wide_ok : checks 24 800 = true ∧ checks 23 800 = false ∧
    Lvm6.Params17B.listOf wide = 244 ∧ nextList 0 = 1162 ∧ queryTwide.getD 0 0 = 5269947945457 ∧
    oodSamples = 2 ∧ stackedClaims = 10 := by decide +kernel
end Wide.Params
