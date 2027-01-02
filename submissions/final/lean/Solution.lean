import RecursionFast.Contract
import PublicEntry76
import DynamicMatrix76StaticData
import Refit76
namespace RecursionFast.Challenge
open RecursionFast
open scoped NNReal
noncomputable def declared : Declared where
  ε := ((1 : ℝ≥0) / 340282366920938463463374607431768211456)
  δ := ((0 : ℝ≥0) / 1)
  qV := 16384
  fuel t := 281474976710656 + 10240 * t
@[noinline] def fromData (data : String × String × String × String) : Submission :=
  Trial.Entry.Public.entry (Trial.Entry.Public.preparePlan (Trial.Entry.DynamicMatrix.staticSetup data))
def submission : Submission :=
  fromData Trial.Entry.DynamicMatrix.staticInput
theorem certified : CertificateR declared submission :=
  Trial.Entry.Public.certify _ Packed674.Opening76Domain.refitted
end RecursionFast.Challenge
