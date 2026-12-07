/- A fixture of `tests/harness/recompile/run.py` (`RecompileGuards.privS`): a private `helper`
whose name `RecompilePrivA` also uses. -/
import RecursionFast.Library.WitnessSending

namespace RFRecompile

private def helper (n : Nat) : Nat := n + 2
/-- `n + 2`, through the private `helper`. -/
def privb (n : Nat) : Nat := helper n

end RFRecompile
