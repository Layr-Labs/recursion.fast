/- A fixture of `tests/harness/recompile/run.py` (`RecompileGuards.privS`): a private `helper`
whose name `RecompilePrivB` also uses. -/
import RecursionFast.Library.WitnessSending

namespace RFRecompile

private def helper (n : Nat) : Nat := n + 1
/-- `n + 1`, through the private `helper`. -/
def priva (n : Nat) : Nat := helper n

end RFRecompile
