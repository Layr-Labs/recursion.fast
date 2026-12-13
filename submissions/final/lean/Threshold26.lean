import Params
set_option autoImplicit false
namespace Wide.Params
open Lvm6.Params17BS
theorem relaxed_query :
    queryOKT wide 24 oodSamples (nextList 0) 5269947945457 = true ∧
    queryMsgOKT 17 9 3100005 24 2 1162 5269947945458 = false := by decide +kernel
end Wide.Params
