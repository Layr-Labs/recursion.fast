import Lvm6FormatP17B
import Lvm6QueryThreshold
namespace Lvm6.Compact34
open Params17B
theorem first_query_exact :
    queryMsgOK 17 6 1056873 35 (listOf (levels.getD 1 (0, 0, 0, 0, []))) 24 = true ∧
    queryMsgOK 17 6 1056873 35 (listOf (levels.getD 1 (0, 0, 0, 0, []))) 23 = false ∧
    queryThresholdOK 17 6 1056873 35 (listOf (levels.getD 1 (0, 0, 0, 0, []))) 1458121985410 = true ∧
    queryThresholdOK 17 6 1056873 35 (listOf (levels.getD 1 (0, 0, 0, 0, []))) 1458121985411 = false ∧
    qS = 2103 := by decide +kernel
theorem sharp_batch_needed : admits (maxList0 + 3) 9 = true ∧ admits (maxList0 + 17) 9 = false := by decide +kernel
theorem rates_by_level : queryTags.map Lvm6.Whir.queryCut = queryThresholds := by decide +kernel
theorem late_exact : queryThresholdOK 13 9 189758 23 751 396756592256 = true ∧
    queryThresholdOK 13 9 189758 23 751 396756592257 = false ∧
    queryThresholdOK 8 13 24777 16 0 329357680926 = true ∧
    queryThresholdOK 8 13 24777 16 0 329357680927 = false := by decide +kernel
end Lvm6.Compact34
