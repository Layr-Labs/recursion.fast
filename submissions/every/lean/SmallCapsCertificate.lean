import SmallCapsCertificateGlue
import SmallCapsDescent

namespace Multiproof.SmallCaps

open RecursionFast Lvm6

theorem layeredCertified : CertificateR declared6 submissionLayered :=
  layeredCertifiedWith (@edenLayered_of_ex)

end Multiproof.SmallCaps
