import FastRegionBadge
import CombinedDescent
set_option autoImplicit false
namespace Lvm6.FastRegionCert
open RecursionFast Lvm6

def submission : Submission := {CombinedCert.submissionCompact with
  V := VTw.VwithS (Cert.VScU3 Subfield32.Compact.VSBregion)}

theorem submission_eq : submission = CombinedCert.submissionCompact := by
  unfold submission
  rw [Subfield32.Compact.VSBregion_eq]
  rfl

theorem certified : CertificateR XB.declared6B submission := by
  rw [submission_eq]
  exact CombinedCert.certificate
end Lvm6.FastRegionCert
