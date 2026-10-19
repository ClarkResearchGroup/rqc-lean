import PcgLean.Cert.Defs

namespace PCG.Cert

set_option maxHeartbeats 0 in
theorem checkJ2 : check caseJ2 40 0 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem checkJ1 : check caseJ1 40 0 1 0 1 = true := by decide +kernel

end PCG.Cert
