import Misc.PcgLean.Cert.Defs

namespace PCG.Cert

theorem checkJ2 : check caseJ2 40 0 1 0 1 = true := by decide +kernel

theorem checkJ1 : check caseJ1 40 0 1 0 1 = true := by decide +kernel

end PCG.Cert
