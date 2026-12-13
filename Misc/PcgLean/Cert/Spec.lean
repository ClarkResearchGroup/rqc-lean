import Misc.PcgLean.Cert.Defs
import Misc.PcgLean.Basic

/-!
# Soundness interface for the certificate checker

* `RefOK a` : the reference-log bounds for `a` are valid.
* `TableOK` : the grid-log bounds are valid.
* `Case.Valid` : standing assumptions on a case (all checkable facts about its six rationals).
* `Greal cs s p` : the real function `G2` of `Basic.lean` for the case.
* `BoxOK cs s1 s2 p1 p2` : `G ≥ 0` on the closed box.
-/

open Real Set

namespace PCG.Cert

def RefOK (a : ℚ) : Prop :=
  ((refLo a : ℚ) : ℝ) ≤ Real.log (a : ℝ) ∧ Real.log (a : ℝ) ≤ ((refHi a : ℚ) : ℝ)

def TableOK : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 255 →
    ((lgLo k : ℚ) : ℝ) ≤ Real.log ((k : ℝ) / 256) ∧ Real.log ((k : ℝ) / 256) ≤ ((lgHi k : ℚ) : ℝ)

structure Case.Valid (cs : Case) : Prop where
  th_nn : 0 ≤ cs.th
  C_nn : 0 ≤ cs.C
  as_pos : 0 < cs.as
  as_lt : cs.as < 1
  a0_pos : 0 < cs.a0
  a01 : cs.a0 ≤ cs.a1
  a1_lt : cs.a1 < 1
  asg_pos : 0 < cs.asg
  asg_lt : cs.asg < 1
  cons : (1 - cs.as) * cs.a0 + cs.as * cs.a1 = cs.asg
  ref_as : RefOK cs.as
  ref_as' : RefOK (1 - cs.as)
  ref_a0 : RefOK cs.a0
  ref_a0' : RefOK (1 - cs.a0)
  ref_a1 : RefOK cs.a1
  ref_a1' : RefOK (1 - cs.a1)
  ref_asg : RefOK cs.asg
  ref_asg' : RefOK (1 - cs.asg)

/-- The real function `G` of the case (`G2` from `Basic.lean`). -/
noncomputable def Greal (cs : Case) (s p : ℝ) : ℝ :=
  G2 cs.th cs.C cs.as cs.a0 cs.a1 cs.asg s p

/-- `G ≥ 0` on the closed box `[s1,s2] × [p1,p2]`. -/
def BoxOK (cs : Case) (s1 s2 p1 p2 : ℚ) : Prop :=
  ∀ s : ℝ, (s1 : ℝ) ≤ s → s ≤ (s2 : ℝ) → ∀ p : ℝ, (p1 : ℝ) ≤ p → p ≤ (p2 : ℝ) →
    0 ≤ Greal cs s p

/-- A box inside the unit square. -/
structure InUnit (s1 s2 p1 p2 : ℚ) : Prop where
  s1_nn : 0 ≤ s1
  s12 : s1 ≤ s2
  s2_le : s2 ≤ 1
  p1_nn : 0 ≤ p1
  p12 : p1 ≤ p2
  p2_le : p2 ≤ 1

/-! ## Casts `ℚ → ℝ` -/

lemma cast_tilt (a p : ℚ) : ((Cert.tilt a p : ℚ) : ℝ) = PCG.tilt (a : ℝ) (p : ℝ) := by
  unfold Cert.tilt PCG.tilt; push_cast; rfl

lemma cast_sig (cs : Case) (s p : ℚ) :
    ((sig cs s p : ℚ) : ℝ) = (1 - (s : ℝ)) * PCG.tilt (cs.a0 : ℝ) (p : ℝ)
      + (s : ℝ) * PCG.tilt (cs.a1 : ℝ) (p : ℝ) := by
  unfold sig; push_cast; rw [cast_tilt, cast_tilt]

end PCG.Cert
