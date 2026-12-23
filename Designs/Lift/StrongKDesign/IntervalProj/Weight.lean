import Mathlib

/-!
# The exponential weight of the interval projections: comparison with matchings of blocks

The setting is a C*-algebra `𝒜` (the operators on the Hilbert space of matrices) with a projection `E A` for every set `A`
of sites (`TwirlFam`): larger sets absorb smaller ones and disjoint sets commute.

**The decomposition.** A list of disjoint blocks of sites is read from left to right. A run starts at a block, without a
condition on this block alone. When the next block `A` is added to the run, whose sites so far are `P`, either invariance
persists, with projection `E (P ∪ A)`, or it fails, with projection `h - E (P ∪ A)`, where `h` is the projection of the
run so far. After a failure a new run starts at the block after `A`. `wRun β T L h P` is the sum of all products of these
projections over the blocks `L`, weighted by `β ^ (number of failures)`; the operator `T` acts on the sites to the right.
`wBlk β T L` is the sum for a run that starts at the first block of `L`.

**The comparison.** `zBlk z T L` is the sum over all matchings of adjacent pairs of blocks of
`∏ z (1 - E (A ∪ A'))`. The theorem is `wBlk (1 + α) T L ≤ zBlk (4 α) T' L` if `T ≤ T'` and if
`‖E (P ∪ A) E (A ∪ A') - E (P ∪ A ∪ A')‖ ≤ 1/5` for all blocks `A`.

## Main results

* `failure_le`: the projection of a failure is at most `3 h' (1 - E (A ∪ A')) + (h' - h) / 8`, where `h'` and `h` are the
  projections of the run before the last two blocks were added.
* `wRun_le`: the comparison for a run in progress. It carries the term `(α / 7) (h' - h)`, which pays for the second
  term of `failure_le` in the next step.
* `wBlk_le_zBlk`: the comparison.
-/

noncomputable section

namespace StrongKDesign

namespace IntervalProj

/-! ## Order in a C*-algebra -/

section Order

theorem proj_mul_comm_of {R : Type*} [Semiring R] [StarRing R] {p r : R} (hp : IsStarProjection p)
    (hr : IsStarProjection r) (h : p * r = r) : r * p = r := by
  have := congrArg star h
  rwa [star_mul, hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] at this

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-- Multiplication by a positive element that commutes with the difference preserves the order. -/
theorem mul_le_mul_of_commute {a b c : 𝒜} (h : a ≤ b) (hc : 0 ≤ c) (hcomm : Commute (b - a) c) :
    a * c ≤ b * c := by
  have := hcomm.mul_nonneg (sub_nonneg.2 h) hc
  rwa [sub_mul, sub_nonneg] at this

/-- The same with the common factor on the left. -/
theorem mul_le_mul_of_commute_left {a b c : 𝒜} (h : a ≤ b) (hc : 0 ≤ c) (hcomm : Commute c (b - a)) :
    c * a ≤ c * b := by
  have := hcomm.mul_nonneg hc (sub_nonneg.2 h)
  rwa [mul_sub, sub_nonneg] at this

theorem proj_sub_nonneg {p r : 𝒜} (hp : IsStarProjection p) (hr : IsStarProjection r) (h : p * r = r) :
    0 ≤ p - r := by
  have h' : r * p = r := by
    have := congrArg star h
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hr.isSelfAdjoint.star_eq] at this
  exact sub_nonneg.2 (hr.le_of_mul_eq_left hp h')

/-- **One failure.** `h' ≥ h ≥ g` are projections, `e` is a projection with `g ≤ e` that commutes with `h'`, and
`‖h e - g‖ ≤ 1/5`. Then `h - g ≤ 3 h' (1 - e) + (h' - h) / 8`. -/
theorem failure_le {h' h g e : 𝒜} (ph' : IsStarProjection h') (ph : IsStarProjection h) (pg : IsStarProjection g)
    (pe : IsStarProjection e) (hh' : h' * h = h) (hg : h * g = g) (heg : e * g = g) (hc : Commute h' e)
    (hθ : ‖h * e - g‖ ≤ 1 / 5) :
    h - g ≤ (3 : ℝ) • (h' * (1 - e)) + (1 / 8 : ℝ) • (h' - h) := by
  have hgh : g * h = g := proj_mul_comm_of ph pg hg
  have hge : g * e = g := proj_mul_comm_of pe pg heg
  have hhh' : h * h' = h := proj_mul_comm_of ph' ph hh'
  have hg' : h' * g = g := by rw [← hg, ← mul_assoc, hh']
  have hgh' : g * h' = g := proj_mul_comm_of ph' pg hg'
  have pD : IsStarProjection (h - g) := pg.sub_of_mul_eq_left ph hgh
  have pN : IsStarProjection (h' - g) := pg.sub_of_mul_eq_left ph' hgh'
  set D := h - g with hD
  have hDe : D * e = h * e - g := by rw [hD, sub_mul, hge]
  have hDg : D * g = 0 := by rw [hD, sub_mul, hg, pg.isIdempotentElem.eq, sub_self]
  have hDh' : D * h' = D := by rw [hD, sub_mul, hhh', hgh']
  have hDN : D * e * (h' - g) = D * e := by
    rw [mul_sub, mul_assoc D e h', ← hc.eq, ← mul_assoc, hDh', mul_assoc D e g, heg, hDg, sub_zero]
  have hstar : star (D * e) = e * D := by
    rw [star_mul, pe.isSelfAdjoint.star_eq, pD.isSelfAdjoint.star_eq]
  -- the part inside `e`
  have h1 : e * D * e ≤ (1 / 25 : ℝ) • (h' - g) := by
    have e1 : e * D * e = star (h' - g) * (star (D * e) * (D * e)) * (h' - g) := by
      have e2 : star (h' - g) * star (D * e) = star (D * e) := by rw [← star_mul, hDN]
      calc e * D * e = e * D * (D * e) := by
            rw [← mul_assoc (e * D) D e, mul_assoc e D D, pD.isIdempotentElem.eq]
        _ = star (h' - g) * star (D * e) * (D * e * (h' - g)) := by rw [e2, hDN, hstar]
        _ = _ := by simp only [mul_assoc]
    have e3 : star (D * e) * (D * e) ≤ algebraMap ℝ 𝒜 (1 / 25) := by
      refine (CStarAlgebra.star_mul_le_algebraMap_norm_sq (D * e)).trans ?_
      refine algebraMap_mono 𝒜 ?_
      have h0 := norm_nonneg (h * e - g)
      rw [hDe]
      nlinarith
    rw [e1]
    refine (star_left_conjugate_le_conjugate e3 (h' - g)).trans (le_of_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, pN.isSelfAdjoint.star_eq,
      pN.isIdempotentElem.eq]
  -- the part outside `e`
  have pq : IsStarProjection (1 - e) := pe.one_sub
  have h2 : (1 - e) * D * (1 - e) ≤ h' * (1 - e) := by
    have hDle : D ≤ h' := by
      refine pD.le_of_mul_eq_left ph' hDh'
    have := star_left_conjugate_le_conjugate hDle (1 - e)
    rw [pq.isSelfAdjoint.star_eq] at this
    refine this.trans (le_of_eq ?_)
    have hc' : Commute h' (1 - e) := (Commute.one_right h').sub_right hc
    rw [← hc'.eq, mul_assoc, pq.isIdempotentElem.eq]
  -- splitting
  have h3 : D ≤ (2 : ℝ) • (e * D * e) + (2 : ℝ) • ((1 - e) * D * (1 - e)) := by
    have hpos : 0 ≤ star (2 * e - 1) * D * (2 * e - 1) := star_left_conjugate_nonneg pD.nonneg _
    have hs : star (2 * e - 1) = 2 * e - 1 := by
      rw [star_sub, star_mul, star_one, pe.isSelfAdjoint.star_eq, star_ofNat]
      exact congrArg (· - 1) (Commute.ofNat_right e 2).eq
    rw [hs] at hpos
    rw [← sub_nonneg]
    refine hpos.trans (le_of_eq ?_)
    rw [two_smul, two_smul]
    noncomm_ring
  have h4 : D ≤ (2 / 25 : ℝ) • (h' - g) + (2 : ℝ) • (h' * (1 - e)) := by
    refine h3.trans (add_le_add ?_ (smul_le_smul_of_nonneg_left h2 (by norm_num)))
    refine (smul_le_smul_of_nonneg_left h1 (by norm_num)).trans (le_of_eq ?_)
    rw [smul_smul]
    norm_num
  have hN : h' - g = (h' - h) + D := by rw [hD]; abel
  have hc' : Commute h' (1 - e) := (Commute.one_right h').sub_right hc
  have p1 : 0 ≤ h' * (1 - e) := hc'.mul_nonneg ph'.nonneg pq.nonneg
  have p2 : 0 ≤ h' - h := proj_sub_nonneg ph' ph hh'
  have h5 : (23 / 25 : ℝ) • D ≤ (2 / 25 : ℝ) • (h' - h) + (2 : ℝ) • (h' * (1 - e)) := by
    rw [hN, smul_add] at h4
    have := sub_le_sub_right h4 ((2 / 25 : ℝ) • D)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · conv_rhs => rw [← one_smul ℝ D, smul_smul, ← sub_smul]
      norm_num
    · abel
  have h6 := smul_le_smul_of_nonneg_left h5 (show (0 : ℝ) ≤ 25 / 23 by norm_num)
  rw [smul_smul, smul_add, smul_smul, smul_smul] at h6
  norm_num at h6
  refine h6.trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · exact smul_le_smul_of_nonneg_right (by norm_num) p1
  · exact smul_le_smul_of_nonneg_right (by norm_num) p2

end Order

/-! ## Families of twirls -/

section Algebra

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*}

/-- Projections `E A` indexed by sets of sites: larger sets absorb smaller ones, disjoint sets commute. -/
structure TwirlFam (E : Finset V → 𝒜) : Prop where
  proj : ∀ A, IsStarProjection (E A)
  absorb : ∀ {A B}, A ⊆ B → E A * E B = E B
  comm : ∀ {A B}, Disjoint A B → Commute (E A) (E B)

variable {E : Finset V → 𝒜}

/-- `X` commutes with the twirls of all sets disjoint from `U`. -/
def Loc (E : Finset V → 𝒜) (U : Finset V) (X : 𝒜) : Prop := ∀ R, Disjoint U R → Commute X (E R)

namespace Loc

variable {U U' : Finset V} {X Y : 𝒜}

theorem mono (h : Loc E U X) (hU : U ⊆ U') : Loc E U' X := fun R hR => h R (Finset.disjoint_of_subset_left hU hR)

theorem one : Loc E U 1 := fun _ _ => Commute.one_left _

theorem mul (hX : Loc E U X) (hY : Loc E U Y) : Loc E U (X * Y) := fun R hR => (hX R hR).mul_left (hY R hR)

theorem add (hX : Loc E U X) (hY : Loc E U Y) : Loc E U (X + Y) := fun R hR => (hX R hR).add_left (hY R hR)

theorem sub (hX : Loc E U X) (hY : Loc E U Y) : Loc E U (X - Y) := fun R hR => (hX R hR).sub_left (hY R hR)

theorem smul (hX : Loc E U X) (c : ℝ) : Loc E U (c • X) := fun R hR => (hX R hR).smul_left c

theorem zero : Loc E U 0 := fun _ _ => Commute.zero_left _

end Loc

theorem TwirlFam.loc (hE : TwirlFam E) (A : Finset V) : Loc E A (E A) := fun _ hR => hE.comm hR

theorem TwirlFam.absorb' (hE : TwirlFam E) {A B : Finset V} (h : A ⊆ B) : E B * E A = E B :=
  proj_mul_comm_of (hE.proj A) (hE.proj B) (hE.absorb h)

variable [DecidableEq V]

/-- The sites of a list of blocks and of the rest `UT`. -/
def un (UT : Finset V) : List (Finset V) → Finset V
  | [] => UT
  | A :: L => A ∪ un UT L

/-- The blocks satisfy `good`, are pairwise disjoint, and are disjoint from `UT`. -/
def BlkChain (good : Finset V → Prop) (UT : Finset V) : List (Finset V) → Prop
  | [] => True
  | A :: L => good A ∧ Disjoint A (un UT L) ∧ BlkChain good UT L

/-! ## The weighted sum over failure positions -/

variable (E)

/-- The weighted sum of all continuations of a run with projection `h` and sites `P` over the blocks of the list. -/
def wRun (β : ℝ) (T : 𝒜) : List (Finset V) → 𝒜 → Finset V → 𝒜
  | [], h, _ => h * T
  | [A], h, P => E (P ∪ A) * T + β • ((h - E (P ∪ A)) * T)
  | A :: A' :: L, h, P => wRun β T (A' :: L) (E (P ∪ A)) (P ∪ A) + β • ((h - E (P ∪ A)) * wRun β T L 1 A')

/-- The weighted sum for a run that starts at the first block. -/
def wBlk (β : ℝ) (T : 𝒜) : List (Finset V) → 𝒜
  | [] => T
  | A :: L => wRun E β T L 1 A

theorem wRun_cons (β : ℝ) (T : 𝒜) (A : Finset V) (L : List (Finset V)) (h : 𝒜) (P : Finset V) :
    wRun E β T (A :: L) h P =
      wRun E β T L (E (P ∪ A)) (P ∪ A) + β • ((h - E (P ∪ A)) * wBlk E β T L) := by
  cases L <;> rfl

/-- The sum over the matchings of adjacent pairs of blocks. -/
def zBlk (z : ℝ) (T : 𝒜) : List (Finset V) → 𝒜
  | [] => T
  | [_] => T
  | A :: A' :: L => zBlk z T (A' :: L) + z • ((1 - E (A ∪ A')) * zBlk z T L)

/-- The part of `zBlk (A :: L)` in which `A` is matched. -/
def zPair (z : ℝ) (T : 𝒜) (A : Finset V) : List (Finset V) → 𝒜
  | [] => 0
  | A' :: L => (1 - E (A ∪ A')) * zBlk E z T L

theorem zBlk_cons (z : ℝ) (T : 𝒜) (A : Finset V) (L : List (Finset V)) :
    zBlk E z T (A :: L) = zBlk E z T L + z • zPair E z T A L := by
  cases L
  · simp [zBlk, zPair]
  · rfl

variable {E}

theorem un_subset_cons (UT : Finset V) (A : Finset V) (L : List (Finset V)) : un UT L ⊆ un UT (A :: L) :=
  Finset.subset_union_right

theorem subset_un_cons (UT : Finset V) (A : Finset V) (L : List (Finset V)) : A ⊆ un UT (A :: L) :=
  Finset.subset_union_left

omit [DecidableEq V] in
theorem loc_one_sub (hE : TwirlFam E) (A : Finset V) : Loc E A (1 - E A) := Loc.one.sub (hE.loc A)

theorem zBlk_loc (hE : TwirlFam E) {z : ℝ} {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) :
    ∀ L, Loc E (un UT L) (zBlk E z T L)
  | [] => hT
  | [A] => hT.mono (un_subset_cons UT A [])
  | A :: A' :: L => by
    refine ((zBlk_loc hE hT (A' :: L)).mono (un_subset_cons UT A _)).add (Loc.smul (Loc.mul ?_ ?_) z)
    · refine (loc_one_sub hE (A ∪ A')).mono (Finset.union_subset (subset_un_cons UT A _) ?_)
      exact (subset_un_cons UT A' L).trans (un_subset_cons UT A _)
    · exact (zBlk_loc hE hT L).mono ((un_subset_cons UT A' L).trans (un_subset_cons UT A _))

end Algebra

/-! ## Commuting with a run -/

section Family

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {V : Type*} {E : Finset V → 𝒜}

/-- `h` is the projection of a run with sites `P`: `E P`, or `1` if there is no condition on `P`. -/
def IsTw (E : Finset V → 𝒜) (P : Finset V) (h : 𝒜) : Prop := h = 1 ∨ h = E P

theorem IsTw.proj (hE : TwirlFam E) {P : Finset V} {h : 𝒜} (hh : IsTw E P h) : IsStarProjection h := by
  rcases hh with rfl | rfl
  · exact IsStarProjection.one _
  · exact hE.proj P

theorem IsTw.loc (hE : TwirlFam E) {P : Finset V} {h : 𝒜} (hh : IsTw E P h) : Loc E P h := by
  rcases hh with rfl | rfl
  · exact Loc.one
  · exact hE.loc P

theorem IsTw.below (hE : TwirlFam E) {P R : Finset V} {h : 𝒜} (hh : IsTw E P h) (hR : P ⊆ R) : h * E R = E R := by
  rcases hh with rfl | rfl
  · exact one_mul _
  · exact hE.absorb hR

theorem IsTw.commute {P U : Finset V} {h X : 𝒜} (hh : IsTw E P h) (hX : Loc E U X) (hd : Disjoint U P) :
    Commute h X := by
  rcases hh with rfl | rfl
  · exact Commute.one_left X
  · exact (hX P hd).symm

variable [DecidableEq V]

theorem wRun_loc (hE : TwirlFam E) {β : ℝ} {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) :
    ∀ (L : List (Finset V)) (h : 𝒜) (P : Finset V), Loc E P h → Loc E (P ∪ un UT L) (wRun E β T L h P)
  | [], h, P, hh => (hh.mono Finset.subset_union_left).mul (hT.mono Finset.subset_union_right)
  | [A], h, P, hh => by
    have h1 : Loc E (P ∪ un UT [A]) (E (P ∪ A)) :=
      (hE.loc _).mono (Finset.union_subset_union_right (subset_un_cons UT A []))
    have h2 : Loc E (P ∪ un UT [A]) T := hT.mono ((un_subset_cons UT A []).trans Finset.subset_union_right)
    exact (h1.mul h2).add ((((hh.mono Finset.subset_union_left).sub h1).mul h2).smul β)
  | A :: A' :: L, h, P, hh => by
    have h1 : Loc E (P ∪ un UT (A :: A' :: L)) (E (P ∪ A)) :=
      (hE.loc _).mono (Finset.union_subset_union_right (subset_un_cons UT A _))
    have h2 := wRun_loc hE (β := β) hT (A' :: L) (E (P ∪ A)) (P ∪ A) (hE.loc _)
    have h3 := wRun_loc hE (β := β) hT L 1 A' Loc.one
    refine (h2.mono ?_).add ((((hh.mono Finset.subset_union_left).sub h1).mul (h3.mono ?_)).smul β)
    · rw [Finset.union_assoc]
      exact subset_rfl
    · exact (un_subset_cons UT A (A' :: L)).trans Finset.subset_union_right

theorem wBlk_loc (hE : TwirlFam E) {β : ℝ} {T : 𝒜} {UT : Finset V} (hT : Loc E UT T) (L : List (Finset V)) :
    Loc E (un UT L) (wBlk E β T L) := by
  cases L with
  | nil => exact hT
  | cons A L => exact wRun_loc hE hT L 1 A Loc.one

/-- The state of a run: `h` is the projection of the run with sites `P ∪ A`, `A` the last block, and `h'` the projection
before `A` was added. -/
structure RunState (E : Finset V → 𝒜) (h' h : 𝒜) (P A : Finset V) : Prop where
  tw' : IsTw E P h'
  tw : IsTw E (P ∪ A) h
  le : h' * h = h
  disj : Disjoint P A
  glue : ∀ A', Disjoint (P ∪ A) A' → ‖h * E (A ∪ A') - E (P ∪ A ∪ A')‖ ≤ 1 / 5

theorem RunState.start (E : Finset V → 𝒜) (A : Finset V) : RunState E 1 1 ∅ A where
  tw' := Or.inl rfl
  tw := Or.inl rfl
  le := one_mul _
  disj := Finset.disjoint_empty_left A
  glue A' _ := by
    rw [one_mul, Finset.empty_union, sub_self, norm_zero]
    norm_num

/-- The gluing hypothesis: two runs that overlap in a good block. -/
def GlueHyp (E : Finset V → 𝒜) (good : Finset V → Prop) : Prop :=
  ∀ P A A', good A → Disjoint P A → Disjoint (P ∪ A) A' → ‖E (P ∪ A) * E (A ∪ A') - E (P ∪ A ∪ A')‖ ≤ 1 / 5

theorem RunState.next (hE : TwirlFam E) {good : Finset V → Prop} (hglue : GlueHyp E good)
    {h' h : 𝒜} {P A A' : Finset V} (hs : RunState E h' h P A) (hA' : good A') (hd : Disjoint (P ∪ A) A') :
    RunState E h (E (P ∪ A ∪ A')) (P ∪ A) A' where
  tw' := hs.tw
  tw := Or.inr rfl
  le := hs.tw.below hE Finset.subset_union_left
  disj := hd
  glue A'' hA'' := hglue (P ∪ A) A' A'' hA' hd hA''

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜]

omit [DecidableEq V] in
/-- A pair of blocks times the matchings of the rest is nonnegative. -/
theorem one_sub_mul_nonneg (hE : TwirlFam E) {A U : Finset V} {X : 𝒜} (hX : Loc E U X) (hX0 : 0 ≤ X)
    (hd : Disjoint U A) : 0 ≤ (1 - E A) * X :=
  ((Commute.one_right _).sub_right (hX A hd)).symm.mul_nonneg (hE.proj _).one_sub_nonneg hX0

theorem zBlk_nonneg (hE : TwirlFam E) {good : Finset V → Prop} {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V}
    (hT : Loc E UT T) (hT0 : 0 ≤ T) : ∀ L, BlkChain good UT L → 0 ≤ zBlk E z T L
  | [], _ => hT0
  | [_], _ => hT0
  | A :: A' :: L, hL => by
    refine add_nonneg (zBlk_nonneg hE hz hT hT0 (A' :: L) hL.2.2) (smul_nonneg hz ?_)
    refine one_sub_mul_nonneg hE (zBlk_loc hE hT L) (zBlk_nonneg hE hz hT hT0 L hL.2.2.2.2) ?_
    rw [disjoint_comm, Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_right (un_subset_cons UT A' L) hL.2.1, hL.2.2.2.1⟩

theorem zPair_nonneg (hE : TwirlFam E) {good : Finset V → Prop} {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V}
    (hT : Loc E UT T) (hT0 : 0 ≤ T) (A : Finset V) {L : List (Finset V)} (hL : BlkChain good UT L)
    (hA : Disjoint A (un UT L)) : 0 ≤ zPair E z T A L := by
  cases L with
  | nil => exact le_rfl
  | cons A' L =>
    refine one_sub_mul_nonneg hE (zBlk_loc hE hT L) (zBlk_nonneg hE hz hT hT0 L hL.2.2) ?_
    rw [disjoint_comm, Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_right (un_subset_cons UT A' L) hA, hL.2.1⟩

theorem zBlk_le_cons (hE : TwirlFam E) {good : Finset V → Prop} {z : ℝ} (hz : 0 ≤ z) {T : 𝒜} {UT : Finset V}
    (hT : Loc E UT T) (hT0 : 0 ≤ T) {A : Finset V} {L : List (Finset V)} (hL : BlkChain good UT (A :: L)) :
    zBlk E z T L ≤ zBlk E z T (A :: L) := by
  rw [zBlk_cons]
  exact le_add_of_nonneg_right (smul_nonneg hz (zPair_nonneg hE hz hT hT0 A hL.2.2 hL.2.1))

/-! ## The comparison -/

/-- **The comparison for a run in progress.** -/
theorem wRun_le (hE : TwirlFam E) {good : Finset V → Prop} (hglue : GlueHyp E good)
    {α : ℝ} (hα : 0 ≤ α) {T T' : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT' : Loc E UT T') (hT0 : 0 ≤ T')
    (hTT : T ≤ T') :
    ∀ (m : ℕ) (L : List (Finset V)), L.length ≤ m → ∀ (h' h : 𝒜) (P A : Finset V), RunState E h' h P A →
      BlkChain good UT L → Disjoint (P ∪ A) (un UT L) →
      wRun E (1 + α) T L h (P ∪ A) ≤ h * zBlk E (4 * α) T' L + (4 * α) • (h' * zPair E (4 * α) T' A L) +
        (α / 7) • ((h' - h) * zBlk E (4 * α) T' L) := by
  have hz : 0 ≤ 4 * α := by positivity
  intro m
  induction m with
  | zero =>
    intro L hL h' h P A hs _ hd
    obtain rfl : L = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hL)
    have hc : ∀ {X}, Loc E UT X → Commute h X := fun hX => hs.tw.commute hX hd.symm
    have hc' : ∀ {X}, Loc E UT X → Commute h' X := fun hX =>
      hs.tw'.commute hX (Finset.disjoint_of_subset_right Finset.subset_union_left hd.symm)
    have h1 : h * T ≤ h * T' :=
      mul_le_mul_of_commute_left hTT (hs.tw.proj hE).nonneg (hc (hT'.sub hT))
    have h2 : 0 ≤ (h' - h) * T' :=
      ((hc' hT').sub_left (hc hT')).mul_nonneg (proj_sub_nonneg (hs.tw'.proj hE) (hs.tw.proj hE) hs.le) hT0
    show h * T ≤ h * T' + (4 * α) • (h' * 0) + (α / 7) • ((h' - h) * T')
    rw [mul_zero, smul_zero, add_zero]
    exact h1.trans (le_add_of_nonneg_right (smul_nonneg (by positivity) h2))
  | succ m ih =>
    intro L hL h' h P A hs hch hd
    match L, hL, hch, hd with
    | [], _, _, hd => exact ih [] (Nat.zero_le _) h' h P A hs trivial hd
    | A' :: L, hL, hch, hd =>
      have hL' : L.length ≤ m := Nat.le_of_succ_le_succ hL
      have hdA : Disjoint (P ∪ A) A' := Finset.disjoint_of_subset_right (subset_un_cons UT A' L) hd
      have hdL : Disjoint (P ∪ A) (un UT L) := Finset.disjoint_of_subset_right (un_subset_cons UT A' L) hd
      have hdL' : Disjoint (P ∪ A ∪ A') (un UT L) := Finset.disjoint_union_left.2 ⟨hdL, hch.2.1⟩
      have hs' := hs.next hE hglue hch.1 hdA
      set Z := zBlk E (4 * α) T' with hZ
      set g := E (P ∪ A ∪ A') with hg
      have hZloc : Loc E (un UT L) (Z L) := zBlk_loc hE hT' L
      have hZ0 : 0 ≤ Z L := zBlk_nonneg hE hz hT' hT0 L hch.2.2
      have hZle : Z L ≤ Z (A' :: L) := zBlk_le_cons hE hz hT' hT0 hch
      -- the sum after the failure
      have hW : wBlk E (1 + α) T L ≤ Z L := by
        cases L with
        | nil => exact hTT
        | cons A'' L =>
          have h0 := ih L ((Nat.le_succ _).trans hL') 1 1 ∅ A'' (RunState.start E A'') hch.2.2.2.2
            (by rw [Finset.empty_union]; exact hch.2.2.2.1)
          rw [Finset.empty_union, one_mul, one_mul, sub_self, zero_mul, smul_zero, add_zero, ← zBlk_cons] at h0
          exact h0
      have pD : 0 ≤ h - g := proj_sub_nonneg (hs.tw.proj hE) (hE.proj _) hs'.le
      have cg : ∀ {X}, Loc E (un UT L) X → Commute g X := fun hX => (hX _ hdL'.symm).symm
      have ch : ∀ {X}, Loc E (un UT L) X → Commute h X := fun hX => hs.tw.commute hX hdL.symm
      have hdP : Disjoint (un UT L) P := Finset.disjoint_of_subset_right Finset.subset_union_left hdL.symm
      have ch' : ∀ {X}, Loc E (un UT L) X → Commute h' X := fun hX => hs.tw'.commute hX hdP
      have h1 := ih L hL' h g (P ∪ A) A' hs' hch.2.2 hdL'
      have h2 : (h - g) * wBlk E (1 + α) T L ≤ (h - g) * Z L :=
        mul_le_mul_of_commute_left hW pD (((ch (hZloc.sub (wBlk_loc hE hT L))).sub_left
          (cg (hZloc.sub (wBlk_loc hE hT L)))))
      -- the cost of the failure
      have hAA : Disjoint P (A ∪ A') := by
        rw [Finset.disjoint_union_right]
        exact ⟨hs.disj, Finset.disjoint_of_subset_left Finset.subset_union_left hdA⟩
      have hAAL : Disjoint (un UT L) (A ∪ A') := by
        rw [Finset.disjoint_union_right]
        exact ⟨(Finset.disjoint_of_subset_left Finset.subset_union_right hdL).symm, hch.2.1.symm⟩
      have hce : Commute h' (E (A ∪ A')) := hs.tw'.commute (hE.loc _) hAA.symm
      have hsub : A ∪ A' ⊆ P ∪ A ∪ A' := Finset.union_subset_union_left Finset.subset_union_right
      have h3 := failure_le (hs.tw'.proj hE) (hs.tw.proj hE) (hE.proj (P ∪ A ∪ A')) (hE.proj (A ∪ A')) hs.le
        hs'.le (hE.absorb hsub) hce (hs.glue A' hdA)
      have ce : Commute (E (A ∪ A')) (Z L) := (hZloc _ hAAL).symm
      have h4 : (h - g) * Z L ≤ (3 : ℝ) • (h' * ((1 - E (A ∪ A')) * Z L)) + (1 / 8 : ℝ) • ((h' - h) * Z L) := by
        refine (mul_le_mul_of_commute h3 hZ0 ?_).trans (le_of_eq ?_)
        · refine Commute.sub_left (Commute.add_left (Commute.smul_left ?_ _) (Commute.smul_left ?_ _)) ?_
          · exact (ch' hZloc).mul_left ((Commute.one_left _).sub_left ce)
          · exact (ch' hZloc).sub_left (ch hZloc)
          · exact (ch hZloc).sub_left (cg hZloc)
        · rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
      have h5 : (h' - h) * Z L ≤ (h' - h) * Z (A' :: L) := by
        have hloc : Loc E (un UT (A' :: L)) (Z (A' :: L) - Z L) :=
          (zBlk_loc hE hT' (A' :: L)).sub (hZloc.mono (un_subset_cons UT A' L))
        refine mul_le_mul_of_commute_left hZle (proj_sub_nonneg (hs.tw'.proj hE) (hs.tw.proj hE) hs.le) ?_
        refine Commute.sub_left ?_ (hs.tw.commute hloc hd.symm)
        exact hs.tw'.commute hloc (Finset.disjoint_of_subset_right Finset.subset_union_left hd.symm)
      have p4 : 0 ≤ h' * ((1 - E (A ∪ A')) * Z L) := by
        refine Commute.mul_nonneg (hs.tw'.proj hE).nonneg ?_ ?_
        · exact one_sub_mul_nonneg hE hZloc hZ0 hAAL
        · exact ((Commute.one_right _).sub_right hce).mul_right (ch' hZloc)
      have hcons : Z (A' :: L) = Z L + (4 * α) • zPair E (4 * α) T' A' L := zBlk_cons _ _ _ _ _
      rw [wRun_cons, hcons]
      show _ ≤ h * (Z L + (4 * α) • zPair E (4 * α) T' A' L) + (4 * α) • (h' * ((1 - E (A ∪ A')) * Z L)) +
        (α / 7) • ((h' - h) * (Z L + (4 * α) • zPair E (4 * α) T' A' L))
      rw [hcons] at h5
      calc _ ≤ g * Z L + (4 * α) • (h * zPair E (4 * α) T' A' L) + (α / 7) • ((h - g) * Z L) +
            (1 + α) • ((h - g) * Z L) :=
            add_le_add h1 (smul_le_smul_of_nonneg_left h2 (by positivity))
        _ = h * (Z L + (4 * α) • zPair E (4 * α) T' A' L) + (α * 8 / 7) • ((h - g) * Z L) := by
            rw [mul_add, mul_smul_comm, sub_mul h g (Z L)]
            module
        _ ≤ h * (Z L + (4 * α) • zPair E (4 * α) T' A' L) + (α * 8 / 7) •
            ((3 : ℝ) • (h' * ((1 - E (A ∪ A')) * Z L)) + (1 / 8 : ℝ) • ((h' - h) * Z L)) :=
            add_le_add_right (smul_le_smul_of_nonneg_left h4 (by positivity)) _
        _ = h * (Z L + (4 * α) • zPair E (4 * α) T' A' L) + ((24 / 7 * α) • (h' * ((1 - E (A ∪ A')) * Z L)) +
            (α / 7) • ((h' - h) * Z L)) := by
            rw [smul_add, smul_smul, smul_smul]
            congr 3 <;> ring_nf
        _ ≤ h * (Z L + (4 * α) • zPair E (4 * α) T' A' L) + ((4 * α) • (h' * ((1 - E (A ∪ A')) * Z L)) +
            (α / 7) • ((h' - h) * (Z L + (4 * α) • zPair E (4 * α) T' A' L))) := by
            refine add_le_add_right (add_le_add ?_ (smul_le_smul_of_nonneg_left h5 (by positivity))) _
            exact smul_le_smul_of_nonneg_right (by linarith) p4
        _ = _ := by rw [add_assoc]

/-- **The comparison**: the exponential weight is at most a sum over matchings of adjacent blocks. -/
theorem wBlk_le_zBlk (hE : TwirlFam E) {good : Finset V → Prop} (hglue : GlueHyp E good)
    {α : ℝ} (hα : 0 ≤ α) {T T' : 𝒜} {UT : Finset V} (hT : Loc E UT T) (hT' : Loc E UT T') (hT0 : 0 ≤ T')
    (hTT : T ≤ T') {L : List (Finset V)} (hL : BlkChain good UT L) :
    wBlk E (1 + α) T L ≤ zBlk E (4 * α) T' L := by
  cases L with
  | nil => exact hTT
  | cons A L =>
    have h0 := wRun_le hE hglue hα hT hT' hT0 hTT L.length L le_rfl 1 1 ∅ A (RunState.start E A) hL.2.2
      (by rw [Finset.empty_union]; exact hL.2.1)
    rw [Finset.empty_union, one_mul, one_mul, sub_self, zero_mul, smul_zero, add_zero, ← zBlk_cons] at h0
    exact h0

end Family

end IntervalProj

end StrongKDesign

end
