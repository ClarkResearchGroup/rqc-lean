import Designs.Weak.Relative.SecondMoments.ChannelComparison

/-!
# Completely positive bounds that keep the untouched sites

For a random schedule `X` let `u` be the number of sites that a schedule leaves untouched, `K` its label chain and
`λ = twirlConst q = q² (q² + 1)/2`.

* `momentLe_of_untouched`: if the mean of `λ^u K(σ, τ)` is at most `b` times the Haar value, for labels of equal parity,
  then the two-copy channel of `X` is at most `b` times the Haar channel.
* `momentGe_of_untouched`: if the mean of `(2 - λ^u) K(σ, τ)` is at least `a` times the Haar value, then the channel is
  at least `a` times the Haar channel.

Unlike `momentLe_append_of_kernel`, these two bounds put no condition on where the untouched sites come from.

The first bound holds for every schedule separately: the twirl of all sites commutes with the channel `Φ` of the
schedule (`allTwirl_comp_schedMoment`), so `Φ ≤ λ^u (twirl of all sites) ∘ Φ` is a bound by the measure-and-prepare map
with weights `λ^u K`. The second one is trivial if some site is untouched, since then `2 - λ^u ≤ 0`, and an equality if
none is.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace BlockEquilibration.Collision.RandomEdges

open StrongDesign

variable {n q : ℕ}

/-! ## The completely positive order -/

theorem cp_add {L M : OpMap n q} (hL : IsCPMap L) (hM : IsCPMap M) : IsCPMap (L + M) := by
  intro R _ _ X hX
  have h : ancillaExt (L + M) X = ancillaExt L X + ancillaExt M X := rfl
  rw [h]
  exact (hL R X hX).add (hM R X hX)

theorem cp_smul {L : OpMap n q} (hL : IsCPMap L) {c : ℝ} (hc : 0 ≤ c) : IsCPMap ((c : ℂ) • L) := by
  intro R _ _ X hX
  have h : ancillaExt ((c : ℂ) • L) X = (c : ℂ) • ancillaExt L X := rfl
  rw [h]
  exact (hL R X hX).smul (by exact_mod_cast hc)

theorem cp_zero : IsCPMap (0 : OpMap n q) := by
  intro R _ _ X _
  have h : ancillaExt (0 : OpMap n q) X = 0 := rfl
  rw [h]
  exact Matrix.PosSemidef.zero

theorem cp_sum {ι : Type*} (s : Finset ι) {L : ι → OpMap n q} (h : ∀ i ∈ s, IsCPMap (L i)) :
    IsCPMap (∑ i ∈ s, L i) :=
  Finset.sum_induction _ _ (fun _ _ => cp_add) cp_zero h

/-! ## Measure-and-prepare maps -/

theorem mpMap_eq (w : Config n → Config n → ℝ) (Z : Op n q) :
    mpMap w Z = ∑ τ, ∑ σ, ((w σ τ : ℂ) * qCoeff τ Z) • Qop σ := rfl

theorem ancillaExt_mpMap_eq {R : Type} (w : Config n → Config n → ℝ) (X : TwoCopyOp n q R) :
    ancillaExt (mpMap w) X = mp X w := by
  ext a b
  simp only [ancillaExt, mpMap_eq, mp, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]

theorem cp_mpMap (hq : 2 ≤ q) {w : Config n → Config n → ℝ} (hw : ∀ σ τ, 0 ≤ w σ τ) :
    IsCPMap (mpMap w : OpMap n q) := by
  intro R _ _ X hX
  rw [ancillaExt_mpMap_eq]
  exact posSemidef_measurePrepare hq w hw hX

theorem mpMap_sub_eq (u v : Config n → Config n → ℝ) :
    (mpMap u - mpMap v : OpMap n q) = mpMap fun σ τ => u σ τ - v σ τ := by
  ext1 Z
  simp only [LinearMap.sub_apply, mpMap_eq, ← Finset.sum_sub_distrib, ← sub_smul, ← sub_mul]
  push_cast
  rfl

theorem mpMap_smul_eq (c : ℝ) (u : Config n → Config n → ℝ) :
    ((c : ℂ) • mpMap u : OpMap n q) = mpMap fun σ τ => c * u σ τ := by
  ext1 Z
  simp only [LinearMap.smul_apply, mpMap_eq, Finset.smul_sum, smul_smul]
  push_cast
  simp only [mul_assoc]

theorem mpMap_sum_eq {ι : Type*} (s : Finset ι) (u : ι → Config n → Config n → ℝ) :
    (∑ i ∈ s, mpMap (u i) : OpMap n q) = mpMap fun σ τ => ∑ i ∈ s, u i σ τ := by
  ext1 Z
  simp only [LinearMap.sum_apply, mpMap_eq, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

/-- The mean over a random schedule of measure-and-prepare maps minus the channel. -/
theorem sum_smul_mpMap_sub (X : RandomSchedule n) (w : List (Edge n) → Config n → Config n → ℝ) :
    ∑ ω, (X.prob ω : ℂ) • ((mpMap (w (X.sched ω)) : OpMap n q) - schedMoment (gateList (X.sched ω))) =
      (mpMap fun σ τ => X.mean fun S => w S σ τ : OpMap n q) - X.channel q := by
  simp only [smul_sub, Finset.sum_sub_distrib, mpMap_smul_eq, mpMap_sum_eq]
  rfl

/-- The channel minus the mean over a random schedule of measure-and-prepare maps. -/
theorem sum_smul_sub_mpMap (X : RandomSchedule n) (w : List (Edge n) → Config n → Config n → ℝ) :
    ∑ ω, (X.prob ω : ℂ) • ((schedMoment (gateList (X.sched ω)) : OpMap n q) - mpMap (w (X.sched ω))) =
      X.channel q - (mpMap fun σ τ => X.mean fun S => w S σ τ : OpMap n q) := by
  simp only [smul_sub, Finset.sum_sub_distrib, mpMap_smul_eq, mpMap_sum_eq]
  rfl

/-! ## The label chain -/

/-- The entries of the kernel of a gate list are nonnegative. -/
theorem kernel_nonneg {r : ℝ} (hr : 1 < r) (R : List (Gate n)) (σ τ : Config n) : 0 ≤ schedKernel r R σ τ := by
  induction R generalizing σ with
  | nil =>
    simp only [schedKernel, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons e R ih =>
    have hk : schedKernel r (e :: R) = gateKernel r e * schedKernel r R := by simp [schedKernel]
    rw [hk, Matrix.mul_apply]
    refine Finset.sum_nonneg fun ρ _ => mul_nonneg ?_ (ih ρ)
    have h1 := (piWeight_pos hr σ).le
    have h2 := (piWeight_pos hr (e.flip σ)).le
    unfold gateKernel
    refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

/-- The rows of the kernel of a gate list sum to one. -/
theorem sum_kernel {r : ℝ} (hr : 1 < r) (R : List (Gate n)) (σ : Config n) : ∑ τ, schedKernel r R σ τ = 1 := by
  have h : piWeight r σ * ∑ τ, schedKernel r R σ τ = piWeight r σ * 1 := by
    rw [mul_one, Finset.mul_sum]
    simp_rw [sched_balance R σ]
    exact sched_stationary hr _ σ
  exact mul_left_cancel₀ (piWeight_pos hr σ).ne' h

/-- Chapman–Kolmogorov for a concatenation. -/
theorem kernel_append (r : ℝ) (R R' : List (Gate n)) (σ τ : Config n) :
    schedKernel r (R ++ R') σ τ = ∑ ρ, schedKernel r R σ ρ * schedKernel r R' ρ τ := by
  have h : schedKernel r (R ++ R') = schedKernel r R * schedKernel r R' := by
    simp [schedKernel, List.prod_append]
  rw [h, Matrix.mul_apply]

/-! ## The twirl of all sites commutes with a circuit -/

/-- The twirl of a site commutes with the channel of a list of gates. -/
theorem siteE_schedMoment_apply (hq : 2 ≤ q) (k : Fin n) (S : List (Gate n)) (Z : Op n q) :
    siteE k (schedMoment S Z) = schedMoment S (siteE k Z) := by
  by_cases ht : ∃ e ∈ S, k = e.fst ∨ k = e.snd
  · have h1 : siteE k (schedMoment S Z) = schedMoment S Z := LinearMap.congr_fun (siteE_schedMoment hq ht) Z
    have h2 : schedMoment S (siteE k Z) = schedMoment S Z := LinearMap.congr_fun (schedMoment_siteE hq ht) Z
    rw [h1, h2]
  · have hS : ∀ e ∈ S, k ≠ e.fst ∧ k ≠ e.snd := fun e he =>
      ⟨fun h => ht ⟨e, he, Or.inl h⟩, fun h => ht ⟨e, he, Or.inr h⟩⟩
    clear ht
    induction S with
    | nil => rfl
    | cons e S ih =>
      have h1 : gateMoment e (siteE k (schedMoment S Z)) = siteE k (gateMoment e (schedMoment S Z)) :=
        LinearMap.congr_fun (gateMoment_comm_siteE hq e (hS e List.mem_cons_self)) (schedMoment S Z)
      have h2 : siteE k (schedMoment S Z) = schedMoment S (siteE k Z) :=
        ih fun e' he' => hS e' (List.mem_cons_of_mem _ he')
      show siteE k (gateMoment e (schedMoment S Z)) = gateMoment e (schedMoment S (siteE k Z))
      rw [← h1, h2]

/-- The twirl of the sites of a list commutes with the channel of a list of gates. -/
theorem foldr_siteE_schedMoment (hq : 2 ≤ q) (S : List (Gate n)) (l : List (Fin n)) (Z : Op n q) :
    (l.foldr (fun k L => siteE k ∘ₗ L) (LinearMap.id : OpMap n q)) (schedMoment S Z) =
      schedMoment S ((l.foldr (fun k L => siteE k ∘ₗ L) (LinearMap.id : OpMap n q)) Z) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show siteE a ((l.foldr (fun k L => siteE k ∘ₗ L) (LinearMap.id : OpMap n q)) (schedMoment S Z)) =
      schedMoment S (siteE a ((l.foldr (fun k L => siteE k ∘ₗ L) (LinearMap.id : OpMap n q)) Z))
    rw [ih, siteE_schedMoment_apply hq]

/-- A circuit followed by the twirl of all sites is the measure-and-prepare map of its label chain. -/
theorem allTwirl_comp_schedMoment (hq : 2 ≤ q) (S : List (Gate n)) :
    allTwirl n q ∘ₗ schedMoment S = mpMap fun σ τ => schedKernel (q : ℝ) S σ τ := by
  rw [← schedMoment_comp_allTwirl hq S]
  exact LinearMap.ext fun Z => foldr_siteE_schedMoment hq S (List.finRange n) Z

/-! ## One schedule -/

theorem two_le_twirlConst (hq : 2 ≤ q) : 2 ≤ twirlConst q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith only [hq2]
  unfold twirlConst
  nlinarith only [h4]

/-- Upper bound for one schedule, by `λ^u` times its label chain. -/
theorem cp_upper (hq : 2 ≤ q) (S : List (Edge n)) :
    IsCPMap ((mpMap fun σ τ => twirlConst q ^ (untouched S).card * schedKernel (q : ℝ) (gateList S) σ τ : OpMap n q) -
      schedMoment (gateList S)) := by
  have h := isCPMap_twirl_sub hq S
  rw [allTwirl_comp_schedMoment hq, mpMap_smul_eq] at h
  exact h

/-- Lower bound for one schedule, by `2 - λ^u` times its label chain. -/
theorem cp_lower (hq : 2 ≤ q) (S : List (Edge n)) :
    IsCPMap ((schedMoment (gateList S) : OpMap n q) -
      mpMap fun σ τ => (2 - twirlConst q ^ (untouched S).card) * schedKernel (q : ℝ) (gateList S) σ τ) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hl := two_le_twirlConst hq
  rcases Finset.eq_empty_or_nonempty (untouched S) with h | h
  · rw [schedMoment_eq_mpMap hq h, mpMap_sub_eq]
    refine cp_mpMap hq fun σ τ => ?_
    rw [h, Finset.card_empty, pow_zero]
    have e : schedKernel (q : ℝ) (gateList S) σ τ - (2 - 1) * schedKernel (q : ℝ) (gateList S) σ τ = 0 := by ring
    exact e.ge
  · have hpow : 2 ≤ twirlConst q ^ (untouched S).card :=
      hl.trans (le_self_pow₀ (by linarith only [hl]) (Finset.card_pos.2 h).ne')
    have h2 : IsCPMap (mpMap fun σ τ =>
        (twirlConst q ^ (untouched S).card - 2) * schedKernel (q : ℝ) (gateList S) σ τ : OpMap n q) :=
      cp_mpMap hq fun σ τ => mul_nonneg (sub_nonneg.2 hpow) (kernel_nonneg hq' _ σ τ)
    have e : (mpMap fun σ τ =>
          (2 - twirlConst q ^ (untouched S).card) * schedKernel (q : ℝ) (gateList S) σ τ : OpMap n q) =
        ((-1 : ℝ) : ℂ) • mpMap fun σ τ =>
          (twirlConst q ^ (untouched S).card - 2) * schedKernel (q : ℝ) (gateList S) σ τ := by
      rw [mpMap_smul_eq]
      refine congrArg mpMap (funext fun σ => funext fun τ => ?_)
      ring
    have key : ∀ A B : OpMap n q, A - ((-1 : ℝ) : ℂ) • B = A + B := fun A B => by
      refine LinearMap.ext fun X => Matrix.ext fun i j => ?_
      show A X i j - ((-1 : ℝ) : ℂ) * B X i j = A X i j + B X i j
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      ring
    exact (congrArg (fun X => IsCPMap ((schedMoment (gateList S) : OpMap n q) - X)) e).mpr
      ((congrArg IsCPMap (key _ _)).mpr (cp_add (isCPMap_schedMoment (gateList S)) h2))

/-! ## Random schedules -/

theorem mean_eq_zero (X : RandomSchedule n) {f : List (Edge n) → ℝ} (h : ∀ S, f S = 0) : X.mean f = 0 := by
  have e : f = fun _ => 0 := funext h
  rw [e]
  exact X.mean_const 0

/-- **Upper side.** If the mean of `λ^u K` is at most `b` times the Haar value, the channel is at most `b` times the
Haar channel. -/
theorem momentLe_of_untouched (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) {b : ℝ}
    (h : ∀ σ τ : Config n, parity σ = parity τ →
      X.mean (fun S => twirlConst q ^ (untouched S).card * schedKernel (q : ℝ) (gateList S) σ τ) ≤
        b * sectorWeight (q : ℝ) τ) : X.MomentLe q b := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [momentLe_iff hn hq]
  have hsum : IsCPMap ((mpMap fun σ τ => X.mean fun S =>
      twirlConst q ^ (untouched S).card * schedKernel (q : ℝ) (gateList S) σ τ : OpMap n q) - X.channel q) := by
    rw [← sum_smul_mpMap_sub X fun S σ τ =>
      twirlConst q ^ (untouched S).card * schedKernel (q : ℝ) (gateList S) σ τ]
    exact cp_sum Finset.univ fun ω _ => cp_smul (cp_upper hq (X.sched ω)) (X.prob_nonneg ω)
  have hrest : IsCPMap ((b : ℂ) • haarMap n q - mpMap fun σ τ => X.mean fun S =>
      twirlConst q ^ (untouched S).card * schedKernel (q : ℝ) (gateList S) σ τ) := by
    rw [haarMap, mpMap_smul_eq, mpMap_sub_eq]
    refine cp_mpMap hq fun σ τ => ?_
    by_cases hst : parity σ = parity τ
    · have e : sectorKernel (q : ℝ) σ τ = sectorWeight (q : ℝ) τ := by
        unfold sectorKernel
        rw [ite_eq_left hst]
      rw [e]
      exact sub_nonneg.2 (h σ τ hst)
    · have e : sectorKernel (q : ℝ) σ τ = 0 := by
        unfold sectorKernel
        rw [ite_eq_right hst]
      have e' : X.mean (fun S => twirlConst q ^ (untouched S).card * schedKernel (q : ℝ) (gateList S) σ τ) = 0 :=
        mean_eq_zero X fun S => by rw [sched_parity hq' _ hst, mul_zero]
      rw [e, e', mul_zero, sub_zero]
  have hall := cp_add hrest hsum
  rw [sub_add_sub_cancel] at hall
  exact hall

/-- **Lower side.** If the mean of `(2 - λ^u) K` is at least `a` times the Haar value, the channel is at least `a` times
the Haar channel. -/
theorem momentGe_of_untouched (hn : 1 ≤ n) (hq : 2 ≤ q) (X : RandomSchedule n) {a : ℝ}
    (h : ∀ σ τ : Config n, parity σ = parity τ → a * sectorWeight (q : ℝ) τ ≤
      X.mean (fun S => (2 - twirlConst q ^ (untouched S).card) * schedKernel (q : ℝ) (gateList S) σ τ)) :
    X.MomentGe q a := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  rw [momentGe_iff hn hq]
  have hsum : IsCPMap (X.channel q - mpMap fun σ τ => X.mean fun S =>
      (2 - twirlConst q ^ (untouched S).card) * schedKernel (q : ℝ) (gateList S) σ τ) := by
    rw [← sum_smul_sub_mpMap X fun S σ τ =>
      (2 - twirlConst q ^ (untouched S).card) * schedKernel (q : ℝ) (gateList S) σ τ]
    exact cp_sum Finset.univ fun ω _ => cp_smul (cp_lower hq (X.sched ω)) (X.prob_nonneg ω)
  have hrest : IsCPMap ((mpMap fun σ τ => X.mean fun S =>
      (2 - twirlConst q ^ (untouched S).card) * schedKernel (q : ℝ) (gateList S) σ τ : OpMap n q) -
        (a : ℂ) • haarMap n q) := by
    rw [haarMap, mpMap_smul_eq, mpMap_sub_eq]
    refine cp_mpMap hq fun σ τ => ?_
    by_cases hst : parity σ = parity τ
    · have e : sectorKernel (q : ℝ) σ τ = sectorWeight (q : ℝ) τ := by
        unfold sectorKernel
        rw [ite_eq_left hst]
      rw [e]
      exact sub_nonneg.2 (h σ τ hst)
    · have e : sectorKernel (q : ℝ) σ τ = 0 := by
        unfold sectorKernel
        rw [ite_eq_right hst]
      have e' : X.mean (fun S => (2 - twirlConst q ^ (untouched S).card) *
          schedKernel (q : ℝ) (gateList S) σ τ) = 0 :=
        mean_eq_zero X fun S => by rw [sched_parity hq' _ hst, mul_zero]
      rw [e, e', mul_zero, sub_zero]
  have hall := cp_add hsum hrest
  rw [sub_add_sub_cancel] at hall
  exact hall

end BlockEquilibration.Collision.RandomEdges

end
