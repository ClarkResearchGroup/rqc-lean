import Designs.TwoCopies.WeightFunction.CutConstants
import Misc.Designs.StrongDesign.RandomEdge.ProofStrong
import Designs.TwoCopies.Criteria.RandomEdgeLyapunov
import Misc.Designs.Sharpenings.RandomEdgeProfileStatement
import Misc.Designs.StrongDesign.RandomEdge.AnnealedLyap

/-!
# Strong 2-designs from i.i.d. edges in terms of the edge-isoperimetric profile: proofs

Proves the Props of `RandomEdgeProfileStatement.lean`; paper proof in `Notes/12_12_random_edge_profile_bound.tex`.

With `ρ = (1 − p)/p` and `p = coefP q`, put `a_0 = 0`, `a_{s+1} = u/(1 − u)` for `u = ρ a_s + (1/2 − ρ) c/φ(s+1)`
(`profSeq`), and `H(s) = ∏_{s ≤ j < n} (1 + a_j)` (`profH`). If `c ≤ φ` then `0 ≤ a_s ≤ 1`, `u ≤ 1/2`,
`∑_{1 ≤ s < n} a_s ≤ c ∑ 1/φ(s)` and `p H(s+1) + (1 − p) H(s−1) − H(s) = −p (1/2 − ρ) (c/φ(s)) H(s)`. So
`F(V) = H(|V|)` on non-absorbed sets is a Lyapunov function for the annealed voter with rate
`1 − p (1/2 − ρ) c = 1 − c/A_q` (`abarFrom_le_of_lyap`), `F ≥ 1` and `F({y}) = H(1) ≤ exp(c S)`.

## Main results (namespace `StrongDesign`)

* `profileAbar : ProfileAbar`.
* `strongDesignRandomEdgeProfile : StrongDesignRandomEdgeProfile`: `profileAbar` with `annAdvantage_le_sum_abar` for
  mixed types; for same types `annAdvantage_same_le` with Theorem R at cut constant `c`.
-/

noncomputable section

namespace StrongDesign

/-! ## The sequence `a_s` -/

/-- `a_0 = 0`, `a_{s+1} = u/(1 − u)` with `u = ρ a_s + (1/2 − ρ) c/φ(s+1)`. -/
def profSeq (ρ c : ℝ) (φ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | s + 1 => (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)) /
      (1 - (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)))

theorem profSeq_zero (ρ c : ℝ) (φ : ℕ → ℝ) : profSeq ρ c φ 0 = 0 := rfl

theorem profSeq_succ (ρ c : ℝ) (φ : ℕ → ℝ) (s : ℕ) :
    profSeq ρ c φ (s + 1) = (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)) /
      (1 - (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1))) := rfl

/-- `0 ≤ u ≤ 1/2` for `u = ρ a + (1/2 − ρ) c/φ(s)` when `0 ≤ a ≤ 1` and `c ≤ φ(s)`. -/
theorem profU_bounds {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : ℕ) :
    0 ≤ ρ * a + (1 / 2 - ρ) * c / φ s ∧ ρ * a + (1 / 2 - ρ) * c / φ s ≤ 1 / 2 := by
  have hφs : 0 < φ s := hc.trans_le (hφ s)
  have h1 : c / φ s ≤ 1 := (div_le_one hφs).2 (hφ s)
  have h0 : 0 ≤ c / φ s := (div_pos hc hφs).le
  have e : (1 / 2 - ρ) * c / φ s = (1 / 2 - ρ) * (c / φ s) := mul_div_assoc _ _ _
  have hδ : 0 ≤ 1 / 2 - ρ := by linarith
  rw [e]
  refine ⟨add_nonneg (mul_nonneg hρ0 ha0) (mul_nonneg hδ h0), ?_⟩
  have h2 : ρ * a ≤ ρ * 1 := mul_le_mul_of_nonneg_left ha1 hρ0
  have h3 : (1 / 2 - ρ) * (c / φ s) ≤ (1 / 2 - ρ) * 1 := mul_le_mul_of_nonneg_left h1 hδ
  linarith

theorem profSeq_bounds {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (s : ℕ) : 0 ≤ profSeq ρ c φ s ∧ profSeq ρ c φ s ≤ 1 := by
  induction s with
  | zero =>
    rw [profSeq_zero]
    exact ⟨le_rfl, zero_le_one⟩
  | succ s ih =>
    obtain ⟨hu0, hu1⟩ := profU_bounds hρ0 hρ hc hφ ih.1 ih.2 (s + 1)
    have h1u : 0 < 1 - (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)) := by linarith
    rw [profSeq_succ]
    refine ⟨div_nonneg hu0 h1u.le, ?_⟩
    rw [div_le_one h1u]
    linarith

/-- `a_{s+1} ≤ 2 u`. -/
theorem profSeq_succ_le {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (s : ℕ) : profSeq ρ c φ (s + 1) ≤ 2 * (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)) := by
  obtain ⟨ha0, ha1⟩ := profSeq_bounds hρ0 hρ hc hφ s
  obtain ⟨hu0, hu1⟩ := profU_bounds hρ0 hρ hc hφ ha0 ha1 (s + 1)
  have h1u : 0 < 1 - (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)) := by linarith
  have h2u : 0 ≤ 1 - 2 * (ρ * profSeq ρ c φ s + (1 / 2 - ρ) * c / φ (s + 1)) := by linarith
  rw [profSeq_succ, div_le_iff₀ h1u]
  nlinarith [mul_nonneg hu0 h2u]

theorem profSeq_sum_aux {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (m : ℕ) :
    (1 - 2 * ρ) * ∑ s ∈ Finset.Ico 1 (m + 1), profSeq ρ c φ s + 2 * ρ * profSeq ρ c φ m ≤
      (1 - 2 * ρ) * (c * ∑ s ∈ Finset.Ico 1 (m + 1), (φ s)⁻¹) := by
  induction m with
  | zero => simp [profSeq_zero]
  | succ m ih =>
    have hab : 1 ≤ m + 1 := by omega
    rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab]
    have h2 := profSeq_succ_le hρ0 hρ hc hφ m
    have e : (1 / 2 - ρ) * c / φ (m + 1) = (1 / 2 - ρ) * c * (φ (m + 1))⁻¹ := div_eq_mul_inv _ _
    rw [e] at h2
    nlinarith [ih, h2]

/-- `∑_{1 ≤ s < N} a_s ≤ c S`. -/
theorem profSeq_sum_le {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (N : ℕ) : ∑ s ∈ Finset.Ico 1 N, profSeq ρ c φ s ≤ c * profSum N φ := by
  unfold profSum
  rcases N with _ | m
  · simp
  · have h := profSeq_sum_aux hρ0 hρ hc hφ m
    have h0 := (profSeq_bounds hρ0 hρ hc hφ m).1
    have h1 : 0 < 1 - 2 * ρ := by linarith
    have h2 : (1 - 2 * ρ) * ∑ s ∈ Finset.Ico 1 (m + 1), profSeq ρ c φ s ≤
        (1 - 2 * ρ) * (c * ∑ s ∈ Finset.Ico 1 (m + 1), (φ s)⁻¹) := by
      linarith [mul_nonneg hρ0 h0]
    exact le_of_mul_le_mul_left h2 h1

/-! ## The function `H` -/

/-- `H(s) = ∏_{s ≤ j < N} (1 + a_j)`. -/
def profH (ρ c : ℝ) (φ : ℕ → ℝ) (N s : ℕ) : ℝ := ∏ j ∈ Finset.Ico s N, (1 + profSeq ρ c φ j)

theorem profH_succ (ρ c : ℝ) (φ : ℕ → ℝ) {N s : ℕ} (hs : s < N) :
    profH ρ c φ N s = (1 + profSeq ρ c φ s) * profH ρ c φ N (s + 1) := by
  unfold profH
  exact Finset.prod_eq_prod_Ico_succ_bot hs _

theorem one_le_profH {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (N s : ℕ) : 1 ≤ profH ρ c φ N s := by
  unfold profH
  exact Finset.one_le_prod₀ fun j _ => by linarith [(profSeq_bounds hρ0 hρ hc hφ j).1]

theorem profH_pos {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (N s : ℕ) : 0 < profH ρ c φ N s :=
  lt_of_lt_of_le one_pos (one_le_profH hρ0 hρ hc hφ N s)

/-- `H(1) ≤ exp(c S)`. -/
theorem profH_one_le_exp {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c)
    (hφ : ∀ s, c ≤ φ s) (N : ℕ) : profH ρ c φ N 1 ≤ Real.exp (c * profSum N φ) := by
  have hb := profSeq_bounds hρ0 hρ hc hφ
  have h1 : profH ρ c φ N 1 ≤ ∏ j ∈ Finset.Ico 1 N, Real.exp (profSeq ρ c φ j) := by
    unfold profH
    exact Finset.prod_le_prod₀ (fun j _ => by linarith [(hb j).1])
      (fun j _ => by linarith [Real.add_one_le_exp (profSeq ρ c φ j)])
  rw [← Real.exp_sum] at h1
  exact h1.trans (Real.exp_le_exp.2 (profSeq_sum_le hρ0 hρ hc hφ N))

/-- The one-step identity: `p H(s+1) + (1 − p) H(s−1) − H(s) = −p (1/2 − ρ) (c/φ(s)) H(s)` at `s = m + 1 < N`,
when `p ρ = 1 − p`. -/
theorem profH_step {ρ c : ℝ} {φ : ℕ → ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    {p : ℝ} (hpρ : p * ρ = 1 - p) {N m : ℕ} (hm : m + 1 + 1 ≤ N) :
    p * profH ρ c φ N (m + 1 + 1) + (1 - p) * profH ρ c φ N (m + 1 - 1) - profH ρ c φ N (m + 1) =
      -(p * ((1 / 2 - ρ) * c / φ (m + 1))) * profH ρ c φ N (m + 1) := by
  obtain ⟨ha0, ha1⟩ := profSeq_bounds hρ0 hρ hc hφ m
  obtain ⟨-, hu1⟩ := profU_bounds hρ0 hρ hc hφ ha0 ha1 (m + 1)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ρ * profSeq ρ c φ m + (1 / 2 - ρ) * c / φ (m + 1) := ⟨_, rfl⟩
  rw [← hu] at hu1
  have h1u : (1 - u) ≠ 0 := by
    have : 0 < 1 - u := by linarith
    exact this.ne'
  have hsucc : profSeq ρ c φ (m + 1) = u / (1 - u) := by
    subst hu
    exact profSeq_succ ρ c φ m
  have hcancel : u / (1 - u) * (1 - u) = u := div_mul_cancel₀ u h1u
  have hprod : (1 + profSeq ρ c φ (m + 1)) * (1 - u) = 1 := by
    rw [hsucc]
    linear_combination hcancel
  have hH1 : profH ρ c φ N (m + 1) = (1 + profSeq ρ c φ (m + 1)) * profH ρ c φ N (m + 1 + 1) :=
    profH_succ ρ c φ (by omega)
  have hH0 : profH ρ c φ N m = (1 + profSeq ρ c φ m) * profH ρ c φ N (m + 1) := profH_succ ρ c φ (by omega)
  have hX : profH ρ c φ N (m + 1 + 1) = (1 - u) * profH ρ c φ N (m + 1) := by
    rw [hH1]
    linear_combination (-(profH ρ c φ N (m + 1 + 1))) * hprod
  have hd : (1 / 2 - ρ) * c / φ (m + 1) = u - ρ * profSeq ρ c φ m := by
    rw [hu]
    ring
  rw [Nat.add_sub_cancel, hX, hH0, hd]
  linear_combination (-(profSeq ρ c φ m) * profH ρ c φ N (m + 1)) * hpρ

/-! ## Constants -/

/-- `1/A_q = (3p − 2)/2`. -/
theorem inv_profA (q : ℕ) : 1 / profA q = (3 * coefP q - 2) / 2 := by
  have hx1 : ((q : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  have h : (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) ^ 2 + 1) = (q : ℝ) ^ 2 := div_mul_cancel₀ _ hx1
  unfold profA coefP
  rw [one_div_div, div_eq_iff (mul_ne_zero two_ne_zero hx1)]
  linear_combination (-3) * h

/-- `n · e^K (1 − x)^T ≤ ε` once `T x ≥ K + log(n/ε)`. -/
theorem profile_tail {n : ℕ} (hn : 0 < (n : ℝ)) {K x ε : ℝ} (hx1 : x ≤ 1) (hε : 0 < ε) (T : ℕ)
    (hT : K + Real.log (n / ε) ≤ x * T) : (n : ℝ) * (Real.exp K * (1 - x) ^ T) ≤ ε := by
  have h1 : (1 - x) ^ T ≤ Real.exp (-(x * T)) := by
    calc (1 - x) ^ T ≤ (Real.exp (-x)) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) T
      _ = Real.exp (-(x * T)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (n : ℝ) * (Real.exp K * (1 - x) ^ T) ≤ n * (Real.exp K * Real.exp (-(x * T))) := by
    gcongr
  refine h2.trans ?_
  have hpos : 0 < (n : ℝ) * (Real.exp K * Real.exp (-(x * T))) := by positivity
  refine (Real.log_le_log_iff hpos hε).1 ?_
  rw [Real.log_mul hn.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_exp]
  have hdiv : Real.log (n / ε) = Real.log n - Real.log ε := Real.log_div hn.ne' hε.ne'
  rw [hdiv] at hT
  linarith

variable {n : ℕ}

theorem cutW_le_one {w : Edge n → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1) (A : Finset (Fin n)) :
    cutW w A ≤ 1 := by
  unfold cutW
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ => hw e

/-! ## The annealed voter -/

/-- `profileAbar` when `c ≤ φ(s)` for every `s`. -/
theorem abar_le_profile {q : ℕ} {w : Edge n → ℝ} {φ : ℕ → ℝ} {c : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) (T : ℕ) (y : Fin n) :
    abarFrom q w T {y} ≤ Real.exp (c * profSum n φ) * (1 - c / profA q) ^ T := by
  have hP := coefP_ge q hq
  have hP1 := Coins.coefP_le_one q
  have hp0 : 0 < coefP q := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (1 - coefP q) / coefP q := ⟨_, rfl⟩
  have hpρ : coefP q * ρ = 1 - coefP q := by
    have h := div_mul_cancel₀ (1 - coefP q) hp0.ne'
    rw [hρdef]
    linear_combination h
  have hρ0 : 0 ≤ ρ := by
    rw [hρdef]
    exact div_nonneg (by linarith) hp0.le
  have hρ : ρ < 1 / 2 := by
    rw [hρdef, div_lt_iff₀ hp0]
    linarith
  have hr : c / profA q = coefP q * ((1 / 2 - ρ) * c) := by
    rw [div_eq_mul_one_div c (profA q), inv_profA q]
    linear_combination c * hpρ
  let F : Finset (Fin n) → ℝ := fun V => if Absorbed V then 0 else profH ρ c φ n V.card
  have hHpos : ∀ s, 0 < profH ρ c φ n s := fun s => profH_pos hρ0 hρ hc hφ n s
  have hFle : ∀ V, F V ≤ profH ρ c φ n V.card := fun V => by
    simp only [F]; split_ifs
    · exact (hHpos _).le
    · exact le_rfl
  have hFnon : ∀ V, ¬ Absorbed V → F V = profH ρ c φ n V.card := fun V hV => by simp [F, hV]
  have hF0 : ∀ V, Absorbed V → F V = 0 := fun V hV => by simp [F, hV]
  have hF : ∀ V, 0 ≤ F V := fun V => by
    simp only [F]; split_ifs
    · exact le_rfl
    · exact (hHpos _).le
  have hlyap : ∀ V, ¬ Absorbed V →
      ∑ D, annVoter q w V D * F D ≤ (1 - coefP q * ((1 / 2 - ρ) * c)) * F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    obtain ⟨m, hm⟩ : ∃ m, V.card = m + 1 := ⟨V.card - 1, by omega⟩
    have hle : ∑ D, annVoter q w V D * F D ≤ ∑ D, annVoter q w V D * profH ρ c φ n D.card :=
      Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hFle D) (annVoter_nonneg hw V D)
    refine hle.trans ?_
    have hcutV : φ (m + 1) ≤ cutW w V := by
      have := hcut V hV
      rwa [hm] at this
    have hstep := profH_step hρ0 hρ hc hφ hpρ (N := n) (m := m) (by omega)
    rw [annVoter_apply_sum_card (q := q) hsum V (profH ρ c φ n), hFnon V hV, hm, hstep]
    have hY := hHpos (m + 1)
    have hφpos : 0 < φ (m + 1) := hc.trans_le (hφ _)
    have hδ : 0 ≤ (1 / 2 - ρ) * c := mul_nonneg (by linarith) hc.le
    have hcancel : (1 / 2 - ρ) * c / φ (m + 1) * φ (m + 1) = (1 / 2 - ρ) * c := div_mul_cancel₀ _ hφpos.ne'
    have hk : coefP q * ((1 / 2 - ρ) * c) ≤ cutW w V * (coefP q * ((1 / 2 - ρ) * c / φ (m + 1))) := by
      have e : coefP q * ((1 / 2 - ρ) * c) = φ (m + 1) * (coefP q * ((1 / 2 - ρ) * c / φ (m + 1))) := by
        linear_combination (-(coefP q)) * hcancel
      rw [e]
      exact mul_le_mul_of_nonneg_right hcutV (mul_nonneg hp0.le (div_nonneg hδ hφpos.le))
    nlinarith [mul_le_mul_of_nonneg_right hk hY.le]
  have hmin : ∀ V, ¬ Absorbed V → (1 : ℝ) ≤ F V := fun V hV => by
    rw [hFnon V hV]
    exact one_le_profH hρ0 hρ hc hφ n _
  have hy := singleton_not_absorbed hn y
  have hr0 : 0 ≤ 1 - coefP q * ((1 / 2 - ρ) * c) := by
    have h1 := hlyap {y} hy
    have h2 : 0 ≤ ∑ D, annVoter q w {y} D * F D :=
      Finset.sum_nonneg fun D _ => mul_nonneg (annVoter_nonneg hw _ _) (hF D)
    have h3 := hmin {y} hy
    refine not_lt.1 fun hneg => ?_
    nlinarith [mul_nonneg (neg_nonneg.2 hneg.le) (sub_nonneg.2 h3)]
  have hmain := abarFrom_le_of_lyap hw hsum hF hF0 hlyap one_pos hmin T {y}
  rw [hFnon _ hy, Finset.card_singleton, div_one] at hmain
  rw [hr]
  exact hmain.trans (mul_le_mul_of_nonneg_right (profH_one_le_exp hρ0 hρ hc hφ n) (pow_nonneg hr0 T))

/-- Profile bound for the annealed voter. -/
theorem profileAbar : ProfileAbar := by
  intro n q w φ c hq hn hw hsum hc hφc hφcut T y
  have hφ' : ∀ s, c ≤ max (φ s) c := fun s => le_max_right _ _
  have hcut' : ∀ A : Finset (Fin n), ¬ Absorbed A → max (φ A.card) c ≤ cutW w A := by
    intro A hA
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hA
    rw [max_eq_left (hφc _ h1 h2)]
    exact hφcut A hA
  have hS : profSum n (fun s => max (φ s) c) = profSum n φ := by
    unfold profSum
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_Ico] at hs
    show (max (φ s) c)⁻¹ = (φ s)⁻¹
    rw [max_eq_left (hφc s hs.1 (by omega))]
  have h := abar_le_profile (φ := fun s => max (φ s) c) hq hn hw hsum hc hφ' hcut' T y
  rwa [hS] at h

/-- Strong 2-design from i.i.d. edges in terms of a profile bound: `T ≥ A_q (S + log(n/ε)/c)` and
`T ≥ randSameTimeCut n q c ε` give advantage `≤ ε` for every two-query experiment. -/
theorem strongDesignRandomEdgeProfile : StrongDesignRandomEdgeProfile := by
  intro n q _ w φ c ε hq hn hw0 hw1 hc hφc hφcut hε hε1 T hTm hTs Q₁ Q₂ α _ _ x
  have hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A := fun A hA => by
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hA
    exact (hφc _ h1 h2).trans (hφcut A hA)
  by_cases hQ : Q₁.forward = Q₂.forward
  · have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    have hcb := isCutBound_gateW_of_le w hw0 hw1 hc.le hcut
    have hK : ∀ σ τ, BlockEquilibration.parity σ = BlockEquilibration.parity τ →
        (BlockEquilibration.avgKernel (q : ℝ) (gateW w) ^ T) σ τ ≤
          (1 + ε / 2) * BlockEquilibration.sectorWeight (q : ℝ) τ := by
      intro σ τ h
      have hR := BlockEquilibration.theoremRDepth n (q : ℝ) (gateW w) c (ε / 2) hn hq' hcb hc
        (by positivity) (by linarith) T ((theoremR_threshold_le_cut hq hn hc hε).trans hTs) σ τ h
      have h1 := (abs_le.1 hR).2
      have hs := BlockEquilibration.sectorWeight_pos hq' τ
      rw [← div_le_iff₀ hs]
      linarith
    have := annAdvantage_same_le hq hn w hw0 hw1 T (by positivity) hK
      (sum_offSite_pow_le_cut hq hn w hw0 hw1 hc (fun v => hcut {v} (not_absorbed_singleton hn v)) hε hε1 hTs)
      Q₁ Q₂ hQ x
    linarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hinv := inv_profA q
    have hP := coefP_ge q hq
    have hP1 := Coins.coefP_le_one q
    have hA : 0 < profA q := one_div_pos.1 (by rw [hinv]; linarith)
    have y0 : Fin n := ⟨0, by omega⟩
    have hc1 : c ≤ 1 := (hcut {y0} (not_absorbed_singleton hn y0)).trans (cutW_le_one hw0 hw1 _)
    have hx : c / profA q = c * ((3 * coefP q - 2) / 2) := by rw [div_eq_mul_one_div c (profA q), hinv]
    have hx0 : 0 ≤ c / profA q := (div_pos hc hA).le
    have hx1 : c / profA q ≤ 1 := by
      rw [hx]
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (by linarith : (0 : ℝ) ≤ (3 * coefP q - 2) / 2)]
    have hT' : c * profSum n φ + Real.log (n / ε) ≤ c / profA q * T := by
      have h1 := mul_le_mul_of_nonneg_left hTm hx0
      have e1 : c / profA q * profA q = c := div_mul_cancel₀ c hA.ne'
      have e2 : Real.log (n / ε) / c * c = Real.log (n / ε) := div_mul_cancel₀ _ hc.ne'
      have h2 : c / profA q * (profA q * (profSum n φ + Real.log (n / ε) / c)) =
          c * profSum n φ + Real.log (n / ε) := by
        linear_combination (profSum n φ + Real.log (n / ε) / c) * e1 + e2
      linarith
    have hsum := annAdvantage_le_sum_abar hq hn w hw0 hw1 T Q₁ Q₂ hQ α x
    refine hsum.trans ?_
    calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, Real.exp (c * profSum n φ) * (1 - c / profA q) ^ T :=
          Finset.sum_le_sum fun y _ => profileAbar n q w φ c hq hn hw0 hw1 hc hφc hφcut T y
      _ = (n : ℝ) * (Real.exp (c * profSum n φ) * (1 - c / profA q) ^ T) := by simp
      _ ≤ ε := profile_tail hn0 hx1 hε T hT'

end StrongDesign

end
