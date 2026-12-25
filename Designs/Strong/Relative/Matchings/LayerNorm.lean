import Designs.Strong.Relative.MatchingNorm
import Designs.Strong.Relative.Matchings.LargeSystems
import Designs.Strong.Relative.Matchings.RegionTwirls
import Designs.Weak.Relative.HigherMoments.Merging.SiteTwirls

/-!
# The norm of a random matching layer for many sites

The averaged layer `layerAvg` of a uniformly random maximum matching with Haar gates satisfies
`‖layerAvg X − E X‖ ≤ r ‖X − E X‖` for every `r > 2 / (q² + 1)`, if the number of sites is large. How large depends on `q`
and `r`, but not on the sector `(p, p')`.

## Main results

* `vecE_chanList_matchLayer`: a matching layer is `pairLayer` for the twirls `regionOp`;
* `exists_avgLe_regionOp`: the bound `AvgLe` for these twirls;
* **`exists_layerAvg_norm`**: the norm of the averaged layer;
* `hsN_matchOut_sub_haarCE_le_of_layer`: `T` layers, from a bound for one layer.
-/

open Finset

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem vecE_chanList_ofFn : ∀ (m b : ℕ) (f : Fin b → Edge n) (t : Fin m → Fin n), m / 2 = b →
    (∀ (i : Fin b) (h0 : 2 * i.1 < m) (h1 : 2 * i.1 + 1 < m), (f i).1 = (t ⟨2 * i.1, h0⟩, t ⟨2 * i.1 + 1, h1⟩)) →
    ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      vecE (chanList p p' α (List.ofFn f) X) = pairLayer (regionOp p p' α) m t (vecE X)
  | 0, b, f, t, hb, _, X => by
    obtain rfl : b = 0 := by omega
    rw [List.ofFn_zero]
    rfl
  | 1, b, f, t, hb, _, X => by
    obtain rfl : b = 0 := by omega
    rw [List.ofFn_zero]
    rfl
  | m + 2, b, f, t, hb, h, X => by
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨m / 2, by omega⟩
    have h0 : (f 0).1 = (t 0, t 1) := h 0 (by simp) (by simp)
    have ih := vecE_chanList_ofFn m b (fun i => f i.succ) (fun i => t i.succ.succ) (by omega) (fun i h0 h1 =>
      h i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)) (gateCE p p' α (f 0) X)
    rw [List.ofFn_succ, chanList_cons, ih, gateCE_eq_regionCE_pair, h0]
    show _ = pairLayer (regionOp p p' α) m (fun i => t i.succ.succ) (regionOp p p' α {t 0, t 1} (vecE X))
    rw [regionOp_vecE]

/-- A matching layer is the product of the projections of its pairs. -/
theorem vecE_chanList_matchLayer (σ : Equiv.Perm (Fin n)) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    vecE (chanList p p' α (matchLayer σ) X) = pairLayer (regionOp p p' α) n σ (vecE X) := by
  rw [matchLayer_eq_ofFn]
  exact vecE_chanList_ofFn p p' α n (n / 2) (matchGate σ) σ rfl (fun _ _ _ => rfl) X

variable {p p' α}

/-- The average of `‖P_σ X‖²` over the matchings, for `E X = 0`. -/
theorem sum_hsN_matchLayer_le_of_avgLe {r : ℝ} (h : AvgLe (regionOp (n := n) (q := q) p p' α) n r)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    ∑ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) X) ≤ r * ∑ _σ : Equiv.Perm (Fin n), hsN X := by
  have h1 := h (Function.Embedding.refl _) (vecE X)
  have h0 : regionOp p p' α (univ.map (Function.Embedding.refl (Fin n))) (vecE X) = 0 := by
    rw [map_refl, regionOp_vecE, ← haarCE_eq_regionCE_univ, hX, map_zero]
  rw [h0, norm_zero] at h1
  have h2 : ∀ σ : Equiv.Perm (Fin n), ‖pairLayer (regionOp p p' α) n (Function.Embedding.refl (Fin n) ∘ σ) (vecE X)‖ ^ 2 =
      hsN (chanList p p' α (matchLayer σ) X) := fun σ => by
    have e : (Function.Embedding.refl (Fin n) ∘ σ : Fin n → Fin n) = σ := rfl
    rw [e, ← vecE_chanList_matchLayer, norm_sq_vecE]
    rfl
  simp only [h2, norm_sq_vecE] at h1
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  refine h1.trans (le_of_eq ?_)
  show _ * (r * hsN X + _) = _
  ring

/-- **The average of the squared norm after a random matching**, for many sites. -/
theorem exists_avgLe_regionOp (hq : 2 ≤ q) {r : ℝ}
    (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α],
      AvgLe (regionOp (n := n) (q := q) p p' α) n r := by
  have hv : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hr' : 2 * (1 / ((q : ℝ) ^ 2 + 1)) < r := by rwa [mul_one_div]
  rcases hq.eq_or_lt with rfl | h3
  · obtain ⟨n₀, h⟩ := exists_avgLe.{0, 0} hv 2 hr'
    exact ⟨n₀, fun n hn p p' α _ _ => h (regionProj_regionOp p p' α hq)
      (blockBounds_regionOp_qubit p p' α) n hn⟩
  · obtain ⟨n₀, h⟩ := exists_avgLe.{0, 0} hv 1 hr'
    exact ⟨n₀, fun n hn p p' α _ _ => h (regionProj_regionOp p p' α hq) (blockBounds_regionOp p p' α h3) n hn⟩

/-- **The norm of a random matching layer for many sites**: `‖E_σ P_σ X − E X‖ ≤ r ‖X − E X‖` for `r > 2 / (q² + 1)` and
`n ≥ n₀(q, r)`, in every sector. -/
theorem exists_layerAvg_norm (hq : 2 ≤ q) {r : ℝ}
    (hr : 2 / ((q : ℝ) ^ 2 + 1) < r) : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α]
      (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ),
      hsN (layerAvg p p' α X - haarCE p p' α X) ≤ r ^ 2 * hsN (X - haarCE p p' α X) := by
  obtain ⟨n₀, h⟩ := exists_avgLe_regionOp hq hr
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  exact ⟨n₀, fun n hn p p' α _ _ X => hsN_layerAvg_sub_haarCE_le_of hr0
    (fun _ hV => sum_hsN_matchLayer_le_of_avgLe (h n hn p p' α) hV) X⟩

/-- **Contraction of `T` independent matching layers** from the bound for one layer. -/
theorem hsN_matchOut_sub_haarCE_le_of_layer {r : ℝ}
    (h : ∀ X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (layerAvg p p' α X - haarCE p p' α X) ≤ r ^ 2 * hsN (X - haarCE p p' α X)) (T : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (matchOut p p' α n T X - haarCE p p' α X) ≤ (r ^ T) ^ 2 * hsN X := by
  induction T with
  | zero =>
    rw [matchOut_zero, pow_zero, one_pow, one_mul]
    exact hsN_sub_map_le (isCondExp_haarCE p p' α) X
  | succ T ih =>
    have h1 := h (matchOut p p' α n T X)
    rw [haarCE_matchOut, ← matchOut_succ] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_))
    ring

end StrongKDesign

end
