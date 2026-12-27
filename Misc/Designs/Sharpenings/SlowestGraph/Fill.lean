import Misc.Designs.Sharpenings.SlowestGraph.Counting
import Misc.Designs.Sharpenings.SlowestGraph.Potentials

/-!
# The voter chain on a graph is absorbed after `(ℓ / wallSpeed q + δ n) E` gates

`ℓ` is the number of sites of degree less than `δ n`. The two estimates of `Potentials.lean` hold for all times and all
sets with a small boundary at once, except with probability `exp (- c n)`; the rest is `small_count`.

* `length_le_of_growth_of_loss`: if both estimates hold along a path that is not absorbed up to the time `T`, then
  `T + 1 ≤ (ℓ / v + θ n) E`. Nothing in it is random.
* `wordProb_notAbs_le`: the union bound over the two estimates.
* `notAbs_le_exp`: the theorem.
-/

open Finset Rqc

noncomputable section

namespace StrongDesign.SlowestGraph

open StrongKDesign (reE reW cutW_reW reW_nonneg sum_reW reE_pos reE_eq_card_edgeFinset)
open StrongKDesign.SetChain (bd nbr deg one_le_card_bd card_bd_le)

/-! ## Arithmetic -/

private theorem three_fifths_le_speed {q : ℕ} (hq : 2 ≤ q) : 3 / 5 ≤ wallSpeed q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold wallSpeed
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith only [hq']

private theorem speed_le_one (q : ℕ) : wallSpeed q ≤ 1 := by
  have h : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  unfold wallSpeed
  exact (div_le_one h).2 (by linarith only)

/-- The base `B ≥ 64 / η` of the scales is at least `1`. -/
private theorem one_le_base {η : ℝ} {B : ℕ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hB : 64 / η ≤ B) : (1 : ℝ) ≤ B := by
  have h1 : 64 ≤ (B : ℝ) * η := (div_le_iff₀ hη0).1 hB
  have h2 : (B : ℝ) * η ≤ B * 1 := mul_le_mul_of_nonneg_left hη1 (Nat.cast_nonneg B)
  linarith only [h1, h2]

/-- The accumulated boundary up to the time `T` is at most `4 E n` if the growth estimate holds. -/
private theorem sum_range_le_of_growth {s E η N a c : ℝ} (hs : 1 / 2 ≤ s) (hE : 1 ≤ E) (hη1 : η ≤ 1 / 10)
    (hN : 1 ≤ N) (b : ℕ → ℕ) (T : ℕ) (hbT : (b T : ℝ) ≤ E) (ha : 0 ≤ a) (hc : c ≤ N)
    (hgrow : s / E * ∑ i ∈ range T, (b i : ℝ) ≤ c - a + η * N) :
    ∑ i ∈ range (T + 1), (b i : ℝ) ≤ 4 * E * N := by
  have hE0 : 0 < E := by linarith only [hE]
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hS0 : 0 ≤ ∑ i ∈ range T, (b i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg (b i)
  rw [Finset.sum_range_succ]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ range T, (b i : ℝ) := ⟨_, rfl⟩
  rw [← hS] at hgrow hS0 ⊢
  have h1 := mul_le_mul_of_nonneg_right hgrow hE0.le
  have e1 : s / E * S * E = s * S := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hE0.ne']
  rw [e1] at h1
  have h2 : η * N ≤ 1 / 10 * N := mul_le_mul_of_nonneg_right hη1 hN0
  have h3 : (c - a + η * N) * E ≤ 11 / 10 * N * E :=
    mul_le_mul_of_nonneg_right (by linarith only [h2, ha, hc]) hE0.le
  have h4 : 1 / 2 * S ≤ s * S := mul_le_mul_of_nonneg_right hs hS0
  have h5 : E ≤ E * N := le_mul_of_one_le_right hE0.le hN
  linarith only [h1, h3, h4, h5, hbT, hE0]

/-- The two counts, `N` for the times with a small boundary and `M` for the others, add up to less than
`(ℓ / v + θ n) E`. -/
private theorem count_arith {v θ η s E n ℓ N M : ℝ} (hv : 3 / 5 ≤ v) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : η = θ ^ 2 / 48) (hs : s = v - θ / 20) (hE : 0 < E) (hn : 8 ≤ η * n) (hn0 : 0 < n) (hℓ0 : 0 ≤ ℓ)
    (hℓn : ℓ ≤ n) (hN : s / E * N ≤ ℓ + (n / (θ * n / 2) + 1) * (η * n + η * n + 1)) (hM : M ≤ η * (E * n) / 8) :
    N + M ≤ (ℓ / v + θ * n) * E := by
  have hv0 : 0 < v := by linarith only [hv]
  have hs1 : 1 / 2 ≤ s := by linarith only [hs, hv, hθ1]
  have hs0 : 0 < s := by linarith only [hs1]
  have hθn : 0 < θ * n := mul_pos hθ0 hn0
  have hθn2 : 0 < θ * n / 2 := by linarith only [hθn]
  have e1 : n / (θ * n / 2) = 2 / θ := by
    rw [div_eq_div_iff hθn2.ne' hθ0.ne']
    ring
  rw [e1] at hN
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 / θ + 1) * (η * n + η * n + 1) := ⟨_, rfl⟩
  rw [← hW] at hN
  have h2θ : 0 ≤ 2 / θ + 1 := by positivity
  have e2 : (2 / θ + 1) * θ = 2 + θ := by rw [add_mul, div_mul_cancel₀ _ hθ0.ne', one_mul]
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact mul_nonneg h2θ (by linarith only [hn])
  have hW1 : W ≤ 51 / 384 * (θ * n) := by
    have h1 : η * n + η * n + 1 ≤ 17 / 8 * (η * n) := by linarith only [hn]
    calc W = (2 / θ + 1) * (η * n + η * n + 1) := hW
      _ ≤ (2 / θ + 1) * (17 / 8 * (η * n)) := mul_le_mul_of_nonneg_left h1 h2θ
      _ = (2 / θ + 1) * θ * (17 / 384 * (θ * n)) := by
          rw [hη]
          ring
      _ = (2 + θ) * (17 / 384 * (θ * n)) := by rw [e2]
      _ ≤ 3 * (17 / 384 * (θ * n)) := mul_le_mul_of_nonneg_right (by linarith only [hθ1]) (by positivity)
      _ = 51 / 384 * (θ * n) := by ring
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ℓ / v := ⟨_, rfl⟩
  rw [← hy]
  have hyv : y * v = ℓ := by rw [hy, div_mul_cancel₀ _ hv0.ne']
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact div_nonneg hℓ0 hv0.le
  have hyn : y ≤ 5 / 3 * n := by
    have h := mul_le_mul_of_nonneg_left hv hy0
    linarith only [h, hyv, hℓn]
  have hθy : θ * y ≤ θ * (5 / 3 * n) := mul_le_mul_of_nonneg_left hyn hθ0.le
  have hZ : ℓ + W ≤ s * (y + θ * n / 6 + 2 * W) := by
    have h1 : 1 / 2 * (θ * n / 6 + 2 * W) ≤ s * (θ * n / 6 + 2 * W) :=
      mul_le_mul_of_nonneg_right hs1 (by linarith only [hθn, hW0])
    have h2 : s * y = y * v - θ * y / 20 := by
      rw [hs]
      ring
    have h3 : s * (y + θ * n / 6 + 2 * W) = s * y + s * (θ * n / 6 + 2 * W) := by ring
    rw [h3, h2, hyv]
    linarith only [h1, hθy]
  have hN2 : s * N ≤ s * ((y + θ * n / 6 + 2 * W) * E) := by
    have h := mul_le_mul_of_nonneg_right (hN.trans hZ) hE.le
    have e : s / E * N * E = s * N := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hE.ne']
    rw [e] at h
    calc s * N ≤ s * (y + θ * n / 6 + 2 * W) * E := h
      _ = s * ((y + θ * n / 6 + 2 * W) * E) := by ring
  have hN3 : N ≤ (y + θ * n / 6 + 2 * W) * E := le_of_mul_le_mul_left hN2 hs0
  have hWE : W * E ≤ 51 / 384 * (θ * n) * E := mul_le_mul_of_nonneg_right hW1 hE.le
  have hEn : 0 ≤ E * n := (mul_pos hE hn0).le
  have hηθ : η ≤ θ / 48 := by
    have h : θ * θ ≤ θ := mul_le_of_le_one_left hθ0.le hθ1
    rw [hη, sq]
    linarith only [h]
  have hηE : η * (E * n) ≤ θ / 48 * (E * n) := mul_le_mul_of_nonneg_right hηθ hEn
  have hpos : 0 ≤ θ * (E * n) := mul_nonneg hθ0.le hEn
  have e3 : (y + θ * n / 6 + 2 * W) * E = y * E + θ * (E * n) / 6 + 2 * (W * E) := by ring
  have e4 : (y + θ * n) * E = y * E + θ * (E * n) := by ring
  have e5 : 51 / 384 * (θ * n) * E = 51 / 384 * (θ * (E * n)) := by ring
  have e6 : θ / 48 * (E * n) = 1 / 48 * (θ * (E * n)) := by ring
  rw [e3] at hN3
  rw [e5] at hWE
  rw [e6] at hηE
  rw [e4]
  linarith only [hN3, hM, hWE, hηE, hpos]

/-! ## Paths that satisfy both estimates -/

/-- **The deterministic part.** Let all sites outside `L` have degree at least `θ n`, and let `A 0, …, A T` be sets with
a nonempty boundary for which the growth estimate and, for all sets with at most `2 B ^ B` boundary edges, the loss
estimate hold. Then `T + 1 ≤ (|L| / v + θ n) E`. -/
theorem length_le_of_growth_of_loss {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {v θ r η : ℝ} {B T : ℕ}
    (L : Finset (Fin n)) (A : ℕ → Finset (Fin n)) (hv : 3 / 5 ≤ v) (hv1 : v ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hr : r = θ / 20) (hη : η = θ ^ 2 / 48) (hB : 64 / η ≤ B) (hn : 8 * (B : ℝ) ^ B ≤ η * n) (hE : 1 ≤ reE G)
    (hL : ∀ x, x ∉ L → θ * n ≤ deg G x) (hb : ∀ i ≤ T, 1 ≤ (bd G (A i)).card)
    (hgrow : ∀ a b : ℕ, a ≤ b → b ≤ T →
      (v - r) * ∑ i ∈ Ico a b, cutW (reW G) (A i) ≤ ((A b).card : ℝ) - ((A a).card : ℝ) + η * n)
    (hloss : ∀ D : Finset (Fin n), (bd G D).card ≤ 2 * B ^ B → ∀ a b : ℕ, a ≤ b → b ≤ T → D ⊆ A a →
      Disjoint D (A b) → (D.card : ℝ) - cutW (reW G) D * ((b : ℝ) - a) < η * n / 2) :
    (T : ℝ) + 1 ≤ ((L.card : ℝ) / v + θ * n) * reE G := by
  -- the constants
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hηθ : η ≤ θ / 48 := by
    have h : θ * θ ≤ θ := mul_le_of_le_one_left hθ0.le hθ1
    rw [hη, sq]
    linarith only [h]
  have hη1 : η ≤ 1 / 48 := by linarith only [hηθ, hθ1]
  have hB1' : (1 : ℝ) ≤ B := one_le_base hη0 (by linarith only [hη1]) hB
  have hB1 : 1 ≤ B := by exact_mod_cast hB1'
  have hB0 : (0 : ℝ) < B := by linarith only [hB1']
  have hB64 : 64 ≤ η * B := by
    have h : 64 ≤ (B : ℝ) * η := (div_le_iff₀ hη0).1 hB
    linarith only [h]
  have hP1 : (1 : ℝ) ≤ (B : ℝ) ^ B := one_le_pow₀ hB1'
  have hn8 : 8 ≤ η * n := by linarith only [hP1, hn]
  have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hηn : η * n ≤ 1 / 48 * n := mul_le_mul_of_nonneg_right hη1 hn0'
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn8, hηn]
  have hn0 : (0 : ℝ) < n := by linarith only [hn1]
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = (reE G : ℝ) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hEdef]
    exact_mod_cast hE
  have hE0 : 0 < E := by linarith only [hE1]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = v - r := ⟨_, rfl⟩
  have hs1 : 1 / 2 ≤ s := by linarith only [hs, hr, hv, hθ1]
  have hs2 : s ≤ 1 := by linarith only [hs, hr, hv1, hθ0]
  have hcut : ∀ D : Finset (Fin n), cutW (reW G) D = ((bd G D).card : ℝ) / E := by
    intro D
    rw [hEdef]
    exact cutW_reW G D
  have hcardn : ∀ D : Finset (Fin n), (D.card : ℝ) ≤ n := by
    intro D
    have h := Finset.card_le_univ D
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hgrow' : ∀ a b : ℕ, a ≤ b → b ≤ T →
      s / E * ∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ) ≤ ((A b).card : ℝ) - ((A a).card : ℝ) + η * n := by
    intro a b hab hbT
    have h := hgrow a b hab hbT
    have e : ∑ i ∈ Ico a b, cutW (reW G) (A i) = (∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ)) / E := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => hcut (A i)
    rw [e, ← hs] at h
    calc s / E * ∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ)
        = s * ((∑ i ∈ Ico a b, ((bd G (A i)).card : ℝ)) / E) := by ring
      _ ≤ ((A b).card : ℝ) - ((A a).card : ℝ) + η * n := h
  -- the accumulated boundary
  have hbT : ((bd G (A T)).card : ℝ) ≤ E := by
    have h := card_bd_le G (A T)
    rw [← reE_eq_card_edgeFinset G] at h
    rw [hEdef]
    exact_mod_cast h
  have hsum : ∑ i ∈ range (T + 1), ((bd G (A i)).card : ℝ) ≤ 4 * E * n := by
    have h := hgrow' 0 T (Nat.zero_le T) le_rfl
    rw [Nat.Ico_zero_eq_range] at h
    exact sum_range_le_of_growth (a := ((A 0).card : ℝ)) (c := ((A T).card : ℝ)) hs1 hE1
      (by linarith only [hη1]) hn1 (fun i => (bd G (A i)).card) T hbT (Nat.cast_nonneg _) (hcardn (A T)) h
  -- the scale
  obtain ⟨j, hj, hscale⟩ := exists_scale (fun i => (bd G (A i)).card) (range (T + 1)) hB1 hB1
  have hjB : j ≤ B := (mem_Icc.1 hj).2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = B ^ j := ⟨_, rfl⟩
  have hKr : (K : ℝ) = (B : ℝ) ^ j := by rw [hK, Nat.cast_pow]
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKr]
    exact one_le_pow₀ hB1'
  have hKP : (K : ℝ) ≤ (B : ℝ) ^ B := by
    rw [hKr]
    exact pow_le_pow_right₀ hB1' hjB
  have hKN : K ≤ B ^ B := by
    rw [hK]
    exact Nat.pow_le_pow_right hB1 hjB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ((range (T + 1)).filter fun i => K < (bd G (A i)).card).card := ⟨_, rfl⟩
  have hscale' : (K : ℝ) * (M : ℝ) ≤
      (1 / (B : ℝ) + 1 / (B : ℝ)) * ∑ i ∈ range (T + 1), ((bd G (A i)).card : ℝ) := by
    rw [hM, hKr, hK]
    exact hscale
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hKM0 : (0 : ℝ) ≤ (K : ℝ) * M := mul_nonneg (Nat.cast_nonneg K) hM0
  have hKMB : (K : ℝ) * M * B ≤ 8 * (E * n) := by
    have h1 : (K : ℝ) * M ≤ (1 / (B : ℝ) + 1 / (B : ℝ)) * (4 * E * n) :=
      hscale'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h2 := mul_le_mul_of_nonneg_right h1 hB0.le
    have e : 1 / (B : ℝ) * B = 1 := by rw [one_div, inv_mul_cancel₀ hB0.ne']
    calc (K : ℝ) * M * B ≤ (1 / (B : ℝ) + 1 / (B : ℝ)) * (4 * E * n) * B := h2
      _ = 1 / (B : ℝ) * B * (8 * (E * n)) := by ring
      _ = 8 * (E * n) := by rw [e, one_mul]
  have hKM : (K : ℝ) * M ≤ η * (E * n) / 8 := by
    have h1 : 64 * ((K : ℝ) * M) ≤ η * B * ((K : ℝ) * M) := mul_le_mul_of_nonneg_right hB64 hKM0
    have h2 : η * ((K : ℝ) * M * B) ≤ η * (8 * (E * n)) := mul_le_mul_of_nonneg_left hKMB hη0.le
    have e : η * B * ((K : ℝ) * M) = η * ((K : ℝ) * M * B) := by ring
    rw [e] at h1
    linarith only [h1, h2]
  have hMle : (M : ℝ) ≤ η * (E * n) / 8 := by
    have h : (1 : ℝ) * M ≤ K * M := mul_le_mul_of_nonneg_right hK1 hM0
    linarith only [h, hKM]
  have hKn : 2 * (K : ℝ) ≤ η * n / 4 := by linarith only [hKP, hn]
  have hηn0 : 0 ≤ η * n := by linarith only [hn8]
  -- no large set is lost quickly
  have hloss' : ∀ D : Finset (Fin n), η * n ≤ D.card → (bd G D).card ≤ 2 * K → ∀ a b : ℕ, a ≤ b → b ≤ T →
      b ≤ a + (M + 1) → D ⊆ A a → ¬ Disjoint D (A b) := by
    intro D hD hDb a b hab hbT' hbM hsub hdis
    have h := hloss D (hDb.trans (Nat.mul_le_mul_left 2 hKN)) a b hab hbT' hsub hdis
    rw [hcut D] at h
    have hba : (b : ℝ) - a ≤ M + 1 := by
      have h1 : (b : ℝ) ≤ a + (M + 1) := by exact_mod_cast hbM
      linarith only [h1]
    have hba0 : 0 ≤ (b : ℝ) - a := by
      have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith only [h1]
    have hbd : ((bd G D).card : ℝ) ≤ 2 * K := by exact_mod_cast hDb
    have h1 : ((bd G D).card : ℝ) / E * ((b : ℝ) - a) ≤ 2 * K / E * (M + 1) :=
      mul_le_mul (div_le_div_of_nonneg_right hbd hE0.le) hba hba0 (by positivity)
    have h2 : 2 * (K : ℝ) / E * (M + 1) ≤ η * n / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hE0]
      have h3 : η * n * 1 ≤ η * n * E := mul_le_mul_of_nonneg_left hE1 hηn0
      have e1 : 2 * (K : ℝ) * (M + 1) = 2 * ((K : ℝ) * M) + 2 * K := by ring
      have e2 : η * n / 2 * E = η * n * E / 2 := by ring
      have e3 : η * (E * n) = η * n * E := by ring
      rw [e3] at hKM
      rw [e1, e2]
      linarith only [h3, hKM, hKn]
    linarith only [h, h1, h2, hD]
  -- the times with a small boundary
  have hu0 : 0 ≤ s / E := div_nonneg (by linarith only [hs1]) hE0.le
  have hu1 : s / E ≤ 1 := (div_le_one hE0).2 (hs2.trans hE1)
  have hθn : 0 < θ * n := mul_pos hθ0 hn0
  have hηθn : η * n ≤ θ / 48 * n := mul_le_mul_of_nonneg_right hηθ hn0'
  have hd : θ * n / 2 + η * n + η * n + 2 * (K : ℝ) ≤ θ * n := by
    have e : θ / 48 * n = θ * n / 48 := by ring
    rw [e] at hηθn
    linarith only [hηθn, hKn, hθn]
  have hN := small_count G Lᶜ A (T := T) (K := K) (τ := M + 1) (u := s / E) (X := η * n) (Y := η * n)
    (d := θ * n) (γ := θ * n / 2) hu0 hu1 hηn0 hηn0 (by linarith only [hθn]) hd
    (fun x hx => hL x (mem_compl.1 hx)) hb hgrow' hloss' (le_of_eq (by rw [hM]))
  rw [compl_compl] at hN
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ((range (T + 1)).filter fun i => (bd G (A i)).card ≤ K).card := ⟨_, rfl⟩
  rw [← hNdef] at hN
  -- every time is of one of the two kinds
  have hNM : T + 1 ≤ N + M := by
    have h : range (T + 1) ⊆ ((range (T + 1)).filter fun i => (bd G (A i)).card ≤ K) ∪
        ((range (T + 1)).filter fun i => K < (bd G (A i)).card) := by
      intro i hi
      rcases Nat.lt_or_ge K (bd G (A i)).card with h | h
      · exact mem_union_right _ (mem_filter.2 ⟨hi, h⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hi, h⟩)
    have h' := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at h'
    rw [hNdef, hM]
    exact h'
  have hNM' : (T : ℝ) + 1 ≤ N + M := by exact_mod_cast hNM
  rw [← hEdef]
  exact hNM'.trans (count_arith hv hθ0 hθ1 hη (by rw [hs, hr]) hE0 hn8 hn0 (Nat.cast_nonneg _) (hcardn L) hN hMle)

/-! ## The union bound -/

variable {n : ℕ}

/-- The words for which the growth estimate fails between some two times. -/
private def growthBad (q : ℕ) (w : Edge n → ℝ) (r X : ℝ) (T : ℕ) (A : Finset (Fin n)) :
    Set (Fin T → Edge n × Bool) :=
  {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
    ((path gateStep A ω b).card : ℝ) + X ≤ (wallSpeed q - r) * ∑ i ∈ Ico a b, cutW w (path gateStep A ω i) +
      (path gateStep A ω a).card}

private theorem mem_growthBad {q : ℕ} {w : Edge n → ℝ} {r X : ℝ} {T : ℕ} {A : Finset (Fin n)}
    {ω : Fin T → Edge n × Bool} : ω ∈ growthBad q w r X T A ↔ ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧
      ((path gateStep A ω b).card : ℝ) + X ≤ (wallSpeed q - r) * ∑ i ∈ Ico a b, cutW w (path gateStep A ω i) +
        (path gateStep A ω a).card := Iff.rfl

/-- The words for which the set `D` is lost between some two times, too quickly. -/
private def lossBad (w : Edge n → ℝ) (X : ℝ) (T : ℕ) (A D : Finset (Fin n)) : Set (Fin T → Edge n × Bool) :=
  {ω | ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧ D ⊆ path gateStep A ω a ∧
    Disjoint D (path gateStep A ω b) ∧ X ≤ D.card - cutW w D * ((b : ℝ) - a)}

private theorem mem_lossBad {w : Edge n → ℝ} {X : ℝ} {T : ℕ} {A D : Finset (Fin n)}
    {ω : Fin T → Edge n × Bool} : ω ∈ lossBad w X T A D ↔ ∃ a b : ℕ, a ≤ b ∧ b ≤ T ∧ D ⊆ path gateStep A ω a ∧
      Disjoint D (path gateStep A ω b) ∧ X ≤ D.card - cutW w D * ((b : ℝ) - a) := Iff.rfl

/-- On a connected graph a set that is not absorbed has a boundary edge. -/
private theorem one_le_card_bd_of_not_absorbed (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    {D : Finset (Fin n)} (hD : ¬ Absorbed D) : 1 ≤ (bd G D).card := by
  have h1 : D ≠ ∅ := fun h => hD (Or.inl h)
  have h2 : D ≠ univ := fun h => hD (Or.inr h)
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 h1
  obtain ⟨y, hy⟩ : ∃ y, y ∉ D := by
    by_contra hc
    exact h2 (eq_univ_iff_forall.2 fun y => not_not.1 fun hy => hc ⟨y, hy⟩)
  exact one_le_card_bd G hG hx hy

/-- **The union bound.** After `T ≥ (ℓ / v + θ n) E` gates the chain is absorbed unless one of the two estimates
fails. -/
theorem wordProb_notAbs_le {q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected)
    (A : Finset (Fin n)) {δ θ r η : ℝ} {B T : ℕ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hθδ : θ ≤ δ) (hr : r = θ / 20)
    (hη : η = θ ^ 2 / 48) (hB : 64 / η ≤ B) (hn : 8 * (B : ℝ) ^ B ≤ η * n) (hE : 1 ≤ reE G)
    (hT : (((lowDegree G (δ * n)).card : ℝ) / wallSpeed q + θ * n) * reE G ≤ T) :
    wordProb (letterLaw q (reW G)) T {ω | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} ≤
      ((T : ℝ) + 1) * Real.exp (-(r * (η * n))) +
        2 * ((n : ℝ) ^ 2 + 1) ^ (2 * B ^ B) * (((T : ℝ) + 1) * Real.exp (-(η * n / 2))) := by
  have h0 : ∀ e, 0 ≤ reW G e := reW_nonneg G
  have h1 : ∑ e, reW G e = 1 := sum_reW hE
  have hπ0 : ∀ x, 0 ≤ letterLaw q (reW G) x := letterLaw_nonneg q h0
  have hr0 : 0 < r := by linarith only [hr, hθ0]
  have hr1 : r ≤ 1 := by linarith only [hr, hθ1]
  obtain ⟨F, hF⟩ : ∃ F : Finset (Finset (Fin n)),
      F = (univ : Finset (Finset (Fin n))).filter fun D => (bd G D).card ≤ 2 * B ^ B := ⟨_, rfl⟩
  have hmemF : ∀ D : Finset (Fin n), (bd G D).card ≤ 2 * B ^ B → D ∈ F := by
    intro D hD
    rw [hF]
    exact mem_filter.2 ⟨mem_univ D, hD⟩
  have hFcard : (F.card : ℝ) ≤ 2 * ((n : ℝ) ^ 2 + 1) ^ (2 * B ^ B) := by
    have h := card_small_boundary_le G hG (2 * B ^ B)
    rw [← hF] at h
    exact_mod_cast h
  have hlow : ∀ x, x ∉ lowDegree G (δ * n) → θ * n ≤ deg G x := by
    intro x hx
    have hx' : ¬ (((univ.filter (G.Adj x)).card : ℝ) < δ * n) := by
      intro h
      apply hx
      unfold lowDegree
      exact mem_filter.2 ⟨mem_univ x, h⟩
    have h2 : θ * n ≤ δ * n := mul_le_mul_of_nonneg_right hθδ (Nat.cast_nonneg n)
    exact h2.trans (not_lt.1 hx')
  have hsub : {ω : Fin T → Edge n × Bool | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} ⊆
      growthBad q (reW G) r (η * n) T A ∪ ⋃ D ∈ F, lossBad (reW G) (η * n / 2) T A D := by
    intro ω hω
    have hω' : ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t) := hω
    by_contra hcon
    have hg : ω ∉ growthBad q (reW G) r (η * n) T A := fun h => hcon (Set.mem_union_left _ h)
    have hl : ∀ D ∈ F, ω ∉ lossBad (reW G) (η * n / 2) T A D := fun D hD h =>
      hcon (Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨D, hD, h⟩))
    have hgrow : ∀ a b : ℕ, a ≤ b → b ≤ T →
        (wallSpeed q - r) * ∑ i ∈ Ico a b, cutW (reW G) (path gateStep A ω i) ≤
          ((path gateStep A ω b).card : ℝ) - ((path gateStep A ω a).card : ℝ) + η * n := by
      intro a b hab hbT
      exact not_lt.1 fun hc => hg (mem_growthBad.2 ⟨a, b, hab, hbT, by linarith only [hc]⟩)
    have hloss : ∀ D : Finset (Fin n), (bd G D).card ≤ 2 * B ^ B → ∀ a b : ℕ, a ≤ b → b ≤ T →
        D ⊆ path gateStep A ω a → Disjoint D (path gateStep A ω b) →
          (D.card : ℝ) - cutW (reW G) D * ((b : ℝ) - a) < η * n / 2 := by
      intro D hD a b hab hbT hDa hDb
      exact not_le.1 fun hc => hl D (hmemF D hD) (mem_lossBad.2 ⟨a, b, hab, hbT, hDa, hDb, hc⟩)
    have hfin := length_le_of_growth_of_loss G (lowDegree G (δ * n)) (path gateStep A ω) (three_fifths_le_speed hq)
      (speed_le_one q) hθ0 hθ1 hr hη hB hn hE hlow
      (fun i hi => one_le_card_bd_of_not_absorbed G hG (hω' i hi)) hgrow hloss
    linarith only [hfin, hT]
  have hmono : wordProb (letterLaw q (reW G)) T {ω | ∀ t ≤ T, ¬ Absorbed (path gateStep A ω t)} ≤
      wordProb (letterLaw q (reW G)) T
        (growthBad q (reW G) r (η * n) T A ∪ ⋃ D ∈ F, lossBad (reW G) (η * n / 2) T A D) :=
    wordEx_mono hπ0 fun ω => Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) ω
  have hgr : wordProb (letterLaw q (reW G)) T (growthBad q (reW G) r (η * n) T A) ≤
      ((T : ℝ) + 1) * Real.exp (-(r * (η * n))) := growth_event hq h0 h1 hr0 hr1 (η * n) T A
  have hlo : ∀ D ∈ F, wordProb (letterLaw q (reW G)) T (lossBad (reW G) (η * n / 2) T A D) ≤
      ((T : ℝ) + 1) * Real.exp (-(η * n / 2)) := fun D _ => loss_event hq h0 h1 D (η * n / 2) T A
  have hT0 : (0 : ℝ) ≤ ((T : ℝ) + 1) * Real.exp (-(η * n / 2)) :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hun : wordProb (letterLaw q (reW G)) T (⋃ D ∈ F, lossBad (reW G) (η * n / 2) T A D) ≤
      2 * ((n : ℝ) ^ 2 + 1) ^ (2 * B ^ B) * (((T : ℝ) + 1) * Real.exp (-(η * n / 2))) := by
    calc wordProb (letterLaw q (reW G)) T (⋃ D ∈ F, lossBad (reW G) (η * n / 2) T A D)
        ≤ ∑ D ∈ F, wordProb (letterLaw q (reW G)) T (lossBad (reW G) (η * n / 2) T A D) :=
          wordProb_biUnion_le hπ0 F fun D => lossBad (reW G) (η * n / 2) T A D
      _ ≤ ∑ _D ∈ F, ((T : ℝ) + 1) * Real.exp (-(η * n / 2)) := Finset.sum_le_sum hlo
      _ = (F.card : ℝ) * (((T : ℝ) + 1) * Real.exp (-(η * n / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((n : ℝ) ^ 2 + 1) ^ (2 * B ^ B) * (((T : ℝ) + 1) * Real.exp (-(η * n / 2))) :=
          mul_le_mul_of_nonneg_right hFcard hT0
  exact hmono.trans ((wordProb_union_le hπ0 _ _).trans (add_le_add hgr hun))

/-! ## Large `n` -/

/-- A power of `n` is at most an exponential function of `n` for large `n`. -/
private theorem exists_pow_le_exp (C : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C * (n : ℝ) ^ k ≤ Real.exp (c * n) := by
  have h1 : Filter.Tendsto (fun n : ℕ => C / c ^ k * ((c * n) ^ k * Real.exp (-(c * n)))) Filter.atTop
      (nhds (C / c ^ k * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).const_mul _
  rw [mul_zero] at h1
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, C / c ^ k * ((c * n) ^ k * Real.exp (-(c * n))) ≤ 1 :=
    h1.eventually (ge_mem_nhds (by norm_num))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 h2
  refine ⟨n₀, fun n hn => ?_⟩
  have h3 : C / c ^ k * ((c * n) ^ k * Real.exp (-(c * n))) ≤ 1 := hn₀ n hn
  have hck : c ^ k ≠ 0 := (pow_pos hc k).ne'
  have e : C / c ^ k * ((c * n) ^ k * Real.exp (-(c * n))) = C * (n : ℝ) ^ k * Real.exp (-(c * n)) := by
    calc C / c ^ k * ((c * n) ^ k * Real.exp (-(c * n)))
        = C / c ^ k * c ^ k * ((n : ℝ) ^ k * Real.exp (-(c * n))) := by
          rw [mul_pow]
          ring
      _ = C * (n : ℝ) ^ k * Real.exp (-(c * n)) := by rw [div_mul_cancel₀ _ hck, mul_assoc]
  rw [e, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h3
  exact h3

/-- The two error probabilities together are at most `exp (- c n)` with `c = r η / 2`. -/
private theorem prob_arith {m : ℕ} {T r η : ℝ} (hn : (1 : ℝ) ≤ n) (hT0 : 0 ≤ T + 1)
    (hT : T + 1 ≤ 4 * (n : ℝ) ^ 3) (hη : 0 ≤ η) (hr : r ≤ 1 / 2)
    (h : 12 * 2 ^ m * (n : ℝ) ^ (2 * m + 3) ≤ Real.exp (r * η / 2 * n)) :
    (T + 1) * Real.exp (-(r * (η * n))) + 2 * ((n : ℝ) ^ 2 + 1) ^ m * ((T + 1) * Real.exp (-(η * n / 2))) ≤
      Real.exp (-(r * η / 2 * n)) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-(r * (η * n))) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact (Real.exp_pos _).le
  have hy : Real.exp (-(η * n / 2)) ≤ x := by
    rw [hx]
    refine Real.exp_le_exp.2 ?_
    have h1 : r * (η * n) ≤ 1 / 2 * (η * n) := mul_le_mul_of_nonneg_right hr (mul_nonneg hη hn0)
    linarith only [h1]
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 * (n : ℝ) ^ 2) ^ m := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact one_le_pow₀ (by linarith only [hn2])
  have hP2 : ((n : ℝ) ^ 2 + 1) ^ m ≤ P := by
    rw [hP]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn2]) m
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 4 * (n : ℝ) ^ 3 * x := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by
    rw [hZ]
    exact mul_nonneg (by positivity) hx0
  have h1 : (T + 1) * x ≤ Z := by
    rw [hZ]
    exact mul_le_mul_of_nonneg_right hT hx0
  have h2 : (T + 1) * Real.exp (-(η * n / 2)) ≤ Z := by
    rw [hZ]
    exact mul_le_mul hT hy (Real.exp_pos _).le (by positivity)
  have h3 : 2 * ((n : ℝ) ^ 2 + 1) ^ m * ((T + 1) * Real.exp (-(η * n / 2))) ≤ 2 * P * Z :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP2 (by norm_num)) h2 (mul_nonneg hT0 (Real.exp_pos _).le)
      (by linarith only [hP1])
  have h4 : Z ≤ P * Z := le_mul_of_one_le_left hZ0 hP1
  have h5 : 12 * P * (n : ℝ) ^ 3 ≤ Real.exp (r * η / 2 * n) := by
    have e1 : (2 * (n : ℝ) ^ 2) ^ m = 2 ^ m * (n : ℝ) ^ (2 * m) := by rw [mul_pow, ← pow_mul]
    have e2 : (n : ℝ) ^ (2 * m + 3) = (n : ℝ) ^ (2 * m) * (n : ℝ) ^ 3 := pow_add _ _ _
    calc 12 * P * (n : ℝ) ^ 3 = 12 * 2 ^ m * (n : ℝ) ^ (2 * m + 3) := by
          rw [hP, e1, e2]
          ring
      _ ≤ Real.exp (r * η / 2 * n) := h
  have h6 : x = Real.exp (-(r * η / 2 * n)) * Real.exp (-(r * η / 2 * n)) := by
    rw [hx, ← Real.exp_add]
    congr 1
    ring
  have h7 : Real.exp (r * η / 2 * n) * x = Real.exp (-(r * η / 2 * n)) := by
    rw [h6, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [← hx]
  calc (T + 1) * x + 2 * ((n : ℝ) ^ 2 + 1) ^ m * ((T + 1) * Real.exp (-(η * n / 2)))
      ≤ Z + 2 * P * Z := add_le_add h1 h3
    _ ≤ 3 * (P * Z) := by linarith only [h4]
    _ = 12 * P * (n : ℝ) ^ 3 * x := by
        rw [hZ]
        ring
    _ ≤ Real.exp (r * η / 2 * n) * x := mul_le_mul_of_nonneg_right h5 hx0
    _ = Real.exp (-(r * η / 2 * n)) := h7

theorem notAbs_le_exp {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → ∀ (A : Finset (Fin n)) (T : ℕ),
      (((lowDegree G (δ * n)).card : ℝ) / wallSpeed q + δ * n) * reE G ≤ T →
        ∑ D, (annVoter q (reW G) ^ T) A D * Coins.notAbs D ≤ Real.exp (-(c * n)) := by
  -- the constants
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min δ 1 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min hδ one_pos
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact min_le_right _ _
  have hθδ : θ ≤ δ := by
    rw [hθ]
    exact min_le_left _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = θ / 20 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = θ ^ 2 / 48 := ⟨_, rfl⟩
  have hr0 : 0 < r := by linarith only [hr, hθ0]
  have hr1 : r ≤ 1 / 2 := by linarith only [hr, hθ1]
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  have hη1 : η ≤ 1 := by
    have h : θ * θ ≤ θ := mul_le_of_le_one_left hθ0.le hθ1
    rw [hη, sq]
    linarith only [h, hθ1]
  obtain ⟨B, hB⟩ := exists_nat_ge (64 / η)
  have hB1 : (1 : ℝ) ≤ B := one_le_base hη0 hη1 hB
  have hc : 0 < r * η / 2 := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (8 * (B : ℝ) ^ B / η)
  obtain ⟨n₂, hn₂⟩ := exists_pow_le_exp (12 * 2 ^ (2 * B ^ B)) (2 * (2 * B ^ B) + 3) hc
  refine ⟨r * η / 2, hc, max n₁ n₂, ?_⟩
  intro n hn G _ hG A T hT
  -- the number of sites and of edges
  have hnB : 8 * (B : ℝ) ^ B ≤ η * n := by
    have h1 : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left n₁ n₂).trans hn
    have h2 : 8 * (B : ℝ) ^ B ≤ n * η := (div_le_iff₀ hη0).1 (hn₁.trans h1)
    linarith only [h2]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn8 : (8 : ℝ) ≤ n := by
    have h1 : (1 : ℝ) ≤ (B : ℝ) ^ B := one_le_pow₀ hB1
    have h2 : η * n ≤ n := mul_le_of_le_one_left hn0 hη1
    linarith only [h1, h2, hnB]
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn8]
  have hn8' : 8 ≤ n := by exact_mod_cast hn8
  have hE : 1 ≤ reE G := reE_pos (by omega) hG
  have hE0 : (0 : ℝ) ≤ reE G := Nat.cast_nonneg _
  have hE2 : (reE G : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h := two_mul_reE_le_sq G
    linarith only [h]
  have hv := three_fifths_le_speed hq
  have hv0 : 0 < wallSpeed q := by linarith only [hv]
  -- the number of gates that is used
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = ((lowDegree G (δ * n)).card : ℝ) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact Nat.cast_nonneg _
  have hℓn : ℓ ≤ n := by
    have h := Finset.card_le_univ (lowDegree G (δ * n))
    rw [Fintype.card_fin] at h
    rw [hℓ]
    exact_mod_cast h
  rw [← hℓ] at hT
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (ℓ / wallSpeed q + θ * n) * reE G := ⟨_, rfl⟩
  have hθn : θ * n ≤ δ * n := mul_le_mul_of_nonneg_right hθδ hn0
  have hYT : Y ≤ T := by
    rw [hY]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hθn]) hE0).trans hT
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (add_nonneg (div_nonneg hℓ0 hv0.le) (mul_nonneg hθ0.le hn0)) hE0
  have hY1 : Y ≤ 4 / 3 * (n : ℝ) ^ 3 := by
    have h1 : ℓ / wallSpeed q ≤ 5 / 3 * n := by
      rw [div_le_iff₀ hv0]
      have h2 : (n : ℝ) * (3 / 5) ≤ n * wallSpeed q := mul_le_mul_of_nonneg_left hv hn0
      linarith only [h2, hℓn]
    have h3 : θ * n ≤ n := mul_le_of_le_one_left hn0 hθ1
    calc Y = (ℓ / wallSpeed q + θ * n) * reE G := hY
      _ ≤ 8 / 3 * n * ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul (by linarith only [h1, h3]) hE2 hE0 (by positivity)
      _ = 4 / 3 * (n : ℝ) ^ 3 := by ring
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, T₀ = ⌈Y⌉₊ := ⟨_, rfl⟩
  have hT₀T : T₀ ≤ T := by
    rw [hT₀]
    exact Nat.ceil_le.2 hYT
  have hYT₀ : Y ≤ T₀ := by
    rw [hT₀]
    exact Nat.le_ceil Y
  have hT₀Y : (T₀ : ℝ) < Y + 1 := by
    rw [hT₀]
    exact Nat.ceil_lt_add_one hY0
  have hT₀n : (T₀ : ℝ) + 1 ≤ 4 * (n : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    linarith only [h1, hT₀Y, hY1]
  have hanti : ∑ D, (annVoter q (reW G) ^ T) A D * Coins.notAbs D ≤
      ∑ D, (annVoter q (reW G) ^ T₀) A D * Coins.notAbs D :=
    notAbs_antitone q (reW_nonneg G) (sum_reW hE) A hT₀T
  refine hanti.trans ?_
  rw [notAbs_eq_wordProb q (reW G) T₀ A]
  rw [hY, hℓ] at hYT₀
  have hmain := wordProb_notAbs_le hq G hG A hθ0 hθ1 hθδ hr hη hB hnB hE hYT₀
  exact hmain.trans (prob_arith hn1 (by positivity) hT₀n hη0.le hr1 (hn₂ n ((le_max_right n₁ n₂).trans hn)))

end StrongDesign.SlowestGraph

end
