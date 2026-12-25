import RqcLean.Matrix.Projections.CommutingFamilies

/-!
# Even and odd projections along a path

Let `P₀, …, P_{N−1}` be symmetric projections on a finite-dimensional complex inner product space such that
non-neighbours commute and neighbours satisfy `‖P_{i+1} P_i − G‖ ≤ η` for a projection `G` onto common fixed vectors.
This file bounds the inner products between the kernels of the projections with even index and the kernels of those
with odd index, and the norm of the resulting matrix of bounds.

## Main results

* `pathWeight η i j`: the number `η` if `i` and `j` are neighbours and `0` otherwise;
* `symProj_norm_swap_sub_le`: `‖P' P − G‖ ≤ η` implies `‖P P' − G‖ ≤ η`;
* `symProj_norm_sub_le_of_ker`: if `‖P' P − G‖ ≤ η`, `P a = 0` and `a` is orthogonal to `ker P ∩ ker P'`, then
  `‖(1 − P') a‖ ≤ η ‖a‖`;
* **`inner_le_pathWeight`**: if `P_i a = 0`, `P_j b = 0` and `a` is orthogonal to `ker P_i ∩ ker P_j`, then
  `‖⟨a, b⟩‖ ≤ pathWeight η i j ‖a‖ ‖b‖`, for `i` even and `j` odd;
* **`sum_pathWeight_sq_le`**: the matrix `pathWeight η i j` with `i` even and `j` odd has norm at most
  `2 η cos (π / (N + 1))`;
* `two_mul_cos_path_nonneg`: this number is nonnegative for `N ≥ 1` and `η ≥ 0`;
* **`hsRe_even_odd_sub_le`**: for Hilbert–Schmidt projections `E₀, …, E_{N−1}` on matrices with these properties, the
  projections `A`, `B`, `F` onto the common fixed points of the even ones, of the odd ones and of all of them satisfy
  `‖A B − F‖ ≤ 2 η cos (π / (N + 1))`.
-/

noncomputable section

namespace Rqc

/-- The weight `η` for neighbours `i`, `j` on a path, and `0` for all other pairs. -/
def pathWeight (η : ℝ) (i j : ℕ) : ℝ := if i + 1 = j ∨ j + 1 = i then η else 0

section Projections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- If `‖P' P − G‖ ≤ η`, then `‖P P' − G‖ ≤ η`: the two operators are adjoint to each other. -/
theorem symProj_norm_swap_sub_le {P P' G : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hP' : P'.IsSymmetricProjection) (hG : G.IsSymmetricProjection) {η : ℝ}
    (hle : ∀ x, ‖P' (P x) - G x‖ ≤ η * ‖x‖) (x : V) : ‖P (P' x) - G x‖ ≤ η * ‖x‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = P (P' x) - G x := ⟨_, rfl⟩
  have e : inner ℂ y y = inner ℂ (P' (P y) - G y) x := by
    rw [inner_sub_left, hP'.isSymmetric, hP.isSymmetric, hG.isSymmetric, ← inner_sub_right, ← hy]
  have h1 : ‖y‖ ^ 2 ≤ ‖P' (P y) - G y‖ * ‖x‖ := by
    have h : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [← h, e]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (hle y) (norm_nonneg x))
  have h3 : 0 ≤ η * ‖x‖ := (norm_nonneg _).trans (hle x)
  rw [← hy]
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rwa [← h]
  · exact le_of_mul_le_mul_left (by linarith only [h2]) h

/-- Let `P G = G`, `P' G = G` and `‖P' P − G‖ ≤ η`. If `P a = 0` and `a` is orthogonal to `ker P ∩ ker P'`, then
`‖(1 − P') a‖ ≤ η ‖a‖`. -/
theorem symProj_norm_sub_le_of_ker [FiniteDimensional ℂ V] {P P' G : V →ₗ[ℂ] V} (hP : P.IsSymmetricProjection)
    (hP' : P'.IsSymmetricProjection) (hG : G.IsSymmetricProjection) (hPG : ∀ x, P (G x) = G x)
    (hP'G : ∀ x, P' (G x) = G x) {η : ℝ} (hη : 0 ≤ η) (hle : ∀ x, ‖P' (P x) - G x‖ ≤ η * ‖x‖) {a : V}
    (ha : P a = 0) (hort : ∀ w, P w = 0 → P' w = 0 → inner ℂ w a = 0) : ‖a - P' a‖ ≤ η * ‖a‖ := by
  -- `a` lies in `ran P + ran P'`
  obtain ⟨s, hs, k, hk, hsk⟩ := (LinearMap.range P ⊔ LinearMap.range P').exists_add_mem_mem_orthogonal a
  have hkP : P k = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hP.isSymmetric, symProj_idem hP, ← hP.isSymmetric]
    exact hk _ (Submodule.mem_sup_left ⟨k, rfl⟩)
  have hkP' : P' k = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hP'.isSymmetric, symProj_idem hP', ← hP'.isSymmetric]
    exact hk _ (Submodule.mem_sup_right ⟨k, rfl⟩)
  have hk0 : k = 0 := by
    have h := hort k hkP hkP'
    rwa [hsk, inner_add_right, inner_eq_zero_symm.1 (hk s hs), zero_add, inner_self_eq_zero] at h
  rw [hk0, add_zero] at hsk
  -- `a = u + v` with `u ∈ ran P`, `v ∈ ran P'` and `G u = 0`
  obtain ⟨u, v, hu, hv, hGu, huv⟩ : ∃ u v, P u = u ∧ P' v = v ∧ G u = 0 ∧ u + v = a := by
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hs
    refine ⟨P y - G (P y), P' z + G (P y), ?_, ?_, ?_, by rw [hsk, ← hyz]; abel⟩
    · rw [map_sub, symProj_idem hP, hPG]
    · rw [map_add, symProj_idem hP', hP'G]
    · rw [map_sub, symProj_idem hG, sub_self]
  have hcross := symProj_norm_cross_le hP hP' hη hu (by simpa [hu, hGu] using hle u)
  have e1 : a - P' a = u - P' u := by rw [← huv, map_add, hv]; abel
  -- `‖c‖² = ⟨a, (1 − P) c⟩` for `c = (1 − P') a`
  have e2 : inner ℂ a (u - P' u) = -inner ℂ a (P' u - P (P' u)) := by
    have z : ∀ y, inner ℂ a (P y) = 0 := fun y => by rw [← hP.isSymmetric, ha, inner_zero_left]
    have zu : inner ℂ a u = 0 := by simpa [hu] using z u
    rw [inner_sub_right, inner_sub_right a (P' u), zu, z]
    ring
  have h1 : ‖u - P' u‖ ^ 2 ≤ ‖a‖ * ‖P' u - P (P' u)‖ := by
    rw [← e1, ← symProj_re_inner_sub hP' a, e1, e2, ← inner_neg_right, ← norm_neg (P' u - P (P' u))]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hcross (norm_nonneg a))
  rw [e1]
  rcases (norm_nonneg (u - P' u)).eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left (by linarith only [h2]) h

/-- **Kernels of an even and an odd projection.** Let `P₀, …, P_{N−1}` be symmetric projections such that
non-neighbours commute and neighbours satisfy `‖P_{i+1} P_i − G‖ ≤ η` for a projection `G` with
`P_i G = P_{i+1} G = G`. Let `i` be even, `j` odd, `P_i a = 0`, `P_j b = 0`, and let `a` be orthogonal to
`ker P_i ∩ ker P_j`. Then `‖⟨a, b⟩‖ ≤ pathWeight η i j ‖a‖ ‖b‖`. -/
theorem inner_le_pathWeight [FiniteDimensional ℂ V] {N : ℕ} {P : Fin N → V →ₗ[ℂ] V}
    (hP : ∀ i, (P i).IsSymmetricProjection)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ x, P i (P j x) = P j (P i x)) {η : ℝ} (hη : 0 ≤ η)
    (hnb : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : V →ₗ[ℂ] V, G.IsSymmetricProjection ∧ (∀ x, P i (G x) = G x) ∧
      (∀ x, P j (G x) = G x) ∧ ∀ x, ‖P j (P i x) - G x‖ ≤ η * ‖x‖)
    {i j : Fin N} (hi : i.1 % 2 = 0) (hj : j.1 % 2 = 1) {a b : V} (ha : P i a = 0) (hb : P j b = 0)
    (hort : ∀ w, P i w = 0 → P j w = 0 → inner ℂ w a = 0) :
    ‖inner ℂ a b‖ ≤ pathWeight η i j * ‖a‖ * ‖b‖ := by
  -- it suffices to bound `(1 − P_j) a`
  have key : ‖a - P j a‖ ≤ pathWeight η i j * ‖a‖ → ‖inner ℂ a b‖ ≤ pathWeight η i j * ‖a‖ * ‖b‖ := fun h => by
    have e : inner ℂ a b = inner ℂ (a - P j a) b := by
      rw [inner_sub_left, (hP j).isSymmetric, hb, inner_zero_right, sub_zero]
    rw [e]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg b))
  refine key ?_
  unfold pathWeight
  by_cases h1 : i.1 + 1 = j.1
  · obtain ⟨G, hG, g1, g2, g3⟩ := hnb i j h1
    simpa [h1] using symProj_norm_sub_le_of_ker (hP i) (hP j) hG g1 g2 hη g3 ha hort
  by_cases h2 : j.1 + 1 = i.1
  · obtain ⟨G, hG, g1, g2, g3⟩ := hnb j i h2
    simpa [h2] using symProj_norm_sub_le_of_ker (hP i) (hP j) hG g2 g1 hη
      (symProj_norm_swap_sub_le (hP j) (hP i) hG g3) ha hort
  -- commuting case: `(1 − P_j) a` lies in both kernels
  have hc : P i (P j a) = P j (P i a) := by
    rcases Nat.lt_or_ge i.1 j.1 with h | h
    · exact hcomm i j (by omega) a
    · exact (hcomm j i (by omega) a).symm
  have h3 : inner ℂ (a - P j a) a = 0 :=
    hort _ (by rw [map_sub, hc, ha, map_zero, sub_zero]) (by rw [map_sub, symProj_idem (hP j), sub_self])
  have h4 : ‖a - P j a‖ ^ 2 = 0 := by
    rw [← symProj_re_inner_sub (hP j), inner_eq_zero_symm.1 h3, Complex.zero_re]
  have h5 : ‖a - P j a‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 h4
  simp [h1, h2, h5]

end Projections

/-! ### The matrix of weights -/

/-- `2 η cos (π / (N + 1)) ≥ 0` for `N ≥ 1` and `η ≥ 0`. For `N = 0` the number is `−2 η`. -/
theorem two_mul_cos_path_nonneg {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ 2 * η * Real.cos (Real.pi / (N + 1)) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : Real.pi / (N + 1) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith only [h1])
  have h3 : 0 ≤ Real.pi / (N + 1) := by positivity
  have h4 : 0 ≤ Real.cos (Real.pi / (N + 1)) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [h3, Real.pi_pos]) h2
  positivity

/-- A sum over a subtype of `Fin N` as a sum over `Fin N`. -/
theorem sum_subtype_eq_sum_ite {N : ℕ} (p : Fin N → Prop) [DecidablePred p] (g : Fin N → ℝ) :
    ∑ i : {i : Fin N // p i}, g i.1 = ∑ i, if p i then g i else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) g).symm

/-- `sum_pathWeight_sq_le` for `η = 1`, with functions on `Fin N`: `f` vanishes on odd indices, and `z` is the image of
`f` on odd indices and vanishes on even ones. -/
theorem sum_sq_le_of_neighbour_image {N : ℕ} (hN : 1 ≤ N) {f z : Fin N → ℝ} (hf : ∀ i : Fin N, i.1 % 2 = 1 → f i = 0)
    (hz : ∀ j : Fin N, z j = if j.1 % 2 = 1 then ∑ i : Fin N, pathWeight 1 i j * f i else 0) :
    ∑ j, z j ^ 2 ≤ (2 * Real.cos (Real.pi / (N + 1))) ^ 2 * ∑ i, f i ^ 2 := by
  have hz0 : ∀ i : Fin N, i.1 % 2 = 0 → z i = 0 := fun i hi => by rw [hz]; simp [hi]
  -- `Σ z² = Σ_{i + 1 = j} (f i z j + z i f j)`
  have hZ : ∑ j, z j ^ 2 = ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then f i * z j + z i * f j else 0) := by
    have e1 : ∀ j : Fin N, z j ^ 2 = ∑ i : Fin N, ((if i.1 + 1 = j.1 then f i * z j else 0) +
        (if j.1 + 1 = i.1 then z j * f i else 0)) := fun j => by
      rcases Nat.mod_two_eq_zero_or_one j.1 with h | h
      · simp [hz0 j h]
      · have e : z j = ∑ i : Fin N, pathWeight 1 i j * f i := by rw [hz]; simp [h]
        rw [sq]
        nth_rewrite 1 [e]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold pathWeight
        by_cases h1 : i.1 + 1 = j.1
        · have h2 : ¬ j.1 + 1 = i.1 := by omega
          simp [h1, h2]
        · by_cases h2 : j.1 + 1 = i.1
          · simp [h1, h2, mul_comm]
          · simp [h1, h2]
    simp only [e1, Finset.sum_add_distrib]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  -- the path bound for `f + t z`
  have hpath : ∀ t : ℝ, t * ∑ j, z j ^ 2 ≤
      Real.cos (Real.pi / (N + 1)) * (∑ i, f i ^ 2 + t ^ 2 * ∑ j, z j ^ 2) := fun t => by
    have h := sum_neighbour_mul_le_cos fun i => f i + t * z i
    have e1 : ∑ i : Fin N, ∑ j : Fin N, (if i.1 + 1 = j.1 then (f i + t * z i) * (f j + t * z j) else 0) =
        t * ∑ j, z j ^ 2 := by
      rw [hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
        · rw [hz0 i h, hf j (by omega)]; ring
        · rw [hf i h, hz0 j (by omega)]; ring
      · simp
    have e2 : ∑ i, (f i + t * z i) ^ 2 = ∑ i, f i ^ 2 + t ^ 2 * ∑ j, z j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
      · rw [hz0 i h]; ring
      · rw [hf i h]; ring
    rwa [e1, e2] at h
  have hc : 0 ≤ Real.cos (Real.pi / (N + 1)) := by
    have := two_mul_cos_path_nonneg hN zero_le_one
    linarith only [this]
  have hS : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  generalize Real.cos (Real.pi / (N + 1)) = c at hpath hc ⊢
  generalize ∑ j, z j ^ 2 = S at hpath hS ⊢
  generalize ∑ i, f i ^ 2 = X at hpath ⊢
  rcases hc.eq_or_lt with h | h
  · have := hpath 1
    rw [← h] at this ⊢
    linarith only [this]
  · have h1 := mul_le_mul_of_nonneg_left (hpath (1 / (2 * c))) (show 0 ≤ 4 * c by positivity)
    have e1 : 4 * c * (1 / (2 * c) * S) = 2 * S := by field_simp; ring
    have e2 : 4 * c * (c * (X + (1 / (2 * c)) ^ 2 * S)) = (2 * c) ^ 2 * X + S := by field_simp; ring
    rw [e1, e2] at h1
    linarith only [h1]

/-- **Norm of the matrix of weights.** The matrix `pathWeight η i j` with `i` even and `j` odd, `i, j < N`, has norm at
most `2 η cos (π / (N + 1))`. -/
theorem sum_pathWeight_sq_le {N : ℕ} (η : ℝ) (ξ : {i : Fin N // i.1 % 2 = 0} → ℝ) :
    ∑ j : {j : Fin N // j.1 % 2 = 1}, (∑ i, pathWeight η i.1.1 j.1.1 * ξ i) ^ 2 ≤
      (2 * η * Real.cos (Real.pi / (N + 1))) ^ 2 * ∑ i, ξ i ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨f, hfdef⟩ : ∃ f : Fin N → ℝ, ∀ i, f i = if h : i.1 % 2 = 0 then ξ ⟨i, h⟩ else 0 := ⟨_, fun _ => rfl⟩
  have hfξ : ∀ i : {i : Fin N // i.1 % 2 = 0}, ξ i = f i.1 := fun i => by rw [hfdef, dite_eq_left i.2]
  have hf : ∀ i : Fin N, i.1 % 2 = 1 → f i = 0 := fun i hi => by rw [hfdef]; simp [hi]
  obtain ⟨z, hz⟩ : ∃ z : Fin N → ℝ, ∀ j : Fin N, z j = if j.1 % 2 = 1 then ∑ i : Fin N, pathWeight 1 i j * f i else 0 :=
    ⟨_, fun _ => rfl⟩
  have hext : ∀ g : Fin N → ℝ, (∀ i : Fin N, i.1 % 2 = 1 → g i = 0) →
      ∑ i : {i : Fin N // i.1 % 2 = 0}, g i.1 = ∑ i, g i := fun g hg => by
    rw [sum_subtype_eq_sum_ite fun i : Fin N => i.1 % 2 = 0]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact (hg i (by omega)).symm
  have hX : ∑ i, ξ i ^ 2 = ∑ i, f i ^ 2 := by
    simp only [hfξ]
    exact hext (fun i => f i ^ 2) fun i hi => by simp [hf i hi]
  have hy : ∀ j : {j : Fin N // j.1 % 2 = 1}, ∑ i, pathWeight η i.1.1 j.1.1 * ξ i = η * z j.1 := fun j => by
    simp only [hfξ]
    rw [hext (fun i => pathWeight η i.1 j.1.1 * f i) fun i hi => by simp [hf i hi], hz]
    simp only [j.2, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold pathWeight
    split_ifs <;> simp
  have hS : ∑ j : {j : Fin N // j.1 % 2 = 1}, (η * z j.1) ^ 2 = η ^ 2 * ∑ j, z j ^ 2 := by
    rw [sum_subtype_eq_sum_ite (fun j : Fin N => j.1 % 2 = 1) fun j => (η * z j) ^ 2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · ring
    · rw [hz]; simp [h]
  have h := mul_le_mul_of_nonneg_left (sum_sq_le_of_neighbour_image hN hf hz) (sq_nonneg η)
  simp only [hy]
  rw [hS, hX]
  linarith only [h]

/-! ### Hilbert–Schmidt projections on matrices -/

/-- **The product of the even and the odd projections along a path.** Let `E₀, …, E_{N−1}`, `N ≥ 1`, be Hilbert–Schmidt
projections on matrices such that non-neighbours commute and neighbours satisfy `‖(E_{i+1} E_i − G) X‖ ≤ η ‖X‖` for a
projection `G` with `E_i G = E_{i+1} G = G`. Let `A`, `B`, `F` be the projections onto the common fixed points of the
`E_i` with `i` even, of those with `i` odd, and of all of them. Then
`‖(A B − F) X‖ ≤ 2 η cos (π / (N + 1)) ‖X‖`. -/
theorem hsRe_even_odd_sub_le {ι : Type*} [Fintype ι] {N : ℕ} (hN : 1 ≤ N)
    {E : Fin N → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {A B F : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : ∀ i, IsHSProjection (E i)) (hA : IsHSProjection A) (hB : IsHSProjection B) (hF : IsHSProjection F)
    (hAfix : ∀ X, A X = X ↔ ∀ i : Fin N, i.1 % 2 = 0 → E i X = X)
    (hBfix : ∀ X, B X = X ↔ ∀ i : Fin N, i.1 % 2 = 1 → E i X = X) (hFfix : ∀ X, F X = X ↔ A X = X ∧ B X = X)
    (hcomm : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ X, E i (E j X) = E j (E i X)) {η : ℝ} (hη : 0 ≤ η)
    (hnb : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, IsHSProjection G ∧
      (∀ X, E i (G X) = G X) ∧ (∀ X, E j (G X) = G X) ∧
      ∀ X, hsRe (E j (E i X) - G X) (E j (E i X) - G X) ≤ η ^ 2 * hsRe X X) (X : Matrix ι ι ℂ) :
    hsRe (A (B X) - F X) (A (B X) - F X) ≤ (2 * η * Real.cos (Real.pi / (N + 1))) ^ 2 * hsRe X X := by
  have hP : ∀ i, (hsOp (E i)).IsSymmetricProjection := fun i => (hE i).isSymmetricProjection_hsOp
  have hcomm' : ∀ i j : Fin N, i.1 + 1 < j.1 → ∀ x, hsOp (E i) (hsOp (E j) x) = hsOp (E j) (hsOp (E i) x) := by
    intro i j hij x
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, hcomm i j hij]
  have hpar : ∀ i j : Fin N, i.1 % 2 = j.1 % 2 → ∀ x, hsOp (E i) (hsOp (E j) x) = hsOp (E j) (hsOp (E i) x) := by
    intro i j hij x
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact hcomm' i j (by omega) x
    · rw [Fin.ext h]
    · exact (hcomm' j i (by omega) x).symm
  have hnb' : ∀ i j : Fin N, i.1 + 1 = j.1 → ∃ G : EuclideanSpace ℂ (ι × ι) →ₗ[ℂ] EuclideanSpace ℂ (ι × ι),
      G.IsSymmetricProjection ∧ (∀ x, hsOp (E i) (G x) = G x) ∧ (∀ x, hsOp (E j) (G x) = G x) ∧
        ∀ x, ‖hsOp (E j) (hsOp (E i) x) - G x‖ ≤ η * ‖x‖ := by
    intro i j hij
    obtain ⟨G, hG, h1, h2, h3⟩ := hnb i j hij
    refine ⟨hsOp G, hG.isSymmetricProjection_hsOp, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
      obtain ⟨Y, rfl⟩ := vecE.surjective x
    · simp only [hsOp_vecE, h1]
    · simp only [hsOp_vecE, h2]
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub, norm_sq_vecE, norm_sq_vecE]
      exact h3 Y
  have h := norm_layer_sub_le (P := fun i : {i : Fin N // i.1 % 2 = 0} => hsOp (E i.1))
    (R := fun j : {j : Fin N // j.1 % 2 = 1} => hsOp (E j.1)) (A := hsOp A) (B := hsOp B) (F := hsOp F)
    (c := fun i j => pathWeight η i.1.1 j.1.1) (fun i => hP i.1) (fun j => hP j.1)
    (fun i k => hpar i.1 k.1 (i.2.trans k.2.symm)) (fun j k => hpar j.1 k.1 (j.2.trans k.2.symm))
    hA.isSymmetricProjection_hsOp hB.isSymmetricProjection_hsOp hF.isSymmetricProjection_hsOp ?_ ?_ ?_
    (fun i j => by unfold pathWeight; split_ifs <;> simp [hη])
    (fun i j a b ha hb hort => inner_le_pathWeight hP hcomm' hη hnb' i.2 j.2 ha hb hort)
    (two_mul_cos_path_nonneg hN hη) (sum_pathWeight_sq_le η) (vecE X)
  · have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow, hsOp_vecE, hsOp_vecE, hsOp_vecE, ← map_sub, norm_sq_vecE, norm_sq_vecE] at h2
  all_goals
    intro x
    obtain ⟨Y, rfl⟩ := vecE.surjective x
    simp only [hsOp_vecE, EmbeddingLike.apply_eq_iff_eq, Subtype.forall]
  · exact hAfix Y
  · exact hBfix Y
  · exact hFfix Y

end Rqc

end
