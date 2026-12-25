import RqcLean.Matrix.Projections.SpinTriangle

/-!
# The site triangle on a Clifford-fixed vector

Let `J₁, J₂, J₃` be a spin triple (twice the spin operators), `E a` the projection onto `ker (J a)`, and let `y` be a
common eigenvector of the Casimir operator `J₁² + J₂² + J₃²`, with eigenvalue `l`, and of the triangle operator
`∑ a, (1 - E a)`, with eigenvalue `x`. If `y` is fixed by the quarter rotations about the three axes, then its weights
are multiples of `8`, and the three vectors `E a y` are exchanged by the rotations.

* `exists_top`: raising a weight vector ends at a vector of weight `ν ≥ 0` with `l = ν ^ 2 + 2 ν`;
* `site_eigen`: then `l = 4 j (j + 1)` with `j ∈ ℕ`, and `j = 0 = x`, or `4 ≤ j ≤ 7` and `x = l / 64`, or `j ≥ 8` and
  `x = 3`, or `j = 2 k ≥ 8` and `x = 2 - 2 P`, where `P = legendreZero k` is the value at `0` of the Legendre polynomial
  of degree `j`.

The rotations do not appear in the statements; the hypotheses are the consequences that the proof uses.
-/

open Complex Rqc

noncomputable section

namespace PathGap.Qubit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {J₁ J₂ J₃ : V →ₗ[ℂ] V}

omit [FiniteDimensional ℂ V] in
/-- The powers of the raising operator map weight vectors to weight vectors. -/
theorem raise_pow_eigen (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {w : V} (hC : Rqc.casimir J₁ J₂ J₃ w = (l : ℂ) • w)
    (h3 : J₃ w = (μ : ℂ) • w) (k : ℕ) :
    Rqc.casimir J₁ J₂ J₃ (((J₁ + I • J₂) ^ k) w) = (l : ℂ) • ((J₁ + I • J₂) ^ k) w ∧
      J₃ (((J₁ + I • J₂) ^ k) w) = ((μ + 2 * k : ℝ) : ℂ) • ((J₁ + I • J₂) ^ k) w := by
  induction k with
  | zero => simpa using ⟨hC, h3⟩
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨?_, ?_⟩
    · have h1 : ∀ x, Rqc.casimir J₁ J₂ J₃ ((J₁ + I • J₂) x) = (J₁ + I • J₂) (Rqc.casimir J₁ J₂ J₃ x) := fun x => by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, h.casimir_comm₁, h.casimir_comm₂]
      rw [h1, ih.1, map_smul]
    · rw [h.raise_eigen ih.2]
      congr 2
      push_cast; ring

/-- Raising a weight vector ends at a vector of weight `ν ≥ 0` with `l = ν ^ 2 + 2 ν`. -/
theorem exists_top (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {w : V} (hw : w ≠ 0)
    (hC : Rqc.casimir J₁ J₂ J₃ w = (l : ℂ) • w) (h3 : J₃ w = (μ : ℂ) • w) :
    ∃ k : ℕ, ((J₁ + I • J₂) ^ k) w ≠ 0 ∧ l = (μ + 2 * k) ^ 2 + 2 * (μ + 2 * k) ∧ 0 ≤ μ + 2 * k := by
  have hbound : ∀ k : ℕ, ((J₁ + I • J₂) ^ k) w ≠ 0 → 0 ≤ l - (μ + 2 * k) ^ 2 - 2 * (μ + 2 * k) ∧
      0 ≤ l - (μ + 2 * k) ^ 2 + 2 * (μ + 2 * k) := fun k hk => by
    obtain ⟨a, b⟩ := raise_pow_eigen h hC h3 k
    exact h.weight_le a (by rwa [eigProjL_eq_self b])
  have hex : ∃ k : ℕ, ((J₁ + I • J₂) ^ k) w = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := exists_nat_gt (|μ| + |l| + 1)
    have h1 := (hbound k (hne k)).1
    have h2 := neg_abs_le μ
    have h4 := le_abs_self l
    have h5 := abs_nonneg μ
    have h6 := abs_nonneg l
    nlinarith
  classical
  have hspec := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := fun h0 => hw (by rw [h0] at hspec; simpa using hspec)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hk0 : ((J₁ + I • J₂) ^ k) w ≠ 0 := Nat.find_min hex (by omega)
  rw [hk, Nat.succ_eq_add_one, pow_succ', Module.End.mul_apply] at hspec
  obtain ⟨a, b⟩ := raise_pow_eigen h hC h3 k
  have h1 := h.inner_raise (x := ((J₁ + I • J₂) ^ k) w) a b
  rw [hspec, inner_zero_left, eq_comm, mul_eq_zero, or_iff_left (inner_self_ne_zero.mpr hk0)] at h1
  have h2 : l - (μ + 2 * k) ^ 2 - 2 * (μ + 2 * k) = 0 := by exact_mod_cast h1
  exact ⟨k, hk0, by linarith, by linarith [(hbound k hk0).2]⟩

/-- Some weight component of a nonzero vector is nonzero. -/
theorem exists_eigProjL_ne_zero {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {y : V} (hy : y ≠ 0) : ∃ μ, eigProjL A μ y ≠ 0 := by
  by_contra hne
  push Not at hne
  exact hy (by simpa using eq_sum_eigProjL hA y ∅ fun μ _ => hne μ)

/-- If the weights of `y` are `0` and `±8`, then `A ^ 2 = 64 (1 - E)` on `y`. -/
theorem sq_apply_of_weights {A : V →ₗ[ℂ] V} (hA : A.IsSymmetric) {y : V}
    (hw : ∀ μ, eigProjL A μ y ≠ 0 → μ = 0 ∨ μ = 8 ∨ μ = -8) : A (A y) = (64 : ℂ) • (y - eigProjL A 0 y) := by
  classical
  have h1 := eq_sum_eigProjL hA y {0, 8, -8} fun μ hμ => by
    by_contra hne
    exact hμ (by simpa using hw μ hne)
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton] at h1
  have h2 : A y = (8 : ℂ) • eigProjL A 8 y - (8 : ℂ) • eigProjL A (-8) y := by
    conv_lhs => rw [h1]
    rw [map_add, map_add, apply_eigProjL, apply_eigProjL, apply_eigProjL]
    push_cast; module
  have h3 : y - eigProjL A 0 y = eigProjL A 8 y + eigProjL A (-8) y := by
    conv_lhs => enter [1]; rw [h1]
    abel
  rw [h2, h3, map_sub, map_smul, map_smul, apply_eigProjL, apply_eigProjL]
  push_cast; module

/-- The weights of a vector in spin `j` are at most `2 j`. -/
theorem abs_weight_le (h : SpinTriple J₁ J₂ J₃) {l μ : ℝ} {y : V} (hl : Rqc.casimir J₁ J₂ J₃ y = (l : ℂ) • y) {j : ℕ}
    (hj : l = 4 * j * (j + 1)) (hμ : eigProjL J₃ μ y ≠ 0) : |μ| ≤ 2 * j := by
  obtain ⟨a, b⟩ := h.weight_le hl hμ
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [abs_le]
  constructor <;> nlinarith

/-- If `ker J₁` contains a vector of spin `j` with a weight in `4 ℤ`, then `j` is even. -/
theorem even_of_climb (h : SpinTriple J₁ J₂ J₃) {l : ℝ} {w : V} (hC : Rqc.casimir J₁ J₂ J₃ w = (l : ℂ) • w)
    (h1 : J₁ w = 0) {m : ℤ} (hm : eigProjL J₃ (4 * m) w ≠ 0) {j : ℕ} (hj : l = 4 * j * (j + 1)) :
    ∃ k : ℕ, j = 2 * k := by
  have hex : ∃ n : ℕ, eigProjL J₃ (4 * (m + n)) w ≠ 0 ∧ l - (4 * (m + n)) ^ 2 - 2 * (4 * (m + n) : ℝ) = 0 := by
    by_contra hne
    push Not at hne
    have key : ∀ n : ℕ, eigProjL J₃ (4 * (m + n)) w ≠ 0 := fun n => by
      induction n with
      | zero => simpa using hm
      | succ n ih =>
        have h2 := h.climb hC h1 ih (hne n ih)
        convert h2 using 3
        push_cast; ring
    obtain ⟨n, hn⟩ := exists_nat_gt (|(m : ℝ)| + j)
    have h2 := abs_weight_le h hC hj (key n)
    have h3 := neg_abs_le (m : ℝ)
    have h4 := le_abs_self (4 * ((m : ℝ) + n))
    have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  obtain ⟨n, hn, h0⟩ := hex
  have h2 := (h.weight_le hC hn).2
  have h3 : (0 : ℝ) ≤ 4 * (m + n) := by linarith
  have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h6 : (j : ℝ) = 2 * (m + n) := by
    have : ((j : ℝ) - 2 * (m + n)) * (j + 2 * (m + n) + 1) = 0 := by rw [hj] at h0; linarith
    rcases mul_eq_zero.mp this with h7 | h7
    · linarith
    · linarith
  have h7 : (j : ℤ) = 2 * (m + n) := by exact_mod_cast h6
  exact ⟨j / 2, by omega⟩

/-- **The site triangle.** The spin `j` and the triangle eigenvalue `x` of a common eigenvector `y` of the Casimir
operator and the triangle operator that is fixed by the quarter rotations. The second statement gives a vector of the
top weight `2 j`, obtained from a weight component of `y` by raising. -/
theorem site_eigen (h : SpinTriple J₁ J₂ J₃) {y : V} (hy : y ≠ 0) {l x : ℝ}
    (hl : Rqc.casimir J₁ J₂ J₃ y = (l : ℂ) • y) (hx : spinTriangle J₁ J₂ J₃ y = (x : ℂ) • y)
    (w₁ : ∀ μ, eigProjL J₁ μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m) (w₂ : ∀ μ, eigProjL J₂ μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m)
    (w₃ : ∀ μ, eigProjL J₃ μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m)
    (b₁ : eigProjL J₁ 0 (eigProjL J₂ 0 y) = eigProjL J₁ 0 (eigProjL J₃ 0 y))
    (b₂ : eigProjL J₂ 0 (eigProjL J₁ 0 y) = eigProjL J₂ 0 (eigProjL J₃ 0 y))
    (b₃ : eigProjL J₃ 0 (eigProjL J₂ 0 y) = eigProjL J₃ 0 (eigProjL J₁ 0 y))
    (z₁₂ : eigProjL J₁ 0 y = 0 → eigProjL J₂ 0 y = 0) (z₂₁ : eigProjL J₂ 0 y = 0 → eigProjL J₁ 0 y = 0)
    (z₁₃ : eigProjL J₁ 0 y = 0 → eigProjL J₃ 0 y = 0)
    (w₄ : ∀ μ, eigProjL J₃ μ (eigProjL J₁ 0 y) ≠ 0 → ∃ m : ℤ, μ = 4 * m) :
    ∃ j : ℕ, l = 4 * j * (j + 1) ∧
      (∃ (k : ℕ) (μ : ℝ), ((J₁ + I • J₂) ^ k) (eigProjL J₃ μ y) ≠ 0 ∧
        J₃ (((J₁ + I • J₂) ^ k) (eigProjL J₃ μ y)) = ((2 * j : ℝ) : ℂ) • ((J₁ + I • J₂) ^ k) (eigProjL J₃ μ y)) ∧
      ((j = 0 ∧ x = 0) ∨ (4 ≤ j ∧ j ≤ 7 ∧ x = l / 64) ∨ (8 ≤ j ∧ x = 3) ∨
        ∃ k : ℕ, j = 2 * k ∧ 4 ≤ k ∧ x = 2 - 2 * legendreZero k) := by
  have hinj : ∀ {a b : ℝ} {w : V}, w ≠ 0 → (a : ℂ) • w = (b : ℂ) • w → a = b := fun hw hab => by
    exact_mod_cast smul_left_injective ℂ hw hab
  -- the spin
  obtain ⟨μ, hμ⟩ := exists_eigProjL_ne_zero h.symm₃ hy
  obtain ⟨k, hk, hlk, hpos⟩ := exists_top h hμ (h.casimir_eigProjL₃ hl μ) (apply_eigProjL J₃ μ y)
  obtain ⟨m, rfl⟩ := w₃ μ hμ
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (8 * m + 2 * k : ℝ) = 2 * j := by
    have h1 : (0 : ℤ) ≤ 4 * m + k := by
      have : (0 : ℝ) ≤ ((4 * m + k : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨(4 * m + k).toNat, ?_⟩
    have h2 : (((4 * m + k).toNat : ℤ) : ℝ) = ((4 * m + k : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h1]
    push_cast at h2
    rw [h2]; ring
  have hlj : l = 4 * j * (j + 1) := by rw [hlk, hj]; ring
  refine ⟨j, hlj, ⟨k, _, hk, ?_⟩, ?_⟩
  · rw [(raise_pow_eigen h (h.casimir_eigProjL₃ hl _) (apply_eigProjL J₃ _ y) k).2, hj]
  have hl' : Rqc.casimir J₂ J₃ J₁ y = (l : ℂ) • y := by rw [Rqc.casimir_cyc, hl]
  have hl'' : Rqc.casimir J₃ J₁ J₂ y = (l : ℂ) • y := by rw [Rqc.casimir_cyc, hl']
  have B₁ : ∀ μ, eigProjL J₁ μ y ≠ 0 → |μ| ≤ 2 * j := fun μ => abs_weight_le h.cyc hl' hlj
  have B₂ : ∀ μ, eigProjL J₂ μ y ≠ 0 → |μ| ≤ 2 * j := fun μ => abs_weight_le h.cyc.cyc hl'' hlj
  have B₃ : ∀ μ, eigProjL J₃ μ y ≠ 0 → |μ| ≤ 2 * j := fun μ => abs_weight_le h hl hlj
  rcases Nat.lt_or_ge j 8 with hj8 | hj8
  · -- small spin
    have hsmall : ∀ {A : V →ₗ[ℂ] V}, (∀ μ, eigProjL A μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m) →
        (∀ μ, eigProjL A μ y ≠ 0 → |μ| ≤ 2 * j) → ∀ μ, eigProjL A μ y ≠ 0 → μ = 0 ∨ μ = 8 ∨ μ = -8 := by
      intro A hA hB μ hμ
      obtain ⟨m, rfl⟩ := hA μ hμ
      have h1 := hB _ hμ
      have h2 : |8 * m| ≤ 2 * (j : ℤ) := by exact_mod_cast h1
      rw [abs_le] at h2
      have h3 : m = 0 ∨ m = 1 ∨ m = -1 := by omega
      rcases h3 with rfl | rfl | rfl <;> simp
    have hxl : x = l / 64 := by
      have h1 : Rqc.casimir J₁ J₂ J₃ y = (64 : ℂ) • spinTriangle J₁ J₂ J₃ y := by
        rw [Rqc.casimir_apply, sq_apply_of_weights h.symm₁ (hsmall w₁ B₁),
          sq_apply_of_weights h.symm₂ (hsmall w₂ B₂), sq_apply_of_weights h.symm₃ (hsmall w₃ B₃)]
        simp only [spinTriangle, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
        module
      rw [hl, hx, smul_smul] at h1
      have h2 : l = 64 * x := hinj hy (by rw [h1]; push_cast; rfl)
      linarith
    rcases Nat.lt_or_ge j 4 with hj4 | hj4
    · left
      have hker : ∀ {A : V →ₗ[ℂ] V}, A.IsSymmetric → (∀ μ, eigProjL A μ y ≠ 0 → ∃ m : ℤ, μ = 8 * m) →
          (∀ μ, eigProjL A μ y ≠ 0 → |μ| ≤ 2 * j) → A y = 0 := by
        intro A hsym hA hB
        have h1 := eq_sum_eigProjL hsym y {0} fun μ hμ => by
          by_contra hne
          obtain ⟨m, rfl⟩ := hA μ hne
          have h1 := hB _ hne
          have h2 : |8 * m| ≤ 2 * (j : ℤ) := by exact_mod_cast h1
          rw [abs_le] at h2
          have h3 : m = 0 := by omega
          exact hμ (by simp [h3])
        rw [Finset.sum_singleton] at h1
        rw [h1, SpinTriple.apply_eigProjL_zero]
      have h1 : (l : ℂ) • y = ((0 : ℝ) : ℂ) • y := by
        rw [← hl, Rqc.casimir_apply, hker h.symm₁ w₁ B₁, hker h.symm₂ w₂ B₂, hker h.symm₃ w₃ B₃]
        simp
      have h2 : l = 0 := hinj hy h1
      refine ⟨?_, by rw [hxl, h2, zero_div]⟩
      rw [h2] at hlj
      by_contra hne
      have h3 : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hne
      have : (0 : ℝ) < 4 * j * (j + 1) := by positivity
      linarith
    · exact Or.inr (Or.inl ⟨hj4, by omega, hxl⟩)
  · -- large spin
    right; right
    have hS : kerSum J₁ J₂ J₃ y = ((3 - x : ℝ) : ℂ) • y := by
      push_cast
      rw [sub_smul, ← hx, SpinTriple.spinTriangle_apply]; abel
    by_cases hx3 : x = 3
    · exact Or.inl ⟨hj8, hx3⟩
    right
    have h₁ : eigProjL J₁ 0 y ≠ 0 := fun h0 => by
      have : ((3 - x : ℝ) : ℂ) • y = ((0 : ℝ) : ℂ) • y := by
        rw [← hS, kerSum, LinearMap.add_apply, LinearMap.add_apply, h0, z₁₂ h0, z₁₃ h0]; simp
      exact hx3 (by linarith [hinj hy this])
    have h₂ : eigProjL J₂ 0 y ≠ 0 := fun h0 => h₁ (z₂₁ h0)
    have hid : ∀ A : V →ₗ[ℂ] V, eigProjL A 0 (eigProjL A 0 y) = eigProjL A 0 y := fun A =>
      eigProjL_eq_self (apply_eigProjL A 0 y)
    set s : ℝ := (2 - x) / 2 with hs
    have hsum : ∀ A : V →ₗ[ℂ] V, eigProjL A 0 (eigProjL J₁ 0 y) + eigProjL A 0 (eigProjL J₂ 0 y) +
        eigProjL A 0 (eigProjL J₃ 0 y) = ((3 - x : ℝ) : ℂ) • eigProjL A 0 y := fun A => by
      rw [← map_smul, ← hS, kerSum, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add]
    have half : ∀ {a b : V}, a + b + b = ((3 - x : ℝ) : ℂ) • a → b = (s : ℂ) • a := fun {a b} hab => by
      have h1 : (2 : ℂ) • b = ((2 - x : ℝ) : ℂ) • a := by
        have : (2 : ℂ) • b = (a + b + b) - a := by module
        rw [this, hab]; push_cast; module
      have h2 : b = (2 : ℂ)⁻¹ • (2 : ℂ) • b := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [h2, h1, smul_smul, hs]
      congr 1; push_cast; ring
    have c₁ : eigProjL J₁ 0 (eigProjL J₃ 0 y) = (s : ℂ) • eigProjL J₁ 0 y :=
      half (by have := hsum J₁; rwa [hid, b₁] at this)
    have c₂ : eigProjL J₂ 0 (eigProjL J₃ 0 y) = (s : ℂ) • eigProjL J₂ 0 y := by
      refine half ?_
      have := hsum J₂
      rw [hid, b₂] at this
      rw [← this]; abel
    have c₃ : eigProjL J₃ 0 (eigProjL J₁ 0 y) = (s : ℂ) • eigProjL J₃ 0 y := by
      refine half ?_
      have := hsum J₃
      rw [hid, b₃] at this
      rw [← this]; abel
    obtain ⟨μ', hμ'⟩ := exists_eigProjL_ne_zero h.symm₃ h₁
    obtain ⟨m', rfl⟩ := w₄ μ' hμ'
    obtain ⟨k', rfl⟩ := even_of_climb h (h.casimir_eigProjL₁ hl 0) (SpinTriple.apply_eigProjL_zero J₁ y) hμ' hlj
    have hu : SpinTriple.IsOverlap l (legendreZero k') := Or.inl ⟨k', by rw [hlj]; push_cast; ring, rfl⟩
    obtain ⟨e₁, e₂⟩ := h.words hu hl
    rw [c₃, map_smul, c₁, smul_smul] at e₁
    rw [c₃, map_smul, b₂, c₂, smul_smul, smul_smul] at e₂
    have e₁' : s * s = legendreZero k' ^ 2 := hinj h₁ (by push_cast; exact e₁)
    have e₂' : s * s = legendreZero k' * s := hinj h₂ (by push_cast; exact e₂)
    have e₃ : s = legendreZero k' := by
      have : (s - legendreZero k') ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.mp this
      linarith
    exact ⟨k', rfl, by omega, by linarith⟩

end PathGap.Qubit

end
