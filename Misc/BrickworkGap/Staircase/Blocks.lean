import Misc.BrickworkGap.Staircase.Statement

/-!
# Projector algebra of the staircase and Lemma 15

For an abstract staircase `D : Staircase V` (see `Statement.lean`) this file proves
* the elementary relations between the `Π_i = D.U i` and the gates `G_i = D.G i`
  (`U_mul_G_of_lt`, `U_comm`, `U_last_mul_T`, ...),
* `Corollary14`, `ResolutionOfIdentity`, `LamEq` (paper: Lemma 12, Corollary 14, L379–388, L355–358),
* `Lemma15`: the block-norm bounds `s_{ij} = ‖P_i T P_j‖` of Section 3 (paper L411–444), following
  the repaired argument (the final factor is `P_j G_j P_j`, of norm `λ_j`, not `K_j`),
* norm bounds `‖G_i‖, ‖Π_i‖, ‖P_i‖, ‖T_j‖ ≤ 1` used by the later lemmas.

Notation in comments: `Q_k = 1 - Π_k`.
-/

noncomputable section

namespace BrickworkGap
namespace Staircase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (D : Staircase V)

/-! ### Elementary facts -/

theorem star_G (i : ℕ) : star (D.G i) = D.G i := (D.G_sa i).star_eq

theorem star_U (i : ℕ) : star (D.U i) = D.U i := (D.U_sa i).star_eq

/-- `Π_j Π_i = Π_j` for `i ≤ j` (adjoint of `U_nested`). -/
theorem U_mul_U_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ D.N + 1) :
    D.U j * D.U i = D.U j := by
  have h := congrArg star (D.U_nested i j hi hij hj)
  rwa [star_mul, D.star_U, D.star_U] at h

/-- `Π_i` and `Π_j` commute, and `Π_j Π_i = Π_j`, for `i ≤ j`. -/
theorem U_comm {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ D.N + 1) :
    D.U i * D.U j = D.U j * D.U i ∧ D.U j * D.U i = D.U j :=
  ⟨by rw [D.U_nested i j hi hij hj, D.U_mul_U_of_le hi hij hj], D.U_mul_U_of_le hi hij hj⟩

/-- `Π_j G_i = Π_j` for `i < j ≤ N + 1` (adjoint of `G_absorb`; for `j = N + 1` both sides are 0). -/
theorem U_mul_G_of_lt' {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N + 1) :
    D.U j * D.G i = D.U j := by
  rcases Nat.lt_or_ge j (D.N + 1) with h | h
  · have h' := congrArg star (D.G_absorb i j hi hij (by omega))
    rwa [star_mul, D.star_U, D.star_G] at h'
  · obtain rfl : j = D.N + 1 := by omega
    simp [D.U_last]

/-- `Π_j G_i = Π_j` for `1 ≤ i < j ≤ N` (adjoint of `G_absorb`). -/
theorem U_mul_G_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N) :
    D.U j * D.G i = D.U j :=
  D.U_mul_G_of_lt' hi hij (by omega)

/-- `G_i Π_j = Π_j` for `1 ≤ i < j ≤ N + 1`. -/
theorem G_mul_U_of_lt' {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N + 1) :
    D.G i * D.U j = D.U j := by
  rcases Nat.lt_or_ge j (D.N + 1) with h | h
  · exact D.G_absorb i j hi hij (by omega)
  · obtain rfl : j = D.N + 1 := by omega
    simp [D.U_last]

theorem isStarProjection_G (i : ℕ) : IsStarProjection (D.G i) := ⟨D.G_idem i, D.G_sa i⟩

theorem isStarProjection_U (i : ℕ) : IsStarProjection (D.U i) := ⟨D.U_idem i, D.U_sa i⟩

/-- Gates are orthogonal projections, so they have norm at most `1`. -/
theorem norm_G_le_one (i : ℕ) : ‖D.G i‖ ≤ 1 :=
  IsStarProjection.norm_le _ (D.isStarProjection_G i)

/-- `Π_i` is an orthogonal projection, so it has norm at most `1`. -/
theorem norm_U_le_one (i : ℕ) : ‖D.U i‖ ≤ 1 :=
  IsStarProjection.norm_le _ (D.isStarProjection_U i)

theorem norm_one_sub_U_le_one (i : ℕ) : ‖(1 : V →L[ℂ] V) - D.U i‖ ≤ 1 :=
  IsStarProjection.norm_le _ (D.isStarProjection_U i).one_sub

/-- `‖T_j‖ ≤ 1` for the partial staircases. -/
theorem norm_partialStair_le_one : ∀ j : ℕ, ‖D.partialStair j‖ ≤ 1
  | 0 => by simpa [partialStair] using IsStarProjection.norm_le (1 : V →L[ℂ] V) (IsStarProjection.one _)
  | j + 1 => by
    rw [partialStair]
    calc ‖D.G (j + 1) * D.partialStair j‖ ≤ ‖D.G (j + 1)‖ * ‖D.partialStair j‖ :=
          norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (D.norm_G_le_one _) (norm_partialStair_le_one j)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem norm_T_le_one : ‖D.T‖ ≤ 1 := D.norm_partialStair_le_one _

/-- `Π_m T_k = Π_m` for `k < m ≤ N`: `Π_m` absorbs the gates `G_1, …, G_k`. -/
theorem U_mul_partialStair {m : ℕ} (hm : m ≤ D.N) (k : ℕ) (hk : k < m) :
    D.U m * D.partialStair k = D.U m := by
  induction k with
  | zero => simp [partialStair]
  | succ k ih =>
    rw [partialStair, ← mul_assoc, D.U_mul_G_of_lt (by omega) hk hm, ih (by omega)]

/-- `Π_N T = Π_N`: the last projector absorbs every gate. -/
theorem U_last_mul_T : D.U D.N * D.T = D.U D.N := by
  rcases Nat.eq_zero_or_pos D.N with h | h
  · simp [T, h, partialStair]
  · exact D.U_mul_partialStair le_rfl _ (by omega)

/-! ### The blocks `P_i` -/

theorem P_eq_Q_mul_U {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ D.N) :
    D.P i = (1 - D.U (i + 1)) * D.U i := by
  have := D.U_mul_U_of_le hi (Nat.le_succ i) (by omega : i + 1 ≤ D.N + 1)
  rw [P, sub_mul, one_mul, this]

/-- `P_N = Π_N`. -/
theorem P_N_eq : D.P D.N = D.U D.N := by
  simp [P, D.U_last]

theorem P_mul_U_self {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ D.N) : D.P i * D.U i = D.P i := by
  have := D.U_mul_U_of_le hi (Nat.le_succ i) (by omega : i + 1 ≤ D.N + 1)
  have h2 := (D.U_idem i).eq
  rw [P, sub_mul, this, h2]

theorem P_idem {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ D.N) : IsIdempotentElem (D.P i) := by
  show D.P i * D.P i = D.P i
  have h1 := D.U_nested i (i + 1) hi (by omega) (by omega)
  have h2 := D.U_mul_U_of_le hi (Nat.le_succ i) (by omega : i + 1 ≤ D.N + 1)
  have h3 := (D.U_idem i).eq
  have h4 := (D.U_idem (i + 1)).eq
  simp only [P, mul_sub, sub_mul, h1, h2, h3, h4]
  abel

theorem P_sa (i : ℕ) : IsSelfAdjoint (D.P i) :=
  (D.U_sa i).sub (D.U_sa (i + 1))

theorem isStarProjection_P {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ D.N) : IsStarProjection (D.P i) :=
  ⟨D.P_idem hi hiN, D.P_sa i⟩

/-- `‖P_i‖ ≤ 1` for `1 ≤ i ≤ N`. -/
theorem norm_P_le_one {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ D.N) : ‖D.P i‖ ≤ 1 :=
  IsStarProjection.norm_le _ (D.isStarProjection_P hi hiN)

/-- `P_i P_j = 0` for `i < j ≤ N`. -/
theorem P_mul_P_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N) :
    D.P i * D.P j = 0 := by
  have h1 := D.U_nested i j hi (by omega) (by omega)
  have h2 := D.U_nested i (j + 1) hi (by omega) (by omega)
  have h3 := D.U_nested (i + 1) j (by omega) (by omega) (by omega)
  have h4 := D.U_nested (i + 1) (j + 1) (by omega) (by omega) (by omega)
  simp only [P, mul_sub, sub_mul, h1, h2, h3, h4]
  abel

/-- `P_j P_i = 0` for `i < j ≤ N`. -/
theorem P_mul_P_of_gt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N) :
    D.P j * D.P i = 0 := by
  have h1 := D.U_mul_U_of_le hi (by omega : i ≤ j) (by omega : j ≤ D.N + 1)
  have h2 := D.U_mul_U_of_le (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ j) (by omega : j ≤ D.N + 1)
  have h3 := D.U_mul_U_of_le hi (by omega : i ≤ j + 1) (by omega : j + 1 ≤ D.N + 1)
  have h4 := D.U_mul_U_of_le (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ j + 1)
    (by omega : j + 1 ≤ D.N + 1)
  simp only [P, mul_sub, sub_mul, h1, h2, h3, h4]
  abel

theorem sum_P (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, D.P i = D.U 1 - D.U (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, P]; abel

/-! ### Gates against the blocks `P_j` (Corollary 14) -/

theorem P_mul_G_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N) :
    D.P j * D.G i = D.P j := by
  rw [P, sub_mul, D.U_mul_G_of_lt' hi hij (by omega),
    D.U_mul_G_of_lt' hi (by omega) (by omega)]

theorem G_mul_P_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ D.N) :
    D.G i * D.P j = D.P j := by
  rw [P, mul_sub, D.G_mul_U_of_lt' hi hij (by omega),
    D.G_mul_U_of_lt' hi (by omega) (by omega)]

theorem P_comm_G {i j : ℕ} (hj : 1 ≤ j) (hji : j + 1 < i) (hiN : i < D.N) :
    D.P j * D.G i = D.G i * D.P j := by
  rw [P, sub_mul, mul_sub, ← D.G_comm i j hj (by omega) hiN,
    ← D.G_comm i (j + 1) (by omega) hji hiN]


theorem P_def (i : ℕ) : D.P i = D.U i - D.U (i + 1) := rfl

/-- `K_i - Π_{i+1} = P_i G_i P_i` for `1 ≤ i < N`. -/
theorem K_sub_eq {i : ℕ} (hi : 1 ≤ i) (hiN : i < D.N) :
    D.K i - D.U (i + 1) = D.P i * D.G i * D.P i := by
  have a : D.U i * D.G i * D.U (i + 1) = D.U (i + 1) := by
    rw [mul_assoc, D.G_mul_U_of_lt' hi (by omega) (by omega), D.U_nested i (i + 1) hi (by omega)
      (by omega)]
  have b : D.U (i + 1) * D.G i * D.U i = D.U (i + 1) := by
    rw [D.U_mul_G_of_lt' hi (by omega) (by omega), D.U_mul_U_of_le hi (by omega) (by omega)]
  have c : D.U (i + 1) * D.G i * D.U (i + 1) = D.U (i + 1) := by
    rw [D.U_mul_G_of_lt' hi (by omega) (by omega), (D.U_idem (i + 1)).eq]
  simp only [K, P, sub_mul, mul_sub, a, b, c]
  abel

/-! ### Targets: Corollary 14, resolution of the identity, `λ_i` -/

theorem corollary14 : Corollary14 := by
  intro V _ _ _ D i j hi hj hjN
  exact ⟨fun hij => ⟨D.U_mul_G_of_lt hi hij hjN, D.P_mul_G_of_lt hi hij hjN,
    D.G_mul_P_of_lt hi hij hjN⟩, fun hji hiN => D.P_comm_G hj hji hiN⟩

theorem resolutionOfIdentity : ResolutionOfIdentity := by
  intro V _ _ _ D _
  refine ⟨fun i hi hiN => ⟨D.P_idem hi hiN, D.P_sa i⟩, ?_, ?_⟩
  · intro i j hi hiN hj hjN hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact D.P_mul_P_of_lt hi h hjN
    · exact D.P_mul_P_of_gt hj h hiN
  · rw [D.sum_P, D.U_one, D.U_last, sub_zero]

theorem lamEq : LamEq := by
  intro V _ _ _ D i hi hiN
  rw [D.K_sub_eq hi hiN]
  rfl

/-! ### Lemma 15 -/

/-- `‖P_k G_k (1 - Π_k)‖ ≤ μ_k`: the bracket `Π_k G_k Q_k` is the adjoint of `Q_k G_k Π_k`. -/
theorem norm_P_mul_G_mul_Q_le_mu {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ D.N) :
    ‖D.P k * D.G k * (1 - D.U k)‖ ≤ D.mu k := by
  have h1 : D.P k * D.G k * (1 - D.U k) = D.P k * (D.U k * D.G k * (1 - D.U k)) := by
    conv_lhs => rw [← D.P_mul_U_self hk hkN]
    simp only [mul_assoc]
  have h2 : D.U k * D.G k * (1 - D.U k) = star ((1 - D.U k) * D.G k * D.U k) := by
    simp only [star_mul, star_sub, star_one, D.star_U, D.star_G, mul_assoc]
  rw [h1, h2]
  calc ‖D.P k * star ((1 - D.U k) * D.G k * D.U k)‖
      ≤ ‖D.P k‖ * ‖star ((1 - D.U k) * D.G k * D.U k)‖ := norm_mul_le _ _
    _ ≤ 1 * D.mu k := by
        rw [norm_star]
        exact mul_le_mul (D.norm_P_le_one hk hkN) le_rfl (norm_nonneg _) zero_le_one
    _ = D.mu k := one_mul _

/-- `T_k P_j = P_j` for `k < j ≤ N`: gates with index below `j` are absorbed. -/
theorem partialStair_mul_P {j : ℕ} (hjN : j ≤ D.N) (k : ℕ) (hk : k < j) :
    D.partialStair k * D.P j = D.P j := by
  induction k with
  | zero => simp [partialStair]
  | succ k ih =>
    rw [partialStair, mul_assoc, ih (by omega), D.G_mul_P_of_lt (by omega) hk hjN]

theorem U_succ_mul_stair_mul_P {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k + 1 ≤ D.N) :
    D.U (k + 1) * (D.partialStair k * D.P j) = 0 := by
  rw [← mul_assoc, D.U_mul_partialStair hk k (by omega), P_def,
    mul_sub, D.U_mul_U_of_le hj (by omega) (by omega),
    D.U_mul_U_of_le (by omega : 1 ≤ j + 1) (by omega) (by omega), sub_self]

theorem U_mul_stair_mul_P {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k + 1 ≤ D.N) :
    D.U k * (D.partialStair k * D.P j) = D.P k * D.partialStair k * D.P j := by
  have h := D.U_succ_mul_stair_mul_P hj hjk hk
  simp only [P_def D k, sub_mul, mul_assoc, h, sub_zero]

/-- `P_j T_j P_j = P_j G_j P_j`. -/
theorem Psi_base {j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ D.N) :
    D.P j * D.partialStair j * D.P j = D.P j * D.G j * D.P j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [partialStair]
  simp only [mul_assoc]
  rw [D.partialStair_mul_P hjN j' (by omega)]

theorem P_mul_G_mul_U {k : ℕ} (hk : 1 ≤ k) (hkN : k + 1 < D.N) :
    D.P (k + 1) * D.G (k + 1) * D.U k = D.P (k + 1) * D.G (k + 1) := by
  have e1 : D.U (k + 1) * D.G (k + 1) * D.U k = D.U (k + 1) * D.G (k + 1) := by
    rw [mul_assoc, D.G_comm (k + 1) k hk (by omega) hkN, ← mul_assoc,
      D.U_mul_U_of_le hk (by omega) (by omega)]
  have e2 : D.U (k + 1 + 1) * D.G (k + 1) * D.U k = D.U (k + 1 + 1) * D.G (k + 1) := by
    rw [D.U_mul_G_of_lt' (by omega) (by omega) (by omega),
      D.U_mul_U_of_le hk (by omega) (by omega)]
  simp only [P_def D (k + 1), sub_mul, e1, e2]

/-- Recursion for the diagonal blocks: for `j ≤ k`, `k + 1 < N`,
`P_{k+1} T_{k+1} P_j = (P_{k+1} G_{k+1} Q_{k+1}) (P_k T_k P_j)`. -/
theorem Psi_step {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (hk : k + 1 < D.N) :
    D.P (k + 1) * D.partialStair (k + 1) * D.P j =
      (D.P (k + 1) * D.G (k + 1) * (1 - D.U (k + 1))) *
        (D.P k * D.partialStair k * D.P j) := by
  have hk1 : 1 ≤ k := le_trans hj hjk
  have hUc := D.U_mul_stair_mul_P hj hjk (by omega)
  have hQ := D.U_succ_mul_stair_mul_P hj hjk (by omega)
  have hΨ : (1 - D.U (k + 1)) * (D.P k * D.partialStair k * D.P j) =
      D.P k * D.partialStair k * D.P j := by
    rw [← hUc, sub_mul, one_mul, ← mul_assoc, D.U_mul_U_of_le hk1 (by omega) (by omega), hQ,
      sub_zero]
  rw [mul_assoc (D.P (k + 1) * D.G (k + 1)), hΨ, ← hUc,
    ← mul_assoc (D.P (k + 1) * D.G (k + 1)) (D.U k), D.P_mul_G_mul_U hk1 hk, partialStair]
  simp only [mul_assoc]

theorem norm_Psi_le {j : ℕ} (hj : 1 ≤ j) : ∀ n : ℕ, j ≤ n → n < D.N →
    ‖D.P n * D.partialStair n * D.P j‖ ≤ D.lam j * ∏ k ∈ Finset.Ioc j n, D.mu k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro h
    rw [D.Psi_base hj h.le, Finset.Ioc_self, Finset.prod_empty, mul_one]
    exact le_rfl
  | succ n hn ih =>
    intro h
    rw [D.Psi_step hj hn h, Finset.prod_Ioc_succ_top hn]
    calc _ ≤ ‖D.P (n + 1) * D.G (n + 1) * (1 - D.U (n + 1))‖ *
          ‖D.P n * D.partialStair n * D.P j‖ := norm_mul_le _ _
      _ ≤ D.mu (n + 1) * (D.lam j * ∏ k ∈ Finset.Ioc j n, D.mu k) :=
          mul_le_mul (D.norm_P_mul_G_mul_Q_le_mu (by omega) (by omega)) (ih (by omega))
            (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring

/-- The blocks `P_i T_n P_j`. -/
def blk (i j n : ℕ) : V →L[ℂ] V := D.P i * D.partialStair n * D.P j

theorem blk_succ_of_comm {i j n : ℕ} (hi : 1 ≤ i) (hin : i + 1 < n + 1) (hn : n + 1 < D.N) :
    D.blk i j (n + 1) = D.G (n + 1) * D.blk i j n := by
  unfold blk
  rw [partialStair, ← mul_assoc (D.P i), D.P_comm_G hi hin hn]
  simp only [mul_assoc]

/-- Once `n ≥ i + 1`, adding gates to `T_n` can only decrease `‖P_i T_n P_j‖`. -/
theorem norm_blk_le_of_ge {i j a : ℕ} (hi : 1 ≤ i) (ha : i + 1 ≤ a) :
    ∀ n, a ≤ n → n < D.N → ‖D.blk i j n‖ ≤ ‖D.blk i j a‖ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ n hn ih =>
    intro h
    rw [D.blk_succ_of_comm hi (by omega) h]
    calc _ ≤ ‖D.G (n + 1)‖ * ‖D.blk i j n‖ := norm_mul_le _ _
      _ ≤ 1 * ‖D.blk i j n‖ := mul_le_mul_of_nonneg_right (D.norm_G_le_one _) (norm_nonneg _)
      _ ≤ ‖D.blk i j a‖ := by rw [one_mul]; exact ih (by omega)

theorem P_mul_G_succ {i : ℕ} (hi : 1 ≤ i) (hiN : i < D.N) :
    D.P i * D.G (i + 1) = (1 - D.U (i + 1)) * D.G (i + 1) * D.U i := by
  rw [D.P_eq_Q_mul_U hi hiN.le]
  have := D.G_comm (i + 1) i hi (by omega) hiN
  simp only [mul_assoc, ← this]

/-- Passing from `T_i` to `T_{i+1}` does not increase `‖P_i T_n P_j‖` when `j ≤ i`. -/
theorem norm_blk_succ_le {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hi : i + 1 < D.N) :
    ‖D.blk i j (i + 1)‖ ≤ ‖D.blk i j i‖ := by
  have hi1 : 1 ≤ i := le_trans hj hji
  have hUc : D.U i * (D.partialStair i * D.P j) = D.blk i j i :=
    D.U_mul_stair_mul_P hj hji (by omega)
  have hb : D.blk i j (i + 1) = (1 - D.U (i + 1)) * D.G (i + 1) * D.blk i j i := by
    show D.P i * D.partialStair (i + 1) * D.P j = _
    rw [partialStair]
    calc D.P i * (D.G (i + 1) * D.partialStair i) * D.P j
        = (D.P i * D.G (i + 1)) * (D.partialStair i * D.P j) := by simp only [mul_assoc]
      _ = (1 - D.U (i + 1)) * D.G (i + 1) * (D.U i * (D.partialStair i * D.P j)) := by
          rw [D.P_mul_G_succ hi1 (by omega)]; simp only [mul_assoc]
      _ = _ := by rw [hUc]
  rw [hb]
  calc _ ≤ ‖(1 - D.U (i + 1)) * D.G (i + 1)‖ * ‖D.blk i j i‖ := norm_mul_le _ _
    _ ≤ (1 * 1) * ‖D.blk i j i‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (norm_mul_le _ _).trans
          (mul_le_mul (D.norm_one_sub_U_le_one _) (D.norm_G_le_one _) (norm_nonneg _) zero_le_one)
    _ = _ := by rw [one_mul, one_mul]

theorem P_eq_U_mul_Q {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ D.N) :
    D.P k = D.U k * (1 - D.U (k + 1)) := by
  rw [mul_sub, mul_one, D.U_nested k (k + 1) hk (by omega) (by omega), P_def]

/-- The case `i + 1 = j`: `P_i G_{i+1} P_{i+1}` has norm at most `μ_{i+1}`. -/
theorem norm_blk_diag_succ_le {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 < D.N) :
    ‖D.blk i (i + 1) (i + 1)‖ ≤ D.mu (i + 1) := by
  have hUP : D.U i * D.P (i + 1) = D.P (i + 1) := by
    rw [D.P_eq_U_mul_Q (by omega) hiN.le, ← mul_assoc, D.U_nested i (i + 1) hi (by omega)
      (by omega)]
  have hb : D.blk i (i + 1) (i + 1) =
      ((1 - D.U (i + 1)) * D.G (i + 1) * D.U (i + 1)) * (1 - D.U (i + 1 + 1)) := by
    show D.P i * D.partialStair (i + 1) * D.P (i + 1) = _
    rw [partialStair]
    calc D.P i * (D.G (i + 1) * D.partialStair i) * D.P (i + 1)
        = D.P i * D.G (i + 1) * (D.partialStair i * D.P (i + 1)) := by simp only [mul_assoc]
      _ = D.P i * D.G (i + 1) * D.P (i + 1) := by
          rw [D.partialStair_mul_P hiN.le i (by omega)]
      _ = (1 - D.U (i + 1)) * D.G (i + 1) * (D.U i * D.P (i + 1)) := by
          rw [D.P_mul_G_succ hi (by omega), mul_assoc _ _ (D.P (i + 1)), mul_assoc _ _ (D.P (i + 1))]
          rw [mul_assoc]
      _ = (1 - D.U (i + 1)) * D.G (i + 1) * D.P (i + 1) := by rw [hUP]
      _ = _ := by rw [D.P_eq_U_mul_Q (by omega) hiN.le]; simp only [mul_assoc]
  rw [hb]
  calc _ ≤ ‖(1 - D.U (i + 1)) * D.G (i + 1) * D.U (i + 1)‖ * ‖1 - D.U (i + 1 + 1)‖ :=
        norm_mul_le _ _
    _ ≤ D.mu (i + 1) * 1 :=
        mul_le_mul le_rfl (D.norm_one_sub_U_le_one _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

theorem lemma15 : Lemma15 := by
  intro V _ _ _ D i j hi hiN hj hjN
  have hN1 : D.N - 1 < D.N := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 : D.blk i j (j - 1) = 0 := by
      show D.P i * D.partialStair (j - 1) * D.P j = 0
      rw [mul_assoc, D.partialStair_mul_P hjN.le (j - 1) (by omega),
        D.P_mul_P_of_lt hi (by omega) hjN.le]
    have := D.norm_blk_le_of_ge (j := j) hi (a := j - 1) (by omega) (D.N - 1) (by omega) hN1
    rw [h0, norm_zero] at this
    exact le_antisymm this (norm_nonneg _)
  · intro h
    subst h
    have := D.norm_blk_le_of_ge (j := i + 1) hi (a := i + 1) le_rfl (D.N - 1) (by omega) hN1
    exact this.trans (D.norm_blk_diag_succ_le hi hjN)
  · intro hji
    have h1 : ‖D.blk i j (D.N - 1)‖ ≤ ‖D.blk i j i‖ := by
      rcases Nat.eq_or_lt_of_le (show i ≤ D.N - 1 by omega) with h | h
      · rw [← h]
      · exact (D.norm_blk_le_of_ge hi (a := i + 1) le_rfl (D.N - 1) (by omega) hN1).trans
          (D.norm_blk_succ_le hj hji (by omega))
    exact h1.trans (D.norm_Psi_le hj i hji hiN)

end Staircase
end BrickworkGap
