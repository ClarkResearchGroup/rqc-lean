import RqcLean.Channel.PullTwirl
import Designs.KCopies.Averages.DisjointGates
import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step8PairsBack.MixtureInvariance
import Misc.Designs.StrongKDesign.RandomEdge.Window.Defs
import Misc.Designs.StrongKDesign.RandomEdge.Window.MapErr

/-!
# Quiet runs approximate the twirl of both parts (rows Q1, Q2)

Notation of `Designs/Strong/Additive/HigherMoments/RandomEdges/Step8PairsBack/Mixtures.lean`.

* `winEv_pushW_pow`: `T` gates drawn from the image of a weight `w'` under `s : Fin a ↪ Fin n` act on the register of `n`
  sites as `T` gates drawn from `w'` act on the register of `a` sites, with the sites outside `s` added to the reference;
* `win_part_err` (Q1): so a forward `k`-error `β` on `a` sites gives error `β` to the twirl of the region `s(Fin a)`;
* `win_part_decay`: from error `1/4` at `τ` gates, error at most `2 (1 − 1/(2τ))^j` at every number `j` of gates;
* `win_quiet` (Q2): `N` gates, each on part `i` with probability `cᵢ`, are within `4 e^{−N/(2M)}` of the twirl of both
  parts, if `τᵢ ≤ cᵢ M` gates have forward error `1/4` on part `i`. The proof expands the power of a sum of two commuting
  maps by the binomial theorem.

`win_part_err` needs `IsProbW w'`, as does `winErr_of_aFwdLe`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ}

/-! ## One part (Q1) -/

section Part

variable {a : ℕ} (s : Fin a ↪ Fin n) (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α]

/-- A gate on an edge of the part is the pull-back of the gate on `a` sites. -/
theorem win_gateCE_mapEdge (e : Edge a) :
    gateCE (q := q) p p' α (mapEdge s e) =
      Rqc.pullMap (regEquiv s p p' α) (gateCE p p' (RestReg s p p' α q) e) := by
  unfold gateCE
  rw [Rqc.pullMap_groupTwirl]
  congr 1
  refine ContinuousMonoidHom.ext fun u => Subtype.ext ?_
  rw [Rqc.coe_pullRep, coe_parRepA_comp_gateRep, coe_parRepA_comp_gateRep, embedGate_mapEdge_eq,
    parRep_embedBlock_kron]

/-- The twirl of the part is the pull-back of the global twirl on `a` sites. -/
theorem win_regionCE_part {B : Finset (Fin n)} (hB : ∀ x, x ∈ B ↔ ∃ j, s j = x) :
    regionCE (q := q) p p' α B = Rqc.pullMap (regEquiv s p p' α) (haarCE p p' (RestReg s p p' α q)) := by
  rw [regionCE_eq_blockTwirl s hB, blockTwirl, haarCE, Rqc.pullMap_groupTwirl]
  congr 1

/-- `T` gates from the image weight are the pull-back of `T` gates on `a` sites. -/
theorem winEv_pushW_pow (w' : Edge a → ℝ) (T : ℕ) :
    winEv q p p' α (winAvg (pushW s w') ^ T) =
      Rqc.pullMap (regEquiv s p p' α) (winEv q p p' (RestReg s p p' α q) (winAvg w' ^ T)) := by
  have h1 : winEv q p p' α (winAvg (pushW s w')) =
      Rqc.pullMap (regEquiv s p p' α) (winEv q p p' (RestReg s p p' α q) (winAvg w')) := by
    refine LinearMap.ext fun X => ?_
    rw [Rqc.pullMap_apply, winAvg_pushW, winAvg, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    ext i j
    simp only [submatrix_apply, Matrix.sum_apply, winEv_smul_apply, winEv_winG, win_gateCE_mapEdge, Rqc.pullMap_apply,
      Matrix.smul_apply]
  induction T with
  | zero =>
    refine LinearMap.ext fun X => ?_
    rw [Rqc.pullMap_apply, pow_zero, pow_zero, winEv_one_apply, winEv_one_apply, submatrix_submatrix,
      Equiv.symm_comp_self, submatrix_id_id]
  | succ T ih =>
    rw [pow_succ, pow_succ, map_mul, map_mul, ih, h1, Module.End.mul_eq_comp, Module.End.mul_eq_comp, Rqc.pullMap_comp]

end Part

/-- The error does not change under a relabelling of the basis. -/
theorem MapErr.pullMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {Λ Λ' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {δ : ℝ} (h : MapErr Λ Λ' δ) :
    MapErr (Rqc.pullMap e Λ) (Rqc.pullMap e Λ') δ := by
  intro ρ hρ M hM hM1
  have key : ∀ Y : Matrix ι ι ℂ, (M * Y.submatrix e e).trace = (M.submatrix e.symm e.symm * Y).trace := by
    intro Y
    have h1 : M * Y.submatrix e e = (M.submatrix e.symm e.symm * Y).submatrix e e := by
      rw [← submatrix_mul_equiv _ _ e e e, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    rw [h1, Rqc.trace_submatrix_equiv']
  rw [Rqc.pullMap_apply, Rqc.pullMap_apply, key, key]
  refine h _ ⟨hρ.1.submatrix _, by rw [Rqc.trace_submatrix_equiv']; exact hρ.2⟩ _ (hM.submatrix _) ?_
  have h2 := hM1.submatrix e.symm
  have h3 : (1 - M).submatrix e.symm e.symm = 1 - M.submatrix e.symm e.symm := by
    rw [← submatrix_one_equiv (α := ℂ) e.symm]
    rfl
  rwa [h3] at h2

/-- Q1: a forward `k`-error on `a` sites is the error to the twirl of the part `B = s(Fin a)`. -/
theorem win_part_err {a : ℕ} (_hq : 1 ≤ q) (s : Fin a ↪ Fin n) {B : Finset (Fin n)} (hB : ∀ x, x ∈ B ↔ ∃ j, s j = x)
    {w' : Edge a → ℝ} (hw' : IsProbW w') {T : ℕ} {β : ℝ} (h : AFwdLe (iidLawW a q w' T) k β) :
    WinErr q k (winAvg (pushW s w') ^ T) (winR B) β := by
  intro p p' hp α _ _
  have h1 := winErr_of_aFwdLe hw' h p p' hp (RestReg s p p' α q)
  rw [winEv_winE] at h1
  rw [winEv_pushW_pow, winEv_winR, win_regionCE_part s p p' α hB]
  exact h1.pullMap _

/-! ## Both parts (Q2) -/

/-- `(1/2)^m ≤ 2 (1 − 1/(2τ))^j` if `j < τ (m + 1)`. -/
theorem win_half_pow_le {τ j m : ℕ} (hτ : 1 ≤ τ) (hj : j ≤ τ * (m + 1)) :
    (1 / 2 : ℝ) ^ m ≤ 2 * (1 - 1 / (2 * τ)) ^ j := by
  have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have h0 : (0 : ℝ) < 1 / (2 * τ) := by positivity
  have h1 : 1 / (2 * (τ : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * τ)) ^ τ := by
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (2 * τ)) by linarith) τ
    have h4 : (τ : ℝ) * (1 / (2 * τ)) = 1 / 2 := by field_simp
    rw [← sub_eq_add_neg] at h3
    linarith
  have h5 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 - 1 / (2 * τ)) ^ j :=
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ ((1 - 1 / (2 * τ)) ^ τ) ^ (m + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = (1 - 1 / (2 * τ)) ^ (τ * (m + 1)) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hj
  rw [pow_succ] at h5
  linarith

/-- From forward error `1/4` at `τ` gates: error at most `2 (1 − 1/(2τ))^j` to the twirl of the part at every `j`. -/
theorem win_part_decay {a : ℕ} (hq : 1 ≤ q) (s : Fin a ↪ Fin n) {B : Finset (Fin n)}
    (hB : ∀ x, x ∈ B ↔ ∃ j, s j = x) {w' : Edge a → ℝ} (hw' : IsProbW w') {τ : ℕ} (hτ : 1 ≤ τ)
    (h : AFwdLe (iidLawW a q w' τ) k (1 / 4)) (j : ℕ) :
    WinErr q k (winAvg (pushW s w') ^ j) (winR B) (2 * (1 - 1 / (2 * τ)) ^ j) := by
  have hj : j ≤ τ * (j / τ + 1) := (Nat.lt_mul_div_succ j (by omega)).le
  have h1 := win_half_pow_le hτ hj
  rcases Nat.eq_zero_or_pos (j / τ) with h0 | hpos
  · rw [h0, pow_zero] at h1
    exact (win_err_le_one ((hw'.pushW s).gateMix.pow_one j) (GateMix.region B)).mono h1
  · refine (win_part_err hq s hB hw' (aFwdLe_iidLawW_iterate_quarter hw'.1 hw'.2 le_rfl h hpos
      (Nat.div_mul_le_self j τ))).mono ?_
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ (j / τ) := by positivity
    linarith

/-- Gates on edges of two different parts commute in every sector. -/
theorem win_commute_gate {A : Finset (Fin n)} {a₁ a₂ : ℕ} {s₁ : Fin a₁ ↪ Fin n} {s₂ : Fin a₂ ↪ Fin n}
    (hs₁ : ∀ x, x ∈ A ↔ ∃ j, s₁ j = x) (hs₂ : ∀ x, x ∈ Aᶜ ↔ ∃ j, s₂ j = x) (e : Edge a₁) (f : Edge a₂)
    (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Commute (winEv q p p' α (winG (mapEdge s₁ e))) (winEv q p p' α (winG (mapEdge s₂ f))) := by
  have hne : ∀ i j, s₁ i ≠ s₂ j := fun i j h =>
    Finset.mem_compl.1 ((hs₂ _).2 ⟨j, rfl⟩) (h ▸ (hs₁ _).2 ⟨i, rfl⟩)
  have ht : ¬ Touches (mapEdge s₁ e) (mapEdge s₂ f) := by
    rintro (h | h | h | h) <;> exact hne _ _ h
  rw [winEv_winG, winEv_winG]
  exact LinearMap.ext fun X => gateCE_comm p p' α ht X

theorem win_ev_pushW {a : ℕ} (s : Fin a ↪ Fin n) (w : Edge a → ℝ) (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    winEv q p p' α (winAvg (pushW s w)) = ∑ e, w e • winEv q p p' α (winG (mapEdge s e)) := by
  rw [winAvg_pushW, map_sum]
  exact Finset.sum_congr rfl fun e _ => map_smul _ _ _

/-- Averages over edges of two different parts commute in every sector. -/
theorem win_commute_parts {A : Finset (Fin n)} {a₁ a₂ : ℕ} {s₁ : Fin a₁ ↪ Fin n} {s₂ : Fin a₂ ↪ Fin n}
    (hs₁ : ∀ x, x ∈ A ↔ ∃ j, s₁ j = x) (hs₂ : ∀ x, x ∈ Aᶜ ↔ ∃ j, s₂ j = x) (w₁ : Edge a₁ → ℝ) (w₂ : Edge a₂ → ℝ)
    (p p' : ℕ) (α : Type) [Fintype α] [DecidableEq α] :
    Commute (winEv q p p' α (winAvg (pushW s₁ w₁))) (winEv q p p' α (winAvg (pushW s₂ w₂))) := by
  rw [win_ev_pushW, win_ev_pushW]
  exact Commute.sum_left _ _ _ fun e _ => Commute.sum_right _ _ _ fun f _ =>
    ((win_commute_gate hs₁ hs₂ e f p p' α).smul_right _).smul_left _

/-- Q2: a run of `N` gates inside the parts is within `4 e^{−N/(2M)}` of the twirl of both parts. -/
theorem win_quiet (hq : 1 ≤ q) {A : Finset (Fin n)} {a₁ a₂ : ℕ} {s₁ : Fin a₁ ↪ Fin n} {s₂ : Fin a₂ ↪ Fin n}
    (hs₁ : ∀ x, x ∈ A ↔ ∃ j, s₁ j = x) (hs₂ : ∀ x, x ∈ Aᶜ ↔ ∃ j, s₂ j = x) {w₁ : Edge a₁ → ℝ} {w₂ : Edge a₂ → ℝ}
    (hw₁ : IsProbW w₁) (hw₂ : IsProbW w₂) {c₁ c₂ M : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ + c₂ = 1)
    {τ₁ τ₂ : ℕ} (hτ₁ : 1 ≤ τ₁) (hτ₂ : 1 ≤ τ₂) (hM₁ : (τ₁ : ℝ) ≤ c₁ * M) (hM₂ : (τ₂ : ℝ) ≤ c₂ * M)
    (h₁ : AFwdLe (iidLawW a₁ q w₁ τ₁) k (1 / 4)) (h₂ : AFwdLe (iidLawW a₂ q w₂ τ₂) k (1 / 4)) (N : ℕ) :
    WinErr q k (winAvg (fun e => c₁ * pushW s₁ w₁ e + c₂ * pushW s₂ w₂ e) ^ N) (winP A)
      (4 * Real.exp (-(N / (2 * M)))) := by
  set X := winAvg (pushW s₁ w₁) with hX
  set Y := winAvg (pushW s₂ w₂) with hY
  set r₁ : ℝ := 1 - 1 / (2 * τ₁) with hr₁
  set r₂ : ℝ := 1 - 1 / (2 * τ₂) with hr₂
  have hr₁0 : 0 ≤ r₁ := by
    have : 1 / (2 * (τ₁ : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ τ₁ := by exact_mod_cast hτ₁
      linarith)
    linarith
  have hr₂0 : 0 ≤ r₂ := by
    have : 1 / (2 * (τ₂ : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by
      have : (1 : ℝ) ≤ τ₂ := by exact_mod_cast hτ₂
      linarith)
    linarith
  -- binomial expansion
  set coef : ℕ → ℝ := fun j => c₁ ^ j * c₂ ^ (N - j) * (N.choose j : ℝ) with hcoef
  have hcoef0 : ∀ j, 0 ≤ coef j := fun j => by positivity
  have hbin : WinEq q (winAvg (fun e => c₁ * pushW s₁ w₁ e + c₂ * pushW s₂ w₂ e) ^ N)
      (∑ j ∈ Finset.range (N + 1), coef j • (X ^ j * Y ^ (N - j))) := by
    intro p p' α _ _
    have hcom : Commute (c₁ • winEv q p p' α X) (c₂ • winEv q p p' α Y) :=
      ((win_commute_parts hs₁ hs₂ w₁ w₂ p p' α).smul_right _).smul_left _
    rw [winAvg_combo, map_pow, map_add, map_smul, map_smul, hcom.add_pow, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_mul, map_pow, map_pow, smul_pow, smul_pow, smul_mul_smul_comm, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcoef]
    congr 1
    ring
  have hsum : ∑ j ∈ Finset.range (N + 1), coef j = 1 := by
    rw [hcoef, ← add_pow, hc, one_pow]
  -- error of each term
  have hterm : ∀ j, WinErr q k (X ^ j * Y ^ (N - j)) (winP A) (2 * r₁ ^ j + 2 * r₂ ^ (N - j)) := by
    intro j
    have e1 := (win_part_decay hq s₁ hs₁ hw₁ hτ₁ h₁ j).mul_right ((hw₂.pushW s₂).gateMix.pow_one (N - j))
    have e2 := (win_part_decay hq s₂ hs₂ hw₂ hτ₂ h₂ (N - j)).mul_left (GateMix.region A)
    exact (e1.trans e2).mono (le_of_eq (by ring))
  have hall := WinErr.sum (Finset.range (N + 1)) fun j _ => (hterm j).smul (hcoef0 j)
  rw [← Finset.sum_smul, hsum, one_smul] at hall
  refine (hbin.winErr.trans hall).mono ?_
  have s1 : ∑ j ∈ Finset.range (N + 1), coef j * (2 * r₁ ^ j + 2 * r₂ ^ (N - j)) =
      2 * (c₁ * r₁ + c₂) ^ N + 2 * (c₁ + c₂ * r₂) ^ N := by
    rw [add_pow, add_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hcoef, mul_pow]
    ring
  rw [zero_add, s1]
  have hτ₁' : (1 : ℝ) ≤ τ₁ := by exact_mod_cast hτ₁
  have hτ₂' : (1 : ℝ) ≤ τ₂ := by exact_mod_cast hτ₂
  have hM0 : 0 < M := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hc₁ (not_lt.1 hneg)
    linarith
  have key : ∀ (c τ : ℝ), 1 ≤ τ → τ ≤ c * M → 1 / (2 * M) ≤ c * (1 / (2 * τ)) := by
    intro c τ h1 h2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hexp : Real.exp (-(N / (2 * M))) = Real.exp (-(1 / (2 * M))) ^ N := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have b0 := Real.add_one_le_exp (-(1 / (2 * M)))
  have b1 : (c₁ * r₁ + c₂) ^ N ≤ Real.exp (-(1 / (2 * M))) ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have := key c₁ τ₁ hτ₁' hM₁
    rw [hr₁, mul_sub]
    linarith
  have b2 : (c₁ + c₂ * r₂) ^ N ≤ Real.exp (-(1 / (2 * M))) ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have := key c₂ τ₂ hτ₂' hM₂
    rw [hr₂, mul_sub]
    linarith
  rw [hexp]
  linarith

end StrongKDesign

end
