import RqcLean.Haar.Weingarten.Gluing

/-!
# Twirls of several copies: independent unitaries on two groups of copies, and a larger region

Let `T` be the Haar twirl of `U^{⊗(h+t)} ⊗ 1` for `U ∈ U(κ)`, `D = card κ`. This file bounds `T` in completely positive
order by twirls that are easier to handle, with constants of the correct order in the numbers of copies.

## Main results

* **`regionTwirl_cpLe_split`**: for `2 (h + t)² ≤ D`, `T ≤ 3 · (h + t choose h) · T_h ∘ T_t`, where `T_h` twirls the
  first `h` copies and `T_t` the last `t` copies, with independent unitaries.
* **`regionTwirl_cpLe_extend`**: for `2 h² ≤ D`, the twirl of `h` copies of `κ` is at most `2 R^(2h)` times the twirl
  of `h` copies of `κ × ρ`, `R = card ρ`.

**Proof idea.** Up to constant factors each twirl may be replaced by the approximate twirl `X ↦ D^{-k} Σ_σ tr(P_σ† X) P_σ`
(`regionTwirl_cpLe_approxMap`, `approxMap_cpLe_regionTwirl`), whose Choi matrix is a multiple of `Σ_σ [v = σ u]`. The
quadratic form of such a sum over a group `G` at a vector `x` is `|G|⁻¹ ‖Σ_g x ∘ g‖²` (`sum_norm_sq_orbitSum`). The first
result compares the group `S_{h+t}` with its subgroup `S_h × S_t` (`card_mul_orbitForm_le`). In the second result the
vector for `κ` is a partial trace over `h` copies of `ρ` of the vector for `κ × ρ`, and the Cauchy–Schwarz inequality
gives one factor `R^h`; the normalisations `D^{-h}` and `(D R)^{-h}` give the other one.
-/

open Equiv Equiv.Perm Finset
open scoped Matrix ComplexOrder

namespace Rqc.Weingarten

/-! ## Sums over the orbits of a finite group -/

section Orbit

variable {G K X : Type*} [Group G] [Fintype G] [Group K] [Fintype K] [Fintype X]

/-- The sum of `x` over the orbit of `u`. -/
def orbitSum (act : G → X ≃ X) (x : X → ℂ) (u : X) : ℂ := ∑ g, x (act g u)

/-- The quadratic form `re Σ_u Σ_g x̄(u) x(g u)`. -/
def orbitForm (act : G → X ≃ X) (x : X → ℂ) : ℝ := (∑ u, star (x u) * orbitSum act x u).re

omit [Fintype X] in
theorem orbitSum_act (act : G → X ≃ X) (hact : ∀ g g' u, act g (act g' u) = act (g' * g) u) (x : X → ℂ) (g : G)
    (u : X) : orbitSum act x (act g u) = orbitSum act x u := by
  simp only [orbitSum, hact]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl

theorem star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `‖Σ_g x ∘ g‖² = |G| · re Σ_u Σ_g x̄(u) x(g u)`. -/
theorem sum_norm_sq_orbitSum (act : G → X ≃ X) (hact : ∀ g g' u, act g (act g' u) = act (g' * g) u) (x : X → ℂ) :
    ∑ u, ‖orbitSum act x u‖ ^ 2 = Fintype.card G * orbitForm act x := by
  have h1 : ∑ u, star (orbitSum act x u) * orbitSum act x u =
      (Fintype.card G : ℂ) * ∑ u, star (x u) * orbitSum act x u := by
    calc ∑ u, star (orbitSum act x u) * orbitSum act x u
        = ∑ u, ∑ g, star (x (act g u)) * orbitSum act x (act g u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have h : star (orbitSum act x u) = ∑ g, star (x (act g u)) := by rw [orbitSum, star_sum]
          rw [h, Finset.sum_mul]
          exact Finset.sum_congr rfl fun g _ => by rw [orbitSum_act act hact]
      _ = ∑ g, ∑ u, star (x (act g u)) * orbitSum act x (act g u) := Finset.sum_comm
      _ = ∑ _g : G, ∑ u, star (x u) * orbitSum act x u :=
          Finset.sum_congr rfl fun g _ => Fintype.sum_equiv (act g) _ _ fun _ => rfl
      _ = (Fintype.card G : ℂ) * ∑ u, star (x u) * orbitSum act x u := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h2
  simp only [star_mul_self_re] at h2
  exact h2

/-- The Cauchy–Schwarz inequality for a sum of `card ι` numbers. -/
theorem norm_sum_sq_le_card {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖∑ i, f i‖ ^ 2 ≤ Fintype.card ι * ∑ i, ‖f i‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ‖f i‖)
  rw [Finset.card_univ] at h2
  exact h1.trans h2

/-- **A group and a subgroup.** If `K` acts through a map `φ : K → G`, then the average of `x̄(u) x(g u)` over `G` is at
most its average over `K`. -/
theorem card_mul_orbitForm_le (act : G → X ≃ X) (hact : ∀ g g' u, act g (act g' u) = act (g' * g) u) (φ : K → G)
    (hφ : ∀ a b, φ (a * b) = φ a * φ b) (x : X → ℂ) :
    (Fintype.card K : ℝ) * orbitForm act x ≤ Fintype.card G * orbitForm (fun a => act (φ a)) x := by
  obtain ⟨z, hz⟩ : ∃ z, z = orbitSum (fun a => act (φ a)) x := ⟨_, rfl⟩
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have e1 := sum_norm_sq_orbitSum act hact x
  have e2 := sum_norm_sq_orbitSum (fun a => act (φ a)) (fun a b u => by rw [hact, hφ]) x
  rw [← hz] at e2
  -- `|K|` times the sum over `G` is the sum over `G` of the sums over `K`
  have h1 : ∀ u, (Fintype.card K : ℂ) * orbitSum act x u = ∑ g, z (act g u) := by
    intro u
    have h : ∀ a : K, ∑ g, x (act (φ a) (act g u)) = orbitSum act x u := fun a => by
      simp only [hact]
      exact Fintype.sum_equiv (Equiv.mulRight (φ a)) _ _ fun _ => rfl
    rw [hz]
    unfold orbitSum
    rw [Finset.sum_comm]
    refine Eq.symm ((Finset.sum_congr rfl fun a _ => h a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  have h2 : ∀ u, (Fintype.card K : ℝ) ^ 2 * ‖orbitSum act x u‖ ^ 2 ≤ Fintype.card G * ∑ g, ‖z (act g u)‖ ^ 2 := by
    intro u
    have h := norm_sum_sq_le_card fun g => z (act g u)
    rw [← h1 u, norm_mul, Complex.norm_natCast, mul_pow] at h
    exact h
  have h3 : (Fintype.card K : ℝ) ^ 2 * ∑ u, ‖orbitSum act x u‖ ^ 2 ≤
      Fintype.card G * (Fintype.card G * ∑ u, ‖z u‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ => h2 u).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    calc ∑ g, ∑ u, ‖z (act g u)‖ ^ 2 = ∑ _g : G, ∑ u, ‖z u‖ ^ 2 :=
          Finset.sum_congr rfl fun g _ => Fintype.sum_equiv (act g) _ _ fun _ => rfl
      _ = Fintype.card G * ∑ u, ‖z u‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [e1, e2] at h3
  refine le_of_mul_le_mul_left ?_ (mul_pos hK hG)
  calc (Fintype.card K : ℝ) * Fintype.card G * (Fintype.card K * orbitForm act x)
      = (Fintype.card K : ℝ) ^ 2 * (Fintype.card G * orbitForm act x) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

end Orbit

/-! ## Two groups of copies -/

section Split

variable {κ : Type*} {h t : ℕ} {S I : Type*}

/-- The first `h` of `h + t` copies. -/
def hdC (f : Fin (h + t) → κ) : Fin h → κ := fun m => f (Fin.castAdd t m)

/-- The last `t` of `h + t` copies. -/
def tlC (f : Fin (h + t) → κ) : Fin t → κ := fun m => f (Fin.natAdd h m)

theorem hdC_append (a : Fin h → κ) (b : Fin t → κ) : hdC (Fin.append a b) = a :=
  funext fun m => Fin.append_left a b m

theorem tlC_append (a : Fin h → κ) (b : Fin t → κ) : tlC (Fin.append a b) = b :=
  funext fun m => Fin.append_right a b m

theorem hdC_tlC_ext {f g : Fin (h + t) → κ} (h1 : hdC f = hdC g) (h2 : tlC f = tlC g) : f = g :=
  funext fun m => Fin.addCases (motive := fun m => f m = g m) (fun i => congrFun h1 i) (fun i => congrFun h2 i) m

theorem append_hdC_tlC (f : Fin (h + t) → κ) : Fin.append (hdC f) (tlC f) = f :=
  hdC_tlC_ext (hdC_append _ _) (tlC_append _ _)

/-- The first `h` copies as the copies, the last `t` copies as part of the spectator. -/
def headE (e : I ≃ (Fin (h + t) → κ) × S) : I ≃ (Fin h → κ) × ((Fin t → κ) × S) where
  toFun x := (hdC (e x).1, (tlC (e x).1, (e x).2))
  invFun y := e.symm (Fin.append y.1 y.2.1, y.2.2)
  left_inv x := by
    show e.symm (Fin.append (hdC (e x).1) (tlC (e x).1), (e x).2) = x
    rw [append_hdC_tlC]
    exact e.symm_apply_apply x
  right_inv y := by
    show (hdC (e (e.symm (Fin.append y.1 y.2.1, y.2.2))).1, (tlC (e (e.symm (Fin.append y.1 y.2.1, y.2.2))).1,
      (e (e.symm (Fin.append y.1 y.2.1, y.2.2))).2)) = y
    rw [e.apply_symm_apply, hdC_append, tlC_append]

/-- The last `t` copies as the copies, the first `h` copies as part of the spectator. -/
def tailE (e : I ≃ (Fin (h + t) → κ) × S) : I ≃ (Fin t → κ) × ((Fin h → κ) × S) where
  toFun x := (tlC (e x).1, (hdC (e x).1, (e x).2))
  invFun y := e.symm (Fin.append y.2.1 y.1, y.2.2)
  left_inv x := by
    show e.symm (Fin.append (hdC (e x).1) (tlC (e x).1), (e x).2) = x
    rw [append_hdC_tlC]
    exact e.symm_apply_apply x
  right_inv y := by
    show (tlC (e (e.symm (Fin.append y.2.1 y.1, y.2.2))).1, (hdC (e (e.symm (Fin.append y.2.1 y.1, y.2.2))).1,
      (e (e.symm (Fin.append y.2.1 y.1, y.2.2))).2)) = y
    rw [e.apply_symm_apply, hdC_append, tlC_append]

theorem headE_apply (e : I ≃ (Fin (h + t) → κ) × S) (x : I) :
    headE e x = (hdC (e x).1, (tlC (e x).1, (e x).2)) := rfl

theorem tailE_apply (e : I ≃ (Fin (h + t) → κ) × S) (x : I) :
    tailE e x = (tlC (e x).1, (hdC (e x).1, (e x).2)) := rfl

/-- The permutation of `h + t` copies that acts by `σ` on the first `h` and by `τ` on the last `t` copies. -/
def blockPerm (a : Perm (Fin h) × Perm (Fin t)) : Perm (Fin (h + t)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr a.1 a.2).trans finSumFinEquiv)

theorem blockPerm_castAdd (a : Perm (Fin h) × Perm (Fin t)) (m : Fin h) :
    blockPerm a (Fin.castAdd t m) = Fin.castAdd t (a.1 m) := by
  show finSumFinEquiv (Equiv.sumCongr a.1 a.2 (finSumFinEquiv.symm (Fin.castAdd t m))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem blockPerm_natAdd (a : Perm (Fin h) × Perm (Fin t)) (m : Fin t) :
    blockPerm a (Fin.natAdd h m) = Fin.natAdd h (a.2 m) := by
  show finSumFinEquiv (Equiv.sumCongr a.1 a.2 (finSumFinEquiv.symm (Fin.natAdd h m))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem blockPerm_mul (a b : Perm (Fin h) × Perm (Fin t)) : blockPerm (a * b) = blockPerm a * blockPerm b := by
  refine Equiv.ext fun m => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) m
  · rw [Equiv.Perm.mul_apply, blockPerm_castAdd, blockPerm_castAdd, blockPerm_castAdd]
    rfl
  · rw [Equiv.Perm.mul_apply, blockPerm_natAdd, blockPerm_natAdd, blockPerm_natAdd]
    rfl

theorem hdC_comp_blockPerm (f : Fin (h + t) → κ) (a : Perm (Fin h) × Perm (Fin t)) :
    hdC (f ∘ blockPerm a) = hdC f ∘ a.1 := funext fun m => congrArg f (blockPerm_castAdd a m)

theorem tlC_comp_blockPerm (f : Fin (h + t) → κ) (a : Perm (Fin h) × Perm (Fin t)) :
    tlC (f ∘ blockPerm a) = tlC f ∘ a.2 := funext fun m => congrArg f (blockPerm_natAdd a m)

/-- The two halves of a pair of families of `h + t` copies. -/
theorem eq_pairAct_blockPerm_iff (a : Perm (Fin h) × Perm (Fin t)) (u v : (Fin (h + t) → κ) × (Fin (h + t) → κ)) :
    v = pairAct κ (blockPerm a) u ↔ (tlC v.1, tlC v.2) = pairAct κ a.2 (tlC u.1, tlC u.2) ∧
      (hdC v.1, hdC v.2) = pairAct κ a.1 (hdC u.1, hdC u.2) := by
  constructor
  · rintro rfl
    exact ⟨Prod.ext (tlC_comp_blockPerm u.1 a) (tlC_comp_blockPerm u.2 a),
      Prod.ext (hdC_comp_blockPerm u.1 a) (hdC_comp_blockPerm u.2 a)⟩
  · rintro ⟨h1, h2⟩
    refine Prod.ext (hdC_tlC_ext ?_ ?_) (hdC_tlC_ext ?_ ?_)
    · exact (congrArg Prod.fst h2).trans (hdC_comp_blockPerm u.1 a).symm
    · exact (congrArg Prod.fst h1).trans (tlC_comp_blockPerm u.1 a).symm
    · exact (congrArg Prod.snd h2).trans (hdC_comp_blockPerm u.2 a).symm
    · exact (congrArg Prod.snd h1).trans (tlC_comp_blockPerm u.2 a).symm

variable [Fintype κ] [DecidableEq κ]

variable (κ h t) in
/-- The Choi matrix of the product of the approximate twirls of the first `h` and of the last `t` copies. -/
noncomputable def splitChoi : Matrix ((Fin (h + t) → κ) × (Fin (h + t) → κ)) ((Fin (h + t) → κ) × (Fin (h + t) → κ)) ℂ :=
  Matrix.of fun u v => approxChoi κ t (tlC u.1, tlC u.2) (tlC v.1, tlC v.2) *
    approxChoi κ h (hdC u.1, hdC u.2) (hdC v.1, hdC v.2)

theorem splitChoi_apply (u v : (Fin (h + t) → κ) × (Fin (h + t) → κ)) :
    splitChoi κ h t u v = ((Fintype.card κ : ℂ) ^ (h + t))⁻¹ *
      ∑ a : Perm (Fin h) × Perm (Fin t), if v = pairAct κ (blockPerm a) u then 1 else 0 := by
  have h1 : ∀ a : Perm (Fin h) × Perm (Fin t), (if v = pairAct κ (blockPerm a) u then (1 : ℂ) else 0) =
      (if (tlC v.1, tlC v.2) = pairAct κ a.2 (tlC u.1, tlC u.2) then 1 else 0) *
        (if (hdC v.1, hdC v.2) = pairAct κ a.1 (hdC u.1, hdC u.2) then 1 else 0) := by
    intro a
    rw [if_congr (eq_pairAct_blockPerm_iff a u v) rfl rfl]
    by_cases h1 : (tlC v.1, tlC v.2) = pairAct κ a.2 (tlC u.1, tlC u.2)
    · by_cases h2 : (hdC v.1, hdC v.2) = pairAct κ a.1 (hdC u.1, hdC u.2)
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, one_mul]
      · rw [ite_eq_right fun h' => h2 h'.2, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right fun h' => h1 h'.1, ite_eq_right h1, zero_mul]
  have h2 : (∑ a : Perm (Fin h) × Perm (Fin t), if v = pairAct κ (blockPerm a) u then (1 : ℂ) else 0) =
      (∑ τ : Perm (Fin t), if (tlC v.1, tlC v.2) = pairAct κ τ (tlC u.1, tlC u.2) then 1 else 0) *
        ∑ σ : Perm (Fin h), if (hdC v.1, hdC v.2) = pairAct κ σ (hdC u.1, hdC u.2) then 1 else 0 := by
    rw [Finset.sum_congr rfl fun a _ => h1 a, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_comm]
  rw [h2, pow_add, mul_inv]
  simp only [splitChoi, approxChoi, Matrix.of_apply]
  ring

variable [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]

omit [Fintype S] in
/-- **The Choi matrix of the product of the approximate twirls** of the first `h` and of the last `t` copies. -/
theorem choi_approxMap_split (e : I ≃ (Fin (h + t) → κ) × S) :
    choi (approxMap κ h (headE e) ∘ₗ approxMap κ t (tailE e)) = liftChoi e (splitChoi κ h t) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [choi_comp, choi_approxMap, choi_approxMap]
  -- the only intermediate index that contributes
  have hex : ∀ i a : I, ∃ c, tailE e c = ((tailE e a).1, (tailE e i).2) := fun i a =>
    ⟨(tailE e).symm ((tailE e a).1, (tailE e i).2), (tailE e).apply_symm_apply _⟩
  have key : ∀ {i a c c₀ : I}, tailE e c₀ = ((tailE e a).1, (tailE e i).2) → c ≠ c₀ →
      ¬ ((tailE e c).2 = (tailE e i).2 ∧ (headE e a).2 = (headE e c).2) := by
    intro i a c c₀ h0 hne h'
    refine hne ((tailE e).injective ?_)
    rw [h0]
    exact Prod.ext (congrArg Prod.fst h'.2).symm h'.1
  obtain ⟨c₀, hc₀⟩ := hex i a
  obtain ⟨d₀, hd₀⟩ := hex j b
  refine (Finset.sum_eq_single c₀ (fun c _ hc => Finset.sum_eq_zero fun d _ => ?_)
    (fun h' => absurd (Finset.mem_univ _) h')).trans ((Finset.sum_eq_single d₀ (fun d _ hd => ?_)
    (fun h' => absurd (Finset.mem_univ _) h')).trans ?_)
  · by_cases h1 : (tailE e c).2 = (tailE e i).2
    · have h2 : ¬ (headE e a).2 = (headE e c).2 := fun h2 => key hc₀ hc ⟨h1, h2⟩
      simp only [liftChoi, Matrix.of_apply]
      rw [ite_eq_right h2, zero_mul, zero_mul, mul_zero]
    · simp only [liftChoi, Matrix.of_apply]
      rw [ite_eq_right h1, zero_mul, zero_mul, zero_mul]
  · by_cases h1 : (tailE e d).2 = (tailE e j).2
    · have h2 : ¬ (headE e b).2 = (headE e d).2 := fun h2 => key hd₀ hd ⟨h1, h2⟩
      simp only [liftChoi, Matrix.of_apply]
      rw [ite_eq_right h2, mul_zero, zero_mul, mul_zero]
    · simp only [liftChoi, Matrix.of_apply]
      rw [ite_eq_right h1, mul_zero, zero_mul, zero_mul]
  · have hH : ∀ {i a c₀ : I}, tailE e c₀ = ((tailE e a).1, (tailE e i).2) →
        headE e c₀ = (hdC (e i).1, (tlC (e a).1, (e i).2)) := by
      intro i a c₀ h0
      exact Prod.ext (congrArg (fun p => p.2.1) h0) (Prod.ext (congrArg (fun p => p.1) h0)
        (congrArg (fun p => p.2.2) h0))
    simp only [liftChoi, Matrix.of_apply, splitChoi]
    rw [hc₀, hd₀, hH hc₀, hH hd₀]
    simp only [headE_apply, tailE_apply, Prod.mk.injEq, true_and, ite_true, one_mul]
    ring

/-- The quadratic form of `D^{-k} Σ_a [v = φ(a) u]`. -/
theorem re_qform_permSum {k : ℕ} {K : Type*} [Group K] [Fintype K]
    (M : Matrix ((Fin k → κ) × (Fin k → κ)) ((Fin k → κ) × (Fin k → κ)) ℂ) (φ : K → Perm (Fin k))
    (hM : ∀ u v, M u v = ((Fintype.card κ : ℂ) ^ k)⁻¹ * ∑ a, if v = pairAct κ (φ a) u then 1 else 0)
    (x : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (qform M x).re = ((Fintype.card κ : ℝ) ^ k)⁻¹ * orbitForm (fun a => pairAct κ (φ a)) x := by
  have h1 : ∀ u, ∑ v, M u v * x v = ((Fintype.card κ : ℂ) ^ k)⁻¹ * orbitSum (fun a => pairAct κ (φ a)) x u := by
    intro u
    simp only [hM, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : qform M x = ((((Fintype.card κ : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
      ∑ u, star (x u) * orbitSum (fun a => pairAct κ (φ a)) x u := by
    rw [qform_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h1 u]
    push_cast
    ring
  rw [h2, Complex.re_ofReal_mul]
  rfl

theorem re_qform_approxChoi {k : ℕ} (x : (Fin k → κ) × (Fin k → κ) → ℂ) :
    (qform (approxChoi κ k) x).re = ((Fintype.card κ : ℝ) ^ k)⁻¹ * orbitForm (fun σ : Perm (Fin k) => pairAct κ σ) x :=
  re_qform_permSum (approxChoi κ k) (fun σ => σ) (fun _ _ => rfl) x

/-- `S_{h+t}` against its subgroup `S_h × S_t`, for the Choi matrices of the approximate twirls. -/
theorem re_qform_approxChoi_le_split (x : (Fin (h + t) → κ) × (Fin (h + t) → κ) → ℂ) :
    (qform (approxChoi κ (h + t)) x).re ≤ ((h + t).choose h : ℝ) * (qform (splitChoi κ h t) x).re := by
  rw [re_qform_approxChoi, re_qform_permSum (splitChoi κ h t) blockPerm splitChoi_apply]
  have h1 := card_mul_orbitForm_le (fun σ : Perm (Fin (h + t)) => pairAct κ σ)
    (fun π ρ u => pairAct_pairAct κ π ρ u) (blockPerm (h := h) (t := t)) blockPerm_mul x
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at h1
  have h2 : (h + t).choose h * h.factorial * t.factorial = (h + t).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right h t)
    rwa [Nat.add_sub_cancel_left] at h
  have h3 : (0 : ℝ) < ((h.factorial * t.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos h.factorial_pos t.factorial_pos
  have h4 : ((h + t).factorial : ℝ) = ((h.factorial * t.factorial : ℕ) : ℝ) * ((h + t).choose h : ℝ) := by
    rw [← h2]
    push_cast
    ring
  rw [h4, mul_assoc] at h1
  have h5 := le_of_mul_le_mul_left h1 h3
  have h6 : (0 : ℝ) ≤ ((Fintype.card κ : ℝ) ^ (h + t))⁻¹ := by positivity
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h5 h6

end Split

/-! ## The error of the approximate twirls -/

section Const

/-- For `2 k² ≤ D` with `D ≥ 1` the error of the approximate twirl is at most `1/3`, and `k ≤ D`. -/
theorem glueGamma_le_third {D k : ℕ} (hD : 0 < D) (h : 2 * k ^ 2 ≤ D) : glueGamma D k ≤ 1 / 3 ∧ k ≤ D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hx : (k : ℝ) ^ 2 / (2 * D) ≤ 1 / 4 := by
    rw [div_le_iff₀ (mul_pos two_pos hDr)]
    have : (2 * (k : ℝ) ^ 2) ≤ D := by exact_mod_cast h
    linarith only [this]
  have h1 := (one_add_glueGamma_le_exp_of_le (D := D) (k := k) hD le_rfl).trans
    ((Real.exp_le_exp.2 hx).trans exp_quarter_le)
  exact ⟨by linarith only [h1], by nlinarith only [h, Nat.zero_le k]⟩

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- The twirl is at most `3/2` times the approximate twirl. -/
theorem regionTwirl_cpLe_approxMap_const (h : 2 * k ^ 2 ≤ Fintype.card κ) (e : I ≃ (Fin k → κ) × S) :
    CPLe (regionTwirl κ k e) (((3 / 2 : ℝ) : ℂ) • approxMap κ k e) := by
  obtain ⟨h1, h2⟩ := glueGamma_le_third Fintype.card_pos h
  refine (regionTwirl_cpLe_approxMap h2 (by linarith only [h1]) e).trans (cpLe_real_smul_of_le (isCP_approxMap h2 e) ?_)
  rw [inv_le_comm₀ (by linarith only [h1]) (by norm_num), show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
  linarith only [h1]

/-- The approximate twirl is at most `4/3` times the twirl. -/
theorem approxMap_cpLe_regionTwirl_const (h : 2 * k ^ 2 ≤ Fintype.card κ) (e : I ≃ (Fin k → κ) × S) :
    CPLe (approxMap κ k e) (((4 / 3 : ℝ) : ℂ) • regionTwirl κ k e) := by
  obtain ⟨h1, h2⟩ := glueGamma_le_third Fintype.card_pos h
  exact (approxMap_cpLe_regionTwirl h2 (by linarith only [h1]) e).trans
    (cpLe_real_smul_of_le (isCP_regionTwirl e) (by linarith only [h1]))

end Const

/-! ## The two comparisons -/

section Main

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] {h t : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
  {I : Type*} [Fintype I] [DecidableEq I]

theorem zero_le_ofReal {c : ℝ} (hc : 0 ≤ c) : (0 : ℂ) ≤ (c : ℂ) := Complex.zero_le_real.2 hc

/-- The approximate twirl of `h + t` copies is at most `(h + t choose h)` times the product of the approximate twirls of
the first `h` and of the last `t` copies. -/
theorem approxMap_cpLe_split (e : I ≃ (Fin (h + t) → κ) × S) (hk : h + t ≤ Fintype.card κ) :
    CPLe (approxMap κ (h + t) e)
      ((((h + t).choose h : ℝ) : ℂ) • (approxMap κ h (headE e) ∘ₗ approxMap κ t (tailE e))) := by
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · have h1 : IsCP (approxMap κ h (headE e) ∘ₗ approxMap κ t (tailE e)) :=
      (isCP_approxMap ((Nat.le_add_right h t).trans hk) (headE e)).comp
        (isCP_approxMap ((Nat.le_add_left t h).trans hk) (tailE e))
    rw [choi_smul]
    exact (isHermitian_real_smul h1.posSemidef_choi.isHermitian _).sub (isCP_approxMap hk e).posSemidef_choi.isHermitian
  · rw [choi_smul, qform_smul, Complex.re_ofReal_mul, choi_approxMap_split, choi_approxMap, qform_liftChoi, qform_liftChoi]
    exact re_qform_approxChoi_le_split (reduceVec e x)

/-- **Independent unitaries on two groups of copies.** For `2 (h + t)² ≤ D`, the twirl by `U^{⊗(h+t)}` is at most
`3 (h + t choose h)` times the twirl by `U^{⊗h} ⊗ V^{⊗t}` with independent `U` and `V`. -/
theorem regionTwirl_cpLe_split (hD : 2 * (h + t) ^ 2 ≤ Fintype.card κ) (e : I ≃ (Fin (h + t) → κ) × S) :
    CPLe (regionTwirl κ (h + t) e)
      (((3 * ((h + t).choose h : ℝ) : ℝ) : ℂ) • (regionTwirl κ h (headE e) ∘ₗ regionTwirl κ t (tailE e))) := by
  have hh : 2 * h ^ 2 ≤ Fintype.card κ := by nlinarith only [hD, Nat.zero_le h, Nat.zero_le t]
  have ht : 2 * t ^ 2 ≤ Fintype.card κ := by nlinarith only [hD, Nat.zero_le h, Nat.zero_le t]
  have hc0 : (0 : ℝ) ≤ ((h + t).choose h : ℝ) := Nat.cast_nonneg _
  have h1 := regionTwirl_cpLe_approxMap_const hD e
  have h2 := approxMap_cpLe_split e (glueGamma_le_third Fintype.card_pos hD).2
  have h3 : CPLe (approxMap κ h (headE e) ∘ₗ approxMap κ t (tailE e))
      (((16 / 9 : ℝ) : ℂ) • (regionTwirl κ h (headE e) ∘ₗ regionTwirl κ t (tailE e))) := by
    have h4 := CPLe.comp ((isCP_regionTwirl (headE e)).smul (zero_le_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)))
      (isCP_approxMap (glueGamma_le_third Fintype.card_pos ht).2 (tailE e))
      (approxMap_cpLe_regionTwirl_const hh (headE e)) (approxMap_cpLe_regionTwirl_const ht (tailE e))
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Complex.ofReal_mul] at h4
    have e1 : (4 / 3 : ℝ) * (4 / 3) = 16 / 9 := by norm_num
    rwa [e1] at h4
  have h5 := h1.trans ((h2.trans (h3.smul (zero_le_ofReal hc0))).smul (zero_le_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)))
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h5
  refine h5.trans (cpLe_real_smul_of_le ((isCP_regionTwirl _).comp (isCP_regionTwirl _)) ?_)
  linarith only [hc0]

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]

/-- The part `κ` of `h` copies of `κ × ρ` as the copies, and the part `ρ` as spectator. -/
def partE (e : I ≃ (Fin h → κ × ρ) × S) : I ≃ (Fin h → κ) × ((Fin h → ρ) × S) where
  toFun x := (fun m => ((e x).1 m).1, (fun m => ((e x).1 m).2, (e x).2))
  invFun y := e.symm (fun m => (y.1 m, y.2.1 m), y.2.2)
  left_inv x := e.symm_apply_apply x
  right_inv y := by
    show (fun m => ((e (e.symm (fun m => (y.1 m, y.2.1 m), y.2.2))).1 m).1,
      (fun m => ((e (e.symm (fun m => (y.1 m, y.2.1 m), y.2.2))).1 m).2,
        (e (e.symm (fun m => (y.1 m, y.2.1 m), y.2.2))).2)) = y
    rw [e.apply_symm_apply]

/-- A pair of families for `κ` and one family for `ρ`, used twice, give a pair of families for `κ × ρ`. -/
def zipC (u : (Fin h → κ) × (Fin h → κ)) (c : Fin h → ρ) : (Fin h → κ × ρ) × (Fin h → κ × ρ) :=
  (fun m => (u.1 m, c m), fun m => (u.2 m, c m))

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [DecidableEq S] [Fintype I] [DecidableEq I] [DecidableEq ρ]
  [Nonempty ρ] in
theorem reduceVec_partE (e : I ≃ (Fin h → κ × ρ) × S) (x : I × I → ℂ) (u : (Fin h → κ) × (Fin h → κ)) :
    reduceVec (partE e) x u = ∑ c, reduceVec e x (zipC u c) := by
  unfold reduceVec
  rw [Fintype.sum_prod_type]
  rfl

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] [DecidableEq ρ] [Nonempty ρ] in
/-- The sum over the orbit commutes with the partial trace. -/
theorem orbitSum_partialTrace (w : (Fin h → κ × ρ) × (Fin h → κ × ρ) → ℂ) (u : (Fin h → κ) × (Fin h → κ)) :
    orbitSum (fun σ : Perm (Fin h) => pairAct κ σ) (fun v => ∑ c, w (zipC v c)) u =
      ∑ c, orbitSum (fun σ : Perm (Fin h) => pairAct (κ × ρ) σ) w (zipC u c) := by
  unfold orbitSum
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Eq.symm (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ρ)) _ _ fun c => ?_)
  refine congrArg w (Prod.ext (funext fun m => ?_) (funext fun m => ?_)) <;> rfl

omit [Nonempty κ] [DecidableEq ρ] [Nonempty ρ] [DecidableEq κ] in
theorem sum_zipC_le (f : (Fin h → κ × ρ) × (Fin h → κ × ρ) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ u : (Fin h → κ) × (Fin h → κ), ∑ c : Fin h → ρ, f (zipC u c) ≤ ∑ v, f v := by
  classical
  have hinj : Function.Injective fun p : ((Fin h → κ) × (Fin h → κ)) × (Fin h → ρ) => zipC p.1 p.2 := by
    rintro ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩ hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    refine Prod.ext (Prod.ext (funext fun m => ?_) (funext fun m => ?_)) (funext fun m => ?_)
    · exact congrArg Prod.fst (congrFun h1 m)
    · exact congrArg Prod.fst (congrFun h2 m)
    · exact congrArg Prod.snd (congrFun h1 m)
  rw [← Fintype.sum_prod_type' fun u c => f (zipC u c), ← Finset.sum_image (f := f) fun a _ b _ hab => hinj hab]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hf v

omit [DecidableEq κ] [Nonempty κ] [DecidableEq ρ] [Nonempty ρ] in
theorem orbitForm_partialTrace_le (w : (Fin h → κ × ρ) × (Fin h → κ × ρ) → ℂ) :
    orbitForm (fun σ : Perm (Fin h) => pairAct κ σ) (fun v => ∑ c, w (zipC v c)) ≤
      (Fintype.card ρ : ℝ) ^ h * orbitForm (fun σ : Perm (Fin h) => pairAct (κ × ρ) σ) w := by
  have hG : (0 : ℝ) < Fintype.card (Perm (Fin h)) := by exact_mod_cast Fintype.card_pos
  have e1 := sum_norm_sq_orbitSum (fun σ : Perm (Fin h) => pairAct κ σ) (fun π ρ u => pairAct_pairAct κ π ρ u)
    fun v => ∑ c, w (zipC v c)
  have e2 := sum_norm_sq_orbitSum (fun σ : Perm (Fin h) => pairAct (κ × ρ) σ)
    (fun π ρ' u => pairAct_pairAct (κ × ρ) π ρ' u) w
  have h1 : ∑ u, ‖orbitSum (fun σ : Perm (Fin h) => pairAct κ σ) (fun v => ∑ c, w (zipC v c)) u‖ ^ 2 ≤
      (Fintype.card ρ : ℝ) ^ h * ∑ v, ‖orbitSum (fun σ : Perm (Fin h) => pairAct (κ × ρ) σ) w v‖ ^ 2 := by
    calc _ ≤ ∑ u : (Fin h → κ) × (Fin h → κ), (Fintype.card ρ : ℝ) ^ h *
          ∑ c, ‖orbitSum (fun σ : Perm (Fin h) => pairAct (κ × ρ) σ) w (zipC u c)‖ ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [orbitSum_partialTrace w u]
          refine (norm_sum_sq_le_card _).trans (le_of_eq ?_)
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_zipC_le (fun v => ‖orbitSum (fun σ : Perm (Fin h) => pairAct (κ × ρ) σ) w v‖ ^ 2) fun v => sq_nonneg _)
            (by positivity)
  rw [e1, e2, mul_left_comm] at h1
  exact le_of_mul_le_mul_left h1 hG

theorem approxMap_cpLe_extend (hk : h ≤ Fintype.card κ) (e : I ≃ (Fin h → κ × ρ) × S) :
    CPLe (approxMap κ h (partE e)) ((((Fintype.card ρ : ℝ) ^ (2 * h) : ℝ) : ℂ) • approxMap (κ × ρ) h e) := by
  have hk' : h ≤ Fintype.card (κ × ρ) := by
    rw [Fintype.card_prod]
    exact hk.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_smul]
    exact (isHermitian_real_smul (isCP_approxMap hk' e).posSemidef_choi.isHermitian _).sub
      (isCP_approxMap hk (partE e)).posSemidef_choi.isHermitian
  · rw [choi_smul, qform_smul, Complex.re_ofReal_mul, choi_approxMap, choi_approxMap, qform_liftChoi, qform_liftChoi,
      re_qform_approxChoi, re_qform_approxChoi]
    have h1 : reduceVec (partE e) x = fun u => ∑ c, reduceVec e x (zipC u c) := funext fun u => reduceVec_partE e x u
    rw [h1]
    have h2 := orbitForm_partialTrace_le (reduceVec e x)
    have hD : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    have hR : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Nat.cast_mul, mul_pow, two_mul, pow_add]
    field_simp

/-- **A larger region.** For `2 h² ≤ D`, `D = card κ`, the twirl of `h` copies of `κ` is at most `2 R^(2h)` times the twirl
of `h` copies of `κ × ρ`, `R = card ρ`. -/
theorem regionTwirl_cpLe_extend (hD : 2 * h ^ 2 ≤ Fintype.card κ) (e : I ≃ (Fin h → κ × ρ) × S) :
    CPLe (regionTwirl κ h (partE e))
      (((2 * (Fintype.card ρ : ℝ) ^ (2 * h) : ℝ) : ℂ) • regionTwirl (κ × ρ) h e) := by
  have hD' : 2 * h ^ 2 ≤ Fintype.card (κ × ρ) := by
    rw [Fintype.card_prod]
    exact hD.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hR : (0 : ℝ) ≤ (Fintype.card ρ : ℝ) ^ (2 * h) := by positivity
  have h1 := regionTwirl_cpLe_approxMap_const hD (partE e)
  have h2 := approxMap_cpLe_extend (glueGamma_le_third Fintype.card_pos hD).2 e
  have h3 := approxMap_cpLe_regionTwirl_const hD' e
  have h5 := h1.trans ((h2.trans (h3.smul (zero_le_ofReal hR))).smul (zero_le_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)))
  rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h5
  refine h5.trans (cpLe_real_smul_of_le (isCP_regionTwirl _) (le_of_eq ?_))
  ring

end Main

end Rqc.Weingarten
