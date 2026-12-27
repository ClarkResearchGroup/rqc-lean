import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Step
import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.TrackedMean
import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Loose

/-!
# Small blocks are rare: random edges

`looseRare_randomEdges` (Theorem C (ii) of `r4_labels.md`, small blocks split into single sites): for every `c` and
`η > 0` there is a constant `C` that depends on `q`, `c`, `η` only such that after `C E` independent uniformly random
edges of a connected graph with `E` edges, from every start, the averaged density is a mixture of unit states with parts
of at least `c` sites and rare single sites.

The edges are divided into a first part of `t₀` edges, after which the labels have almost forgotten the start
(`LooseMean.good_mean`), and a second part of `t₁` edges. The block chain is started from single sites with the labels
after the first part. The mixture runs over these labels, the edges of the second part and the outcomes of their gates
(`LooseMean.Hist`). Every set of sites that is neither empty nor full is left by a random edge with probability at least
`1/E` (`LooseMean.cut_ge`), so that both parts have order `E` edges.
-/

open Finset StrongDesign StrongKDesign

noncomputable section

namespace BlockEquilibration.Collision

variable {n : ℕ}

/-- `T` independent edges of law `w` applied to the density `f`, averaged over the edges. -/
def meanAct (q : ℝ) (w : Edge n → ℝ) (T : ℕ) (f : Config n → ℝ) (x : Config n) : ℝ :=
  ∑ γ : Fin T → Edge n, schedWeight w γ * act q ((List.ofFn γ).map toGate) f x

namespace LooseMean

variable {q : ℝ} {w : Edge n → ℝ}

/-! ## The edges of the second part and the outcomes of their gates -/

/-- `t` edges, with an outcome for the gate of each of them. -/
abbrev Hist (n t : ℕ) : Type := Σ γ : Fin t → Edge n, Outs (gates γ)

/-- A sum over edges and outcomes, as a mean over the edges. -/
theorem sum_hist (w : Edge n → ℝ) (t : ℕ) (g : (W : List (Gate n)) → Outs W → ℝ) :
    ∑ p : Hist n t, schedWeight w p.1 * g (gates p.1) p.2 = schedSum w t fun W => ∑ ω : Outs W, g W ω := by
  have h1 : ∑ p : Hist n t, schedWeight w p.1 * g (gates p.1) p.2 =
      ∑ γ : Fin t → Edge n, ∑ ω : Outs (gates γ), schedWeight w γ * g (gates γ) ω :=
    Fintype.sum_sigma fun p : Hist n t => schedWeight w p.1 * g (gates p.1) p.2
  rw [h1]
  exact Finset.sum_congr rfl fun γ _ => (Finset.mul_sum _ _ _).symm

theorem schedSum_const (hw1 : ∑ e, w e = 1) (b : ℝ) (t : ℕ) : schedSum w t (fun _ => b) = b := by
  induction t with
  | zero => exact schedSum_zero w fun _ => b
  | succ t ih =>
    have h1 : schedSum w (t + 1) (fun _ => b) = ∑ e, w e * schedSum w t fun _ => b := schedSum_succ w t fun _ => b
    rw [h1, ih, ← Finset.sum_mul, hw1, one_mul]

/-- The total probability of the edges and outcomes, for given labels. -/
theorem sum_hist_chance (hq : 1 < q) (hw1 : ∑ e, w e = 1) (t : ℕ) (b : Config n) :
    ∑ p : Hist n t, schedWeight w p.1 * chance q (gates p.1) p.2 b = 1 := by
  have h1 := sum_hist w t fun W ω => chance q W ω b
  have h2 : schedSum w t (fun W => ∑ ω : Outs W, chance q W ω b) = schedSum w t fun _ => 1 :=
    schedSum_congr w t fun W => sum_chance hq W b
  exact h1.trans (h2.trans (schedSum_const hw1 1 t))

/-! ## The two parts of the edges -/

/-- The probability of the labels `b` after `t` random edges, from `a`. -/
def meanLaw (q : ℝ) (w : Edge n → ℝ) (t : ℕ) (a b : Config n) : ℝ :=
  piWeight q b * meanOp q w t (pointDensity q a) b

theorem meanLaw_nonneg (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) (t : ℕ) (a b : Config n) : 0 ≤ meanLaw q w t a b :=
  mul_nonneg (piWeight_pos hq b).le (meanOp_nonneg hq hw0 t (pointDensity q a) (pointDensity_nonneg hq a) b)

theorem sum_meanLaw_mul (hq : 1 < q) (w : Edge n → ℝ) (t : ℕ) (a : Config n) (f : Config n → ℝ) :
    ∑ b, meanLaw q w t a b * f b = meanOp q w t f a := by
  have h1 : ∀ b, meanLaw q w t a b * f b = piWeight q b * (f b * meanOp q w t (pointDensity q a) b) := by
    intro b
    unfold meanLaw
    ring
  rw [Finset.sum_congr rfl fun b _ => h1 b, sum_mul_meanOp, sum_mul_pointDensity hq]

/-- The second part, from the labels `b`: a mean over the edges and the outcomes. -/
theorem meanOp_point (hq : 1 < q) (w : Edge n → ℝ) (t : ℕ) (b x : Config n) :
    meanOp q w t (pointDensity q b) x = ∑ p : Hist n t, schedWeight w p.1 * chance q (gates p.1) p.2 b *
      labelState q (endLab (gates p.1) p.2 (SLab.init b)) x := by
  have h1 : meanOp q w t (pointDensity q b) x = schedSum w t fun W => act q W (pointDensity q b) x :=
    (schedSum_act q w t x (pointDensity q b)).symm
  have h2 : schedSum w t (fun W => act q W (pointDensity q b) x) =
      schedSum w t fun W => ∑ ω : Outs W, chance q W ω b * labelState q (endLab W ω (SLab.init b)) x :=
    schedSum_congr w t fun W => act_point hq W b x
  have h3 := sum_hist w t fun W ω => chance q W ω b * labelState q (endLab W ω (SLab.init b)) x
  have h4 : ∑ p : Hist n t, schedWeight w p.1 * (chance q (gates p.1) p.2 b *
      labelState q (endLab (gates p.1) p.2 (SLab.init b)) x) =
      ∑ p : Hist n t, schedWeight w p.1 * chance q (gates p.1) p.2 b *
        labelState q (endLab (gates p.1) p.2 (SLab.init b)) x :=
    Finset.sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  exact h1.trans (h2.trans (h3.symm.trans h4))

/-- The averaged density after both parts. -/
theorem meanAct_add_point (hq : 1 < q) (w : Edge n → ℝ) (t₀ t₁ : ℕ) (a x : Config n) :
    meanAct q w (t₀ + t₁) (pointDensity q a) x =
      ∑ b, meanLaw q w t₀ a b * ∑ p : Hist n t₁, schedWeight w p.1 * chance q (gates p.1) p.2 b *
        labelState q (endLab (gates p.1) p.2 (SLab.init b)) x := by
  have h1 : meanOp q w t₀ (pointDensity q a) = ∑ b, meanLaw q w t₀ a b • pointDensity q b :=
    eq_sum_pointDensity hq (meanOp q w t₀ (pointDensity q a))
  have h2 : meanOp q w t₁ (meanOp q w t₀ (pointDensity q a)) =
      ∑ b, meanLaw q w t₀ a b • meanOp q w t₁ (pointDensity q b) := by
    have h3 : meanOp q w t₁ (∑ b, meanLaw q w t₀ a b • pointDensity q b) =
        ∑ b, meanOp q w t₁ (meanLaw q w t₀ a b • pointDensity q b) :=
      map_sum (meanOp q w t₁) (fun b => meanLaw q w t₀ a b • pointDensity q b) Finset.univ
    refine (congrArg (meanOp q w t₁) h1).trans (h3.trans ?_)
    exact Finset.sum_congr rfl fun b _ => map_smul (meanOp q w t₁) (meanLaw q w t₀ a b) (pointDensity q b)
  calc meanAct q w (t₀ + t₁) (pointDensity q a) x
      = meanOp q w (t₀ + t₁) (pointDensity q a) x := schedSum_act q w (t₀ + t₁) x (pointDensity q a)
    _ = meanOp q w t₁ (meanOp q w t₀ (pointDensity q a)) x := congrFun (meanOp_add q w t₀ t₁ (pointDensity q a)) x
    _ = (∑ b, meanLaw q w t₀ a b • meanOp q w t₁ (pointDensity q b)) x := congrFun h2 x
    _ = ∑ b, (meanLaw q w t₀ a b • meanOp q w t₁ (pointDensity q b)) x := Finset.sum_apply _ _ _
    _ = ∑ b, meanLaw q w t₀ a b * ∑ p : Hist n t₁, schedWeight w p.1 * chance q (gates p.1) p.2 b *
          labelState q (endLab (gates p.1) p.2 (SLab.init b)) x :=
        Finset.sum_congr rfl fun b _ => congrArg (fun z : ℝ => meanLaw q w t₀ a b * z) (meanOp_point hq w t₁ b x)

/-! ## Many sites in small blocks -/

/-- If sites in different small blocks are rare, then many sites in small blocks are rare. The labels `l` are random
with the weights `v`. -/
theorem rare_of_apart {Ψ : Type*} [Fintype Ψ] {v : Ψ → ℝ} (hv : ∀ p, 0 ≤ v p) (l : Ψ → Fin n → Fin n) (C : ℕ)
    {X K δ : ℝ} (hK : 0 ≤ K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X * δ ^ C)
    (h : ∀ Z' : Finset (Fin n), X ^ Z'.card *
      ∑ p, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p ≤ K) (Z : Finset (Fin n)) :
    ∑ p, indic (∀ z ∈ Z, SmallAt C (l p) z) * v p ≤ 2 ^ Z.card * (K * δ ^ Z.card) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = Z.powerset.filter fun Z' => Z.card ≤ C * Z'.card := ⟨_, rfl⟩
  have h1 : ∀ p, indic (∀ z ∈ Z, SmallAt C (l p) z) * v p ≤
      ∑ Z' ∈ F, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p := by
    intro p
    have hnn : ∀ Z' ∈ F, 0 ≤ indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p :=
      fun Z' _ => mul_nonneg (indic_nonneg _) (hv p)
    by_cases hs : ∀ z ∈ Z, SmallAt C (l p) z
    · obtain ⟨Z', hZ', hinj, hcard⟩ := exists_reps hs
      have hmem : Z' ∈ F := by
        rw [hF]
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hZ', hcard⟩
      have hap : SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n)) :=
        ⟨fun a a' haa => hinj a a.2 a' a'.2 fun h2 => haa (Subtype.ext h2), fun a => hs a (hZ' a.2)⟩
      have h2 := Finset.single_le_sum (f := fun Z' : Finset (Fin n) =>
        indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p) hnn hmem
      refine le_trans (le_of_eq ?_) h2
      show indic (∀ z ∈ Z, SmallAt C (l p) z) * v p =
        indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p
      rw [indic_of hs, indic_of hap]
    · rw [indic_of_not hs, zero_mul]
      exact Finset.sum_nonneg hnn
  have h2 : ∀ Z' ∈ F, ∑ p, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p ≤
      K * δ ^ Z.card := by
    intro Z' hZ'
    rw [hF] at hZ'
    have hcard := (Finset.mem_filter.1 hZ').2
    have h3 := h Z'
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ p, indic (SmallApart C (l p) (fun i : {i // i ∈ Z'} => (i : Fin n))) * v p :=
      ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (indic_nonneg _) (hv p)
    rw [← hS] at h3 ⊢
    have h4 : 1 ≤ (X * δ ^ C) ^ Z'.card := one_le_pow₀ hX
    calc S ≤ S * (X * δ ^ C) ^ Z'.card := le_mul_of_one_le_right hS0 h4
      _ = X ^ Z'.card * S * δ ^ (C * Z'.card) := by
          rw [mul_pow X (δ ^ C), ← pow_mul δ]
          ring
      _ ≤ K * δ ^ (C * Z'.card) := mul_le_mul_of_nonneg_right h3 (pow_nonneg hδ0.le _)
      _ ≤ K * δ ^ Z.card := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0.le hδ1 hcard) hK
  have hFcard : F.card ≤ 2 ^ Z.card := by
    rw [hF]
    exact (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_powerset Z))
  have hFcard' : (F.card : ℝ) ≤ 2 ^ Z.card := by exact_mod_cast hFcard
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul F _ (K * δ ^ Z.card) h2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hFcard' (mul_nonneg hK (pow_nonneg hδ0.le _))

/-! ## The mixture -/

private theorem sum_three {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (F : A → B → D → ℝ) :
    ∑ p : A × B × D, F p.1 p.2.1 p.2.2 = ∑ a, ∑ b, ∑ d, F a b d := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]

/-- A mixture of label states, over start labels `b` with weights `E b` and events `p` with weights `u p b`, in which
the blocks depend on `p` only: if many sites in small blocks are rare, the small blocks can be split into rare single
sites. -/
theorem looseRare_of_mixture (hq : 1 < q) (hn : 2 ≤ n) {c C : ℕ} (hC : 2 ≤ C) (hcC : c ≤ C) {η : ℝ} {Ψ : Type}
    [Fintype Ψ] (l : Ψ → Fin n → Fin n) {E : Config n → ℝ} {u : Ψ → Config n → ℝ} {X : Ψ → Config n → SLab n}
    (hl : ∀ p b, (X p b).l = l p) (hE : ∀ b, 0 ≤ E b) (hu : ∀ p b, 0 ≤ u p b) {f : Config n → ℝ}
    (hone : ∑ b, E b * ∑ p, u p b = 1) (hf : ∀ x, f x = ∑ b, E b * ∑ p, u p b * labelState q (X p b) x)
    (H : ∀ Z : Finset (Fin n), ∑ p, indic (∀ z ∈ Z, SmallAt C (l p) z) * ∑ b, E b * u p b ≤ η ^ Z.card) :
    LooseRare q c η f := by
  choose w P ζ hw0 hw1 hstate hparts hsmall using
    fun (b : Config n) (p : Ψ) => dissolve hq hn hC (X p b)
  refine ⟨Config n × Ψ × Config n, inferInstance, fun r => E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2),
    fun r => P r.1 r.2.1, fun r => ζ r.1 r.2.1 r.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact mul_nonneg (hE r.1) (mul_nonneg (hu r.2.1 r.1) (hw0 _ _ _))
  · -- total weight
    refine (sum_three fun (b : Config n) (p : Ψ) (τ : Config n) => E b * (u p b * w b p τ)).trans ?_
    have h1 : ∀ b, ∑ p, ∑ τ, E b * (u p b * w b p τ) = E b * ∑ p, u p b := by
      intro b
      have h2 : ∀ p, ∑ τ, E b * (u p b * w b p τ) = E b * u p b := by
        intro p
        rw [← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
      rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun b _ => h1 b]
    exact hone
  · -- the density
    intro x
    refine Eq.symm ((sum_three fun (b : Config n) (p : Ψ) (τ : Config n) =>
      E b * (u p b * w b p τ) * unitState q (P b p) (ζ b p τ) x).trans ?_)
    rw [hf x]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hstate b p x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  · intro r R hR
    rcases hparts r.1 r.2.1 R hR with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hcC.trans h))
    · exact Or.inr (Or.inr h)
  · -- single sites
    intro Z
    rw [Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum (g := fun r : Config n × Ψ × Config n =>
      indic (∀ z ∈ Z, SmallAt C (l r.2.1) z) * (E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2))) fun r _ => ?_) ?_
    · have h0 : 0 ≤ E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2) :=
        mul_nonneg (hE r.1) (mul_nonneg (hu r.2.1 r.1) (hw0 _ _ _))
      by_cases hz : ∀ z ∈ Z, {z} ∈ (P r.1 r.2.1).parts
      · have h2 : ∀ z ∈ Z, SmallAt C (l r.2.1) z := by
          intro z hzZ
          have h3 := hsmall r.1 r.2.1 z (hz z hzZ)
          rw [hl] at h3
          exact h3
        refine le_trans (le_of_eq (ite_eq_left hz)) (le_of_eq ?_)
        show E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2) =
          indic (∀ z ∈ Z, SmallAt C (l r.2.1) z) * (E r.1 * (u r.2.1 r.1 * w r.1 r.2.1 r.2.2))
        rw [indic_of h2, one_mul]
      · exact le_trans (le_of_eq (ite_eq_right hz)) (mul_nonneg (indic_nonneg _) h0)
    refine le_trans (le_of_eq ?_) (H Z)
    refine (sum_three fun (b : Config n) (p : Ψ) (τ : Config n) =>
      indic (∀ z ∈ Z, SmallAt C (l p) z) * (E b * (u p b * w b p τ))).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h4 : ∀ b, ∑ τ, indic (∀ z ∈ Z, SmallAt C (l p) z) * (E b * (u p b * w b p τ)) =
        indic (∀ z ∈ Z, SmallAt C (l p) z) * (E b * u p b) := by
      intro b
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hw1, mul_one]
    rw [Finset.sum_congr rfl fun b _ => h4 b, ← Finset.mul_sum]

/-! ## Rates -/

/-- `exp (y t) ^ m (1 - y m) ^ t ≤ 1`. -/
theorem exp_pow_mul_le {y : ℝ} (m t : ℕ) (h : 0 ≤ 1 - y * (m : ℝ)) :
    Real.exp (y * (t : ℝ)) ^ m * (1 - y * (m : ℝ)) ^ t ≤ 1 := by
  have h1 : (1 - y * (m : ℝ)) ^ t ≤ Real.exp (-(y * (m : ℝ))) ^ t :=
    pow_le_pow_left₀ h (Real.one_sub_le_exp_neg (y * (m : ℝ))) t
  have h2 : Real.exp (y * (t : ℝ)) ^ m * Real.exp (-(y * (m : ℝ))) ^ t = 1 := by
    have h3 : (m : ℝ) * (y * (t : ℝ)) + (t : ℝ) * (-(y * (m : ℝ))) = 0 := by ring
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, h3, Real.exp_zero]
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (Real.exp_pos _).le m)).trans (le_of_eq h2)

theorem inv_le_exp {s z : ℝ} (h : s⁻¹ ≤ z) : s⁻¹ ≤ Real.exp z := by
  linarith [Real.add_one_le_exp z]

/-- `(1 - x) ^ t ≤ s` as soon as `x t ≥ 1/s`. -/
theorem one_sub_pow_le {x s : ℝ} (hx : x ≤ 1) (hs : 0 < s) (t : ℕ) (h : s⁻¹ ≤ x * (t : ℝ)) : (1 - x) ^ t ≤ s := by
  have h1 : (1 - x) ^ t ≤ Real.exp (-x) ^ t := pow_le_pow_left₀ (sub_nonneg.2 hx) (Real.one_sub_le_exp_neg x) t
  have h2 : Real.exp (-x) ^ t = (Real.exp (x * (t : ℝ)))⁻¹ := by
    have h3 : (t : ℝ) * (-x) = -(x * (t : ℝ)) := by ring
    rw [← Real.exp_nat_mul, h3, Real.exp_neg]
  have h4 : (Real.exp (x * (t : ℝ)))⁻¹ ≤ s⁻¹⁻¹ := inv_anti₀ (inv_pos.2 hs) (inv_le_exp h)
  rw [inv_inv] at h4
  exact h1.trans ((le_of_eq h2).trans h4)

/-- `t ≥ K E` steps of rate `lam = 1/E` each. -/
theorem rate_le {E lam K a t : ℝ} (hl : 0 ≤ lam) (hlE : lam * E = 1) (ha : 0 ≤ a) (ht : K * E ≤ t) :
    K * a ≤ lam * a * t := by
  calc K * a = lam * E * (K * a) := by rw [hlE, one_mul]
    _ = lam * a * (K * E) := by ring
    _ ≤ lam * a * t := mul_le_mul_of_nonneg_left ht (mul_nonneg hl ha)

/-- A random edge of a connected graph with `E` edges leaves a set that is neither empty nor full with probability at
least `1/E`. -/
theorem cut_ge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) (A : Finset (Fin n)) (h0 : A ≠ ∅)
    (h1 : A ≠ univ) : ((reE G : ℕ) : ℝ)⁻¹ ≤ cutW (reW G) A := by
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 h0
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra h
    push Not at h
    exact h1 (Finset.eq_univ_iff_forall.2 h)
  have h2 : (1 : ℝ) ≤ ((SetChain.bd G A).card : ℝ) := by exact_mod_cast SetChain.one_le_card_bd G hG hx hy
  have h3 : (0 : ℝ) ≤ ((reE G : ℕ) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have h4 : cutW (reW G) A = ((SetChain.bd G A).card : ℝ) / ((reE G : ℕ) : ℝ) := cutW_reW G A
  rw [h4, div_eq_mul_inv]
  calc ((reE G : ℕ) : ℝ)⁻¹ = 1 * ((reE G : ℕ) : ℝ)⁻¹ := (one_mul _).symm
    _ ≤ ((SetChain.bd G A).card : ℝ) * ((reE G : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h2 h3

/-! ## Any law of the edges -/

/-- The probability that the sites of `Z'` lie in different small blocks, with the rate `exp ((1 - κ) lam t/4)` for each
site. -/
theorem apart_mean (hq : 1 < q) (hn : 2 ≤ n) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ}
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {ε κ K : ℝ} (hε : 0 ≤ ε)
    (hκ : growRate q * (1 + ε) ^ 2 ≤ κ) (hκ1 : κ ≤ 1) (hK : 0 ≤ K) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} (hΛ : Good q ε K Λ)
    (C t : ℕ) (Z' : Finset (Fin n)) :
    (Real.exp ((1 - κ) * lam / 4 * (t : ℝ)) * shrink q ^ C) ^ Z'.card * schedSum w t (fun W =>
      ∑ ω : Outs W, indic (SmallApart C (endLabels W ω id) (fun i : {i // i ∈ Z'} => (i : Fin n))) *
        Λ (chance q W ω)) ≤ K := by
  have hz : Function.Injective (fun i : {i // i ∈ Z'} => (i : Fin n)) := fun _ _ h => Subtype.ext h
  have h1 := tracked_mean hq hn hw0 hw1 hcut hε hκ hκ1 hK hΛ hz C t
  have h2 := lam_card_le hw0 hw1 hn hcut hz
  rw [Fintype.card_coe] at h1 h2
  obtain ⟨S, hS⟩ : ∃ S, S = schedSum w t (fun W =>
      ∑ ω : Outs W, indic (SmallApart C (endLabels W ω id) (fun i : {i // i ∈ Z'} => (i : Fin n))) *
        Λ (chance q W ω)) := ⟨_, rfl⟩
  rw [← hS] at h1 ⊢
  have hκ0 : 0 ≤ κ := (mul_nonneg (growRate_pos hq).le (sq_nonneg (1 + ε))).trans hκ
  have e1 : (1 - κ) * (lam * (Z'.card : ℝ) / 2) / 2 = (1 - κ) * lam / 4 * (Z'.card : ℝ) := by ring
  have h3 : 0 ≤ 1 - (1 - κ) * lam / 4 * (Z'.card : ℝ) := by
    have h4 : (1 - κ) * (lam * (Z'.card : ℝ)) ≤ (1 - κ) * 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : (1 - κ) * lam / 4 * (Z'.card : ℝ) = (1 - κ) * (lam * (Z'.card : ℝ)) / 4 := by ring
    rw [h5]
    linarith
  rw [e1] at h1
  have h6 := exp_pow_mul_le Z'.card t h3
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp ((1 - κ) * lam / 4 * (t : ℝ)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact (Real.exp_pos _).le
  rw [← hB] at h6 ⊢
  calc (B * shrink q ^ C) ^ Z'.card * S = B ^ Z'.card * ((shrink q ^ C) ^ Z'.card * S) := by
        rw [mul_pow B (shrink q ^ C), mul_assoc]
    _ ≤ B ^ Z'.card * (K * (1 - (1 - κ) * lam / 4 * (Z'.card : ℝ)) ^ t) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hB0 _)
    _ = K * (B ^ Z'.card * (1 - (1 - κ) * lam / 4 * (Z'.card : ℝ)) ^ t) := mul_left_comm _ _ _
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left h6 hK
    _ = K := mul_one K

/-- **Small blocks are rare** after `t₀ + t₁` independent edges of any law `w` that leaves every set with probability at
least `lam`. -/
theorem looseRare_mean (hq : 1 < q) (hn : 2 ≤ n) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {ε κ δ η : ℝ} (hε : 0 ≤ ε)
    (hκ : growRate q * (1 + ε) ^ 2 ≤ κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδη : δ * (2 * (1 + signCost q)) ≤ η) {c C : ℕ} (hC : 2 ≤ C) (hcC : c ≤ C) {t₀ t₁ : ℕ}
    (h0 : signCost q * (1 - lam * pPrime q / 4) ^ t₀ ≤ ε)
    (h1 : 1 ≤ Real.exp ((1 - κ) * lam / 4 * (t₁ : ℝ)) * shrink q ^ C * δ ^ C) (a : Config n) :
    LooseRare q c η (meanAct q w (t₀ + t₁) (pointDensity q a)) := by
  have hr := signCost_pos hq
  have hK : 0 ≤ 1 + signCost q := by linarith
  have hK0 : 0 ≤ 2 * (1 + signCost q) := by linarith
  have hgood := good_mean hq hw0 hw1 hl0 hl1 hcut a h0
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ meanOp q w t₀ := ⟨_, rfl⟩
  rw [← hΛ] at hgood
  have hsum : ∀ f : Config n → ℝ, ∑ b, meanLaw q w t₀ a b * f b = Λ f := by
    intro f
    rw [hΛ]
    exact sum_meanLaw_mul hq w t₀ a f
  have hΛ1 : Λ (fun _ => 1) = 1 := by
    rw [hΛ]
    show meanOp q w t₀ (fun _ => 1) a = 1
    rw [meanOp_one hq hw1]
  have hpos : ∀ p : Hist n t₁, 0 ≤ schedWeight w p.1 * Λ (chance q (gates p.1) p.2) := fun p =>
    mul_nonneg (weight_nonneg hw0 p.1) (hgood.nonneg _ (chance_nonneg hq (gates p.1) p.2))
  refine looseRare_of_mixture hq hn hC hcC (fun p : Hist n t₁ => endLabels (gates p.1) p.2 id)
    (E := meanLaw q w t₀ a) (u := fun p b => schedWeight w p.1 * chance q (gates p.1) p.2 b)
    (X := fun p b => endLab (gates p.1) p.2 (SLab.init b)) (fun p b => endLab_l (gates p.1) p.2 (SLab.init b))
    (meanLaw_nonneg hq hw0 t₀ a)
    (fun p b => mul_nonneg (weight_nonneg hw0 p.1) (chance_nonneg hq (gates p.1) p.2 b)) ?_
    (meanAct_add_point hq w t₀ t₁ a) fun Z => ?_
  · -- total weight
    have h2 : ∀ b, meanLaw q w t₀ a b * ∑ p : Hist n t₁, schedWeight w p.1 * chance q (gates p.1) p.2 b =
        meanLaw q w t₀ a b * 1 := fun b =>
      congrArg (fun z : ℝ => meanLaw q w t₀ a b * z) (sum_hist_chance hq hw1 t₁ b)
    exact (Finset.sum_congr rfl fun b _ => h2 b).trans ((hsum fun _ => 1).trans hΛ1)
  · -- many sites in small blocks
    have h2 : ∀ p : Hist n t₁, ∑ b, meanLaw q w t₀ a b * (schedWeight w p.1 * chance q (gates p.1) p.2 b) =
        schedWeight w p.1 * Λ (chance q (gates p.1) p.2) := by
      intro p
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _
    have h3 : ∑ p : Hist n t₁, indic (∀ z ∈ Z, SmallAt C (endLabels (gates p.1) p.2 id) z) *
        ∑ b, meanLaw q w t₀ a b * (schedWeight w p.1 * chance q (gates p.1) p.2 b) =
        ∑ p : Hist n t₁, indic (∀ z ∈ Z, SmallAt C (endLabels (gates p.1) p.2 id) z) *
          (schedWeight w p.1 * Λ (chance q (gates p.1) p.2)) :=
      Finset.sum_congr rfl fun p _ =>
        congrArg (fun r : ℝ => indic (∀ z ∈ Z, SmallAt C (endLabels (gates p.1) p.2 id) z) * r) (h2 p)
    refine (le_of_eq h3).trans ?_
    rcases Finset.eq_empty_or_nonempty Z with hZ | hZ
    · -- no condition: the total probability
      have h4 : ∀ p : Hist n t₁, indic (∀ z ∈ Z, SmallAt C (endLabels (gates p.1) p.2 id) z) *
          (schedWeight w p.1 * Λ (chance q (gates p.1) p.2)) =
          schedWeight w p.1 * Λ (chance q (gates p.1) p.2) := by
        intro p
        have h5 : ∀ z ∈ Z, SmallAt C (endLabels (gates p.1) p.2 id) z := by
          intro z hz
          rw [hZ] at hz
          exact absurd hz (Finset.notMem_empty z)
        rw [indic_of h5, one_mul]
      have h6 : ∀ W : List (Gate n), ∑ ω : Outs W, Λ (chance q W ω) = 1 := by
        intro W
        have h7 : ∑ ω : Outs W, chance q W ω = fun _ : Config n => (1 : ℝ) := by
          funext b'
          rw [Finset.sum_apply]
          exact sum_chance hq W b'
        rw [← map_sum, h7]
        exact hΛ1
      have h8 : ∑ p : Hist n t₁, schedWeight w p.1 * Λ (chance q (gates p.1) p.2) = 1 :=
        (sum_hist w t₁ fun W ω => Λ (chance q W ω)).trans
          ((schedSum_congr w t₁ h6).trans (schedSum_const hw1 1 t₁))
      refine le_of_eq ?_
      rw [Finset.sum_congr rfl fun p _ => h4 p, h8, hZ, Finset.card_empty, pow_zero]
    · have hm : Z.card ≠ 0 := (Finset.card_pos.2 hZ).ne'
      have h4 : ∀ Z' : Finset (Fin n), (Real.exp ((1 - κ) * lam / 4 * (t₁ : ℝ)) * shrink q ^ C) ^ Z'.card *
          ∑ p : Hist n t₁, indic (SmallApart C (endLabels (gates p.1) p.2 id)
            (fun i : {i // i ∈ Z'} => (i : Fin n))) * (schedWeight w p.1 * Λ (chance q (gates p.1) p.2)) ≤
          1 + signCost q := by
        intro Z'
        have h6 : ∀ p : Hist n t₁, indic (SmallApart C (endLabels (gates p.1) p.2 id)
            (fun i : {i // i ∈ Z'} => (i : Fin n))) * (schedWeight w p.1 * Λ (chance q (gates p.1) p.2)) =
            schedWeight w p.1 * (indic (SmallApart C (endLabels (gates p.1) p.2 id)
              (fun i : {i // i ∈ Z'} => (i : Fin n))) * Λ (chance q (gates p.1) p.2)) :=
          fun p => mul_left_comm _ _ _
        have h5 : ∑ p : Hist n t₁, indic (SmallApart C (endLabels (gates p.1) p.2 id)
            (fun i : {i // i ∈ Z'} => (i : Fin n))) * (schedWeight w p.1 * Λ (chance q (gates p.1) p.2)) =
            schedSum w t₁ (fun W => ∑ ω : Outs W, indic (SmallApart C (endLabels W ω id)
              (fun i : {i // i ∈ Z'} => (i : Fin n))) * Λ (chance q W ω)) :=
          (Finset.sum_congr rfl fun p _ => h6 p).trans
            (sum_hist w t₁ fun W ω => indic (SmallApart C (endLabels W ω id)
              (fun i : {i // i ∈ Z'} => (i : Fin n))) * Λ (chance q W ω))
        rw [h5]
        exact apart_mean hq hn hw0 hw1 hcut hε hκ hκ1 hK hgood C t₁ Z'
      refine (rare_of_apart hpos (fun p : Hist n t₁ => endLabels (gates p.1) p.2 id) C hK hδ0 hδ1 h1 h4 Z).trans ?_
      have h5 : 1 + signCost q ≤ (1 + signCost q) ^ Z.card := le_self_pow₀ (by linarith) hm
      calc 2 ^ Z.card * ((1 + signCost q) * δ ^ Z.card)
          ≤ 2 ^ Z.card * ((1 + signCost q) ^ Z.card * δ ^ Z.card) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (pow_nonneg hδ0.le _)) (pow_nonneg zero_le_two _)
        _ = (δ * (2 * (1 + signCost q))) ^ Z.card := by
            rw [mul_pow δ, mul_pow (2 : ℝ)]
            ring
        _ ≤ η ^ Z.card := pow_le_pow_left₀ (mul_nonneg hδ0.le hK0) hδη _

/-- A small `ε`, for which every edge that leaves a tracked set still gives a factor `κ < 1`. -/
theorem exists_eps (hq : 1 < q) : ∃ ε κ : ℝ, 0 < ε ∧ growRate q * (1 + ε) ^ 2 ≤ κ ∧ κ < 1 := by
  have hg0 := growRate_pos hq
  have hg1 := growRate_lt_one hq
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (1 - growRate q) / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hεdef]
    exact div_pos (by linarith) four_pos
  refine ⟨ε, growRate q * (1 + ε) ^ 2, hε0, le_refl _, ?_⟩
  have h1 : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε0.le
  have h2 : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by
    have h3 : (1 + ε) ^ 2 = 1 + 2 * ε + ε * ε := by ring
    linarith
  have h4 : growRate q * (1 + ε) ^ 2 ≤ growRate q * (1 + 3 * ε) := mul_le_mul_of_nonneg_left h2 hg0.le
  have h5 : growRate q * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hg1.le hε0.le
  have h6 : growRate q * (1 + 3 * ε) = growRate q + 3 * (growRate q * ε) := by ring
  linarith

end LooseMean

/-- **Small blocks are rare after order `E` random edges** (Theorem C (ii) of `r4_labels.md`). -/
theorem looseRare_randomEdges {q : ℝ} (hq : 2 ≤ q) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n T : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], 2 ≤ n → G.Connected →
      C * reE G ≤ T → ∀ a : Config n, LooseRare q c η (meanAct q (reW G) T (pointDensity q a)) := by
  have hq1 : 1 < q := by linarith
  have hr := signCost_pos hq1
  have hm0 := pPrime_pos hq1
  have hm1 := pPrime_le_one hq1
  have hK0 : 0 < 2 * (1 + signCost q) := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min 1 (η / (2 * (1 + signCost q))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact lt_min one_pos (div_pos hη hK0)
  have hδ1 : δ ≤ 1 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδη : δ * (2 * (1 + signCost q)) ≤ η := by
    have h1 : δ ≤ η / (2 * (1 + signCost q)) := by
      rw [hδdef]
      exact min_le_right _ _
    exact (le_div_iff₀ hK0).1 h1
  obtain ⟨ε, κ, hε, hκ, hκ1⟩ := LooseMean.exists_eps hq1
  -- the constant for the first part
  have hs0 : 0 < ε / signCost q := div_pos hε hr
  have ha0 : 0 < pPrime q / 4 := div_pos hm0 four_pos
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (ε / signCost q)⁻¹ / (pPrime q / 4) := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by
    rw [hK₀]
    exact div_nonneg (inv_nonneg.2 hs0.le) ha0.le
  have hK₀1 : K₀ * (pPrime q / 4) = (ε / signCost q)⁻¹ := by
    rw [hK₀]
    exact div_mul_cancel₀ _ ha0.ne'
  -- the constant for the second part
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = shrink q ^ (c + 2) * δ ^ (c + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    exact mul_pos (pow_pos (shrink_pos hq1) _) (pow_pos hδ0 _)
  have hb0 : 0 < (1 - κ) / 4 := div_pos (by linarith) four_pos
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = S⁻¹ / ((1 - κ) / 4) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact div_nonneg (inv_nonneg.2 hS0.le) hb0.le
  have hK₁1 : K₁ * ((1 - κ) / 4) = S⁻¹ := by
    rw [hK₁]
    exact div_mul_cancel₀ _ hb0.ne'
  refine ⟨K₀ + K₁ + 1, by linarith, ?_⟩
  intro n T G inst hn hG hT a
  have hEpos : 0 < reE G := reE_pos hn hG
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((reE G : ℕ) : ℝ) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact_mod_cast hEpos
  have hE0 : 0 < E := by linarith
  have hT' : (K₀ + K₁ + 1) * E ≤ (T : ℝ) := by
    rw [hE]
    exact hT
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = E⁻¹ := ⟨_, rfl⟩
  have hl0 : 0 ≤ lam := by
    rw [hlam]
    exact inv_nonneg.2 hE0.le
  have hl1 : lam ≤ 1 := by
    rw [hlam]
    exact inv_le_one_of_one_le₀ hE1
  have hlE : lam * E = 1 := by
    rw [hlam]
    exact inv_mul_cancel₀ hE0.ne'
  have hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW (reW G) A := by
    intro A h0 h1
    rw [hlam, hE]
    exact LooseMean.cut_ge G hG A h0 h1
  -- the two numbers of edges
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, t₀ = ⌈K₀ * E⌉₊ := ⟨_, rfl⟩
  have h1 : K₀ * E ≤ (t₀ : ℝ) := by
    rw [ht₀]
    exact Nat.le_ceil _
  have h2 : (t₀ : ℝ) < K₀ * E + 1 := by
    rw [ht₀]
    exact Nat.ceil_lt_add_one (mul_nonneg hK₀0 hE0.le)
  have h3 : 0 ≤ K₁ * E := mul_nonneg hK₁0 hE0.le
  have h4 : (K₀ + K₁ + 1) * E = K₀ * E + K₁ * E + E := by ring
  have h5 : t₀ ≤ T := by
    have h6 : (t₀ : ℝ) ≤ (T : ℝ) := by linarith
    exact_mod_cast h6
  obtain ⟨t₁, ht₁⟩ := Nat.exists_eq_add_of_le h5
  have h7 : K₁ * E ≤ (t₁ : ℝ) := by
    have h8 : (T : ℝ) = (t₀ : ℝ) + (t₁ : ℝ) := by
      rw [ht₁]
      exact Nat.cast_add t₀ t₁
    linarith
  rw [ht₁]
  refine LooseMean.looseRare_mean hq1 hn (reW_nonneg G) (sum_reW hEpos) hl0 hl1 hcut hε.le hκ hκ1.le hδ0 hδ1 hδη
    (C := c + 2) (Nat.le_add_left 2 c) (Nat.le_add_right c 2) ?_ ?_ a
  · -- the labels have almost forgotten the start
    have k1 : (ε / signCost q)⁻¹ ≤ lam * pPrime q / 4 * (t₀ : ℝ) := by
      have k2 := LooseMean.rate_le hl0 hlE ha0.le h1
      rw [hK₀1] at k2
      refine k2.trans (le_of_eq ?_)
      ring
    have k3 : lam * pPrime q / 4 ≤ 1 := by
      have k4 : lam * pPrime q ≤ 1 * 1 := mul_le_mul hl1 hm1 hm0.le zero_le_one
      linarith
    have k5 := mul_le_mul_of_nonneg_left (LooseMean.one_sub_pow_le k3 hs0 t₀ k1) hr.le
    refine k5.trans (le_of_eq ?_)
    exact (mul_comm _ _).trans (div_mul_cancel₀ ε hr.ne')
  · -- the tracked sets have grown
    have k1 : S⁻¹ ≤ (1 - κ) * lam / 4 * (t₁ : ℝ) := by
      have k2 := LooseMean.rate_le hl0 hlE hb0.le h7
      rw [hK₁1] at k2
      refine k2.trans (le_of_eq ?_)
      ring
    rw [mul_assoc, ← hS]
    calc (1 : ℝ) = S⁻¹ * S := (inv_mul_cancel₀ hS0.ne').symm
      _ ≤ Real.exp ((1 - κ) * lam / 4 * (t₁ : ℝ)) * S := mul_le_mul_of_nonneg_right (LooseMean.inv_le_exp k1) hS0.le

end BlockEquilibration.Collision

end
