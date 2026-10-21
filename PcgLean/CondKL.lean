import PcgLean.RingDefs

/-!
# Conditional relative entropy on finite spaces (infrastructure for Lemma 4.1 / Prop 4.2)

`condKL μ Y F ρ = Σ_a μ(F=a) · D( μ(Y=1 | F=a) ‖ ρ(a) )`, i.e. `E_μ D(μ(Y|F) ‖ Bern(ρ(F)))`.
Terms with `μ(F=a) = 0` vanish (weight 0; Lean's `x/0 = 0`).
-/

open Real Set

noncomputable section

namespace PCG

set_option linter.unusedSectionVars false

variable {Ω Ω' α γ : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
  [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- Conditional relative entropy `E_μ D(μ(Y|F) ‖ Bern(ρ(F)))`. -/
def condKL (μ : Ω → ℝ) (Y : Ω → Bool) (F : Ω → α) (ρ : α → ℝ) : ℝ :=
  ∑ a, push F μ a * klb (push (fun ω => (F ω, Y ω)) μ (a, true) / push F μ a) (ρ a)

/-- Prefix map `x ↦ x_{<j}`. -/
def pre {n : ℕ} (j : Fin n) (x : Fin n → Bool) : Fin j.val → Bool :=
  fun i => x ⟨i.val, by omega⟩

/-- Splitting the mass of `F = a` according to the value of `Y`. -/
lemma push_pair_sum (F : Ω → α) (Y : Ω → Bool) (μ : Ω → ℝ) (a : α) :
    push F μ a = push (fun ω => (F ω, Y ω)) μ (a, true)
      + push (fun ω => (F ω, Y ω)) μ (a, false) := by
  unfold push
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  cases h : Y ω <;> simp [h]

lemma push_pair_le {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → α) (Y : Ω → Bool) (a : α) :
    push (fun ω => (F ω, Y ω)) μ (a, true) ≤ push F μ a := by
  rw [push_pair_sum F Y μ a]
  have := (isLaw_push (fun ω => (F ω, Y ω)) hμ).1 (a, false)
  linarith

lemma condKL_nonneg {μ : Ω → ℝ} (hμ : IsLaw μ) (Y : Ω → Bool) (F : Ω → α) {ρ : α → ℝ}
    (hρ : ∀ a, ρ a ∈ Ioo (0:ℝ) 1) : 0 ≤ condKL μ Y F ρ := by
  unfold condKL
  refine Finset.sum_nonneg fun a _ => ?_
  have hm := (isLaw_push F hμ).1 a
  have hp := (isLaw_push (fun ω => (F ω, Y ω)) hμ).1 (a, true)
  have hle := push_pair_le hμ F Y a
  refine mul_nonneg hm (klb_nonneg ⟨div_nonneg hp hm, ?_⟩ (hρ a))
  rcases hm.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [div_le_one h]; exact hle

/-- The pointwise identity behind the chain rule. -/
lemma ck_chain_pt {pt pf rF c : ℝ} (hpt : 0 ≤ pt) (hpf : 0 ≤ pf) (hrF : 0 < rF)
    (hc : 0 < c) (hc1 : 0 < 1 - c) :
    pt * log (pt / (rF * c)) + pf * log (pf / (rF * (1 - c)))
      = (pt + pf) * log ((pt + pf) / rF) + (pt + pf) * klb (pt / (pt + pf)) c := by
  rcases (add_nonneg hpt hpf).eq_or_lt with h | hm
  · have h1 : pt = 0 := by linarith
    have h2 : pf = 0 := by linarith
    subst h1; subst h2; simp
  · have A : pt * log (pt / (rF * c)) = pt * (log pt - log rF - log c) := by
      rw [Rqc.mul_log_div_eq (by positivity), Real.log_mul hrF.ne' hc.ne']; ring
    have B : pf * log (pf / (rF * (1 - c))) = pf * (log pf - log rF - log (1 - c)) := by
      rw [Rqc.mul_log_div_eq (by positivity), Real.log_mul hrF.ne' hc1.ne']; ring
    have D : (pt + pf) * log ((pt + pf) / rF) = (pt + pf) * (log (pt + pf) - log rF) :=
      Rqc.mul_log_div_eq hrF.ne'
    have h1 : 1 - pt / (pt + pf) = pf / (pt + pf) := by field_simp; ring
    have hm1 : (pt + pf) * (pt / (pt + pf)) = pt := by field_simp
    have hm2 : (pt + pf) * (pf / (pt + pf)) = pf := by field_simp
    have C : (pt + pf) * klb (pt / (pt + pf)) c
        = pt * (log pt - log (pt + pf) - log c) + pf * (log pf - log (pt + pf) - log (1 - c)) := by
      unfold klb
      rw [h1]
      have e : (pt + pf) * (pt / (pt + pf) * log (pt / (pt + pf) / c)
            + pf / (pt + pf) * log (pf / (pt + pf) / (1 - c)))
          = pt * log (pt / (pt + pf) / c) + pf * log (pf / (pt + pf) / (1 - c)) := by
        calc _ = ((pt + pf) * (pt / (pt + pf))) * log (pt / (pt + pf) / c)
              + ((pt + pf) * (pf / (pt + pf))) * log (pf / (pt + pf) / (1 - c)) := by ring
          _ = _ := by rw [hm1, hm2]
      have f1 : pt * log (pt / (pt + pf) / c) = pt * (log (pt / (pt + pf)) - log c) := by
        rcases hpt.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · rw [Real.log_div (div_pos h0 hm).ne' hc.ne']
      have f2 : pf * log (pf / (pt + pf) / (1 - c)) = pf * (log (pf / (pt + pf)) - log (1 - c)) := by
        rcases hpf.eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · rw [Real.log_div (div_pos h0 hm).ne' hc1.ne']
      rw [e, f1, f2]
      have e1 : pt * log (pt / (pt + pf)) = pt * (log pt - log (pt + pf)) :=
        Rqc.mul_log_div_eq hm.ne'
      have e2 : pf * log (pf / (pt + pf)) = pf * (log pf - log (pt + pf)) :=
        Rqc.mul_log_div_eq hm.ne'
      linarith
    rw [A, B, D, C]; ring

/-- Chain rule, one step: KL of the law of `(F, Y)` against `r_F(a)·Bern(ρ a)(b)`. -/
lemma KL_chain_step {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → α) (Y : Ω → Bool)
    {rF : α → ℝ} (hrF : ∀ a, 0 < rF a) {ρ : α → ℝ} (hρ : ∀ a, ρ a ∈ Ioo (0:ℝ) 1) :
    KL (push (fun ω => (F ω, Y ω)) μ) (fun ab => rF ab.1 * bern (ρ ab.1) ab.2)
      = KL (push F μ) rF + condKL μ Y F ρ := by
  unfold KL condKL
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, push_pair_sum F Y μ a]
  have hpt := (isLaw_push (fun ω => (F ω, Y ω)) hμ).1 (a, true)
  have hpf := (isLaw_push (fun ω => (F ω, Y ω)) hμ).1 (a, false)
  have h := ck_chain_pt hpt hpf (hrF a) (hρ a).1 (by linarith [(hρ a).2])
  simp only [bern, ite_true, Bool.false_eq_true, ite_false]
  exact h

lemma ck_klb_expand {s r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    klb s r = s * log s + (1 - s) * log (1 - s) - s * log r - (1 - s) * log (1 - r) := by
  have h1 : (1 - r) ≠ 0 := by linarith [hr.2]
  unfold klb
  rw [Rqc.mul_log_div_eq hr.1.ne', Rqc.mul_log_div_eq h1]; ring

/-- Jensen inequality for `klb(·‖r)`. -/
lemma ck_jensen {ι : Type*} (t : Finset ι) (w s : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i)
    (hw1 : ∑ i ∈ t, w i = 1) (hs : ∀ i ∈ t, s i ∈ Icc (0:ℝ) 1) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) :
    klb (∑ i ∈ t, w i * s i) r ≤ ∑ i ∈ t, w i * klb (s i) r := by
  have h1 := convexOn_mul_log.map_sum_le hw hw1 (fun i hi => (hs i hi).1)
  have h2 := convexOn_mul_log.map_sum_le hw hw1
    (fun i hi => (show (0:ℝ) ≤ 1 - s i by linarith [(hs i hi).2]))
  simp only [smul_eq_mul] at h1 h2
  have hs1 : ∑ i ∈ t, w i * (1 - s i) = 1 - ∑ i ∈ t, w i * s i := by
    simp [mul_sub, Finset.sum_sub_distrib, hw1]
  have hexp : ∀ i, w i * klb (s i) r = w i * (s i * log (s i))
      + w i * ((1 - s i) * log (1 - s i)) - (w i * s i) * log r
      - (w i * (1 - s i)) * log (1 - r) := fun i => by rw [ck_klb_expand hr]; ring
  simp only [hexp]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, hs1]
  rw [hs1] at h2
  rw [ck_klb_expand hr]
  linarith

lemma push_push (F : Ω → α) (g : α → γ) (μ : Ω → ℝ) :
    push g (push F μ) = push (g ∘ F) μ := by
  funext y
  have h : ∀ m : α → ℝ, push g m y = ∑ x, m x * (if g x = y then 1 else 0) := fun m => by
    unfold push; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
  rw [h, sum_push_mul]
  unfold push
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp

section Inj

variable {α' : Type*} [Fintype α'] [DecidableEq α']

/-- Pushing forward along `e ∘ F` with `e` injective: mass at `e a` is the mass of `F = a`. -/
lemma push_inj_apply (F : Ω → α) (e : α → α') (he : Function.Injective e) (μ : Ω → ℝ) (a : α) :
    push (fun ω => e (F ω)) μ (e a) = push F μ a := by
  unfold push
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [he.eq_iff]

/-- Mass outside the range of `e` vanishes. -/
lemma push_inj_notrange (F : Ω → α) (e : α → α') (μ : Ω → ℝ) (b : α') (hb : b ∉ Set.range e) :
    push (fun ω => e (F ω)) μ b = 0 := by
  unfold push
  refine Finset.sum_eq_zero fun ω _ => ?_
  have : e (F ω) ≠ b := fun h => hb ⟨F ω, h⟩
  simp [this]

/-- Conditional KL is unchanged when the conditioning variable is re-encoded injectively. -/
lemma condKL_inj (μ : Ω → ℝ) (Y : Ω → Bool) (F : Ω → α) (e : α → α') (he : Function.Injective e)
    (ρ' : α' → ℝ) :
    condKL μ Y (fun ω => e (F ω)) ρ' = condKL μ Y F (fun a => ρ' (e a)) := by
  unfold condKL
  have he2 : Function.Injective (fun p : α × Bool => (e p.1, p.2)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    rw [he h.1, h.2]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro b hb
    rw [push_inj_notrange F e μ b hb]; simp
  · intro a
    have h1 := push_inj_apply F e he μ a
    have h2 := push_inj_apply (fun ω => (F ω, Y ω)) (fun p : α × Bool => (e p.1, p.2)) he2 μ (a, true)
    simp only at h2
    rw [h1, h2]

end Inj

/-- (F2) Monotonicity in the conditioning: conditioning on a coarser `F = φ ∘ G` gives less. -/
lemma condKL_mono {μ : Ω → ℝ} (hμ : IsLaw μ) (Y : Ω → Bool) (F : Ω → α) (G : Ω → γ)
    (φ : γ → α) (hFG : ∀ ω, F ω = φ (G ω)) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    condKL μ Y F (fun _ => r) ≤ condKL μ Y G (fun _ => r) := by
  have hF : F = φ ∘ G := funext hFG
  have hmG := isLaw_push G hμ
  have hpG := isLaw_push (fun ω => (G ω, Y ω)) hμ
  unfold condKL
  have hfib : ∀ (f : γ → ℝ), ∑ c, f c = ∑ a, ∑ c ∈ Finset.univ.filter (fun c => φ c = a), f c :=
    fun f => (Finset.sum_fiberwise Finset.univ φ f).symm
  rw [hfib (fun c => push G μ c * klb (push (fun ω => (G ω, Y ω)) μ (c, true) / push G μ c) r)]
  refine Finset.sum_le_sum fun a _ => ?_
  set T := Finset.univ.filter (fun c => φ c = a) with hT
  -- masses
  have hmF : push F μ a = ∑ c ∈ T, push G μ c := by
    rw [hF, ← push_push]; unfold push; rw [Finset.sum_filter]
  have hpF : push (fun ω => (F ω, Y ω)) μ (a, true)
      = ∑ c ∈ T, push (fun ω => (G ω, Y ω)) μ (c, true) := by
    have : (fun ω => (F ω, Y ω)) = (fun x : γ × Bool => (φ x.1, x.2)) ∘ (fun ω => (G ω, Y ω)) := by
      funext ω; simp [hFG]
    rw [this, ← push_push]
    unfold push
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool]
    by_cases h : φ c = a <;> simp [h]
  have hnn : ∀ c, 0 ≤ push G μ c * klb (push (fun ω => (G ω, Y ω)) μ (c, true) / push G μ c) r :=
    fun c => mul_nonneg (hmG.1 c) (klb_nonneg
      ⟨div_nonneg (hpG.1 _) (hmG.1 c), by
        rcases (hmG.1 c).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [div_le_one h]; exact push_pair_le hμ G Y c⟩ hr)
  rcases (isLaw_push F hμ).1 a |>.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul]
    exact Finset.sum_nonneg fun c _ => hnn c
  · rw [hmF] at hpos ⊢
    set M := ∑ c ∈ T, push G μ c with hM
    have hJ := ck_jensen T (fun c => push G μ c / M)
      (fun c => push (fun ω => (G ω, Y ω)) μ (c, true) / push G μ c)
      (fun c _ => div_nonneg (hmG.1 c) hpos.le)
      (by rw [← Finset.sum_div]; exact div_self hpos.ne')
      (fun c _ => ⟨div_nonneg (hpG.1 _) (hmG.1 c), by
        rcases (hmG.1 c).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [div_le_one h]; exact push_pair_le hμ G Y c⟩) hr
    have hlhs : ∑ c ∈ T, push G μ c / M
        * (push (fun ω => (G ω, Y ω)) μ (c, true) / push G μ c)
        = (∑ c ∈ T, push (fun ω => (G ω, Y ω)) μ (c, true)) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (hmG.1 c).eq_or_lt with h | h
      · have : push (fun ω => (G ω, Y ω)) μ (c, true) = 0 :=
          le_antisymm (h ▸ push_pair_le hμ G Y c) (hpG.1 _)
        rw [this, ← h]; simp
      · field_simp
    rw [hlhs, ← hpF] at hJ
    have hrhs : ∑ c ∈ T, push G μ c / M * klb (push (fun ω => (G ω, Y ω)) μ (c, true)
        / push G μ c) r
        = (∑ c ∈ T, push G μ c * klb (push (fun ω => (G ω, Y ω)) μ (c, true)
          / push G μ c) r) / M := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hrhs] at hJ
    have := mul_le_mul_of_nonneg_left hJ hpos.le
    have e : M * ((∑ c ∈ T, push G μ c * klb (push (fun ω => (G ω, Y ω)) μ (c, true)
          / push G μ c) r) / M)
        = ∑ c ∈ T, push G μ c * klb (push (fun ω => (G ω, Y ω)) μ (c, true)
          / push G μ c) r := by field_simp
    rw [e] at this
    show M * klb (push (fun ω => (F ω, Y ω)) μ (a, true) / M) r ≤ _
    exact this

/-- KL is invariant under pushing forward along an equivalence. -/
lemma KL_push_equiv (e : Ω ≃ Ω') (μ : Ω → ℝ) (r : Ω' → ℝ) :
    KL (push e μ) r = KL μ (r ∘ e) := by
  classical
  have h : ∀ y, push e μ y = μ (e.symm y) := fun y => by
    unfold push
    have : ∀ ω, (e ω = y) ↔ (ω = e.symm y) := fun ω => (e.eq_symm_apply).symm
    rw [Finset.sum_congr rfl (fun ω _ => if_congr (this ω) rfl rfl)]
    simp
  unfold KL
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [h, Equiv.symm_apply_apply]
  rfl

lemma condKL_push (G : Ω → Ω') (Y : Ω' → Bool) (F : Ω' → α) (ρ : α → ℝ) (μ : Ω → ℝ) :
    condKL (push G μ) Y F ρ = condKL μ (Y ∘ G) (F ∘ G) ρ := by
  unfold condKL
  have h1 := push_push G F μ
  have h2 := push_push G (fun ω => (F ω, Y ω)) μ
  rw [h1, h2]
  rfl

/-- `D(s‖t) ≤ log (1 / min(t, 1-t))`. -/
lemma klb_le_log_inv_min {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    klb s t ≤ log (1 / min t (1 - t)) := by
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  have hmin : 0 < min t (1 - t) := lt_min ht.1 ht1
  have hL : ∀ u, 0 < u → min t (1 - t) ≤ u → -log u ≤ log (1 / min t (1 - t)) := by
    intro u hu hmu
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hmin hmu
    linarith
  have h1 := hL t ht.1 (min_le_left _ _)
  have h2 := hL (1 - t) ht1 (min_le_right _ _)
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have h3 : s * log s ≤ 0 := Real.mul_log_nonpos hs.1 hs.2
  have h4 : (1 - s) * log (1 - s) ≤ 0 := Real.mul_log_nonpos hs1 (by linarith [hs.1])
  rw [ck_klb_expand ht]
  have h5 := mul_le_mul_of_nonneg_left h1 hs.1
  have h6 := mul_le_mul_of_nonneg_left h2 hs1
  nlinarith

/-- Splitting off the last coordinate. -/
def ck_split (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by obtain ⟨a, b⟩ := p; simp

/-- (F1) Chain rule for a product reference `Bern(r)^{⊗n}` on `Fin n → Bool`. -/
lemma KL_prod_chain {n : ℕ} {μ : (Fin n → Bool) → ℝ} (hμ : IsLaw μ) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) :
    KL μ (fun x => ∏ j, bern r (x j))
      = ∑ j : Fin n, condKL μ (fun x => x j) (pre j) (fun _ => r) := by
  induction n with
  | zero =>
    have h2 : μ (fun i => Fin.elim0 i) = 1 := by
      have := hμ.2
      rwa [Fintype.sum_subsingleton μ (fun i => Fin.elim0 i)] at this
    simp only [KL, Fintype.sum_subsingleton _ (fun i : Fin 0 => Fin.elim0 i),
      Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, div_one, h2, Real.log_one,
      mul_zero]
  | succ n ih =>
    have e1 := KL_push_equiv (ck_split n) μ
      (fun p => (∏ i : Fin n, bern r (p.1 i)) * bern r p.2)
    have hr' : ((fun p : (Fin n → Bool) × Bool => (∏ i : Fin n, bern r (p.1 i)) * bern r p.2)
        ∘ ck_split n) = fun x => ∏ j : Fin (n + 1), bern r (x j) := by
      funext x
      simp [ck_split, Fin.prod_univ_castSucc, Fin.init]
    rw [hr'] at e1
    rw [← e1]
    have hrF : ∀ a : Fin n → Bool, 0 < ∏ i : Fin n, bern r (a i) := fun a =>
      Finset.prod_pos fun i _ => by
        unfold bern; split_ifs
        · exact hr.1
        · linarith [hr.2]
    have hstep := KL_chain_step hμ (Fin.init : (Fin (n + 1) → Bool) → (Fin n → Bool))
      (fun x => x (Fin.last n)) (rF := fun a => ∏ i : Fin n, bern r (a i)) hrF
      (ρ := fun _ => r) (fun _ => hr)
    refine hstep.trans ?_
    rw [ih (isLaw_push _ hμ), Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [condKL_push]; rfl

lemma bern_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (b : Bool) : 0 < bern p b := by
  cases b <;> simp [bern] <;> linarith

/-- Re-coordinatisation `((a,y₁),y₂) ↦ ((a, y₁ ⊕ y₂), y₁)`. -/
def ck_pair_equiv (α : Type*) : ((α × Bool) × Bool) ≃ ((α × Bool) × Bool) where
  toFun p := ((p.1.1, xor p.1.2 p.2), p.1.2)
  invFun p := ((p.1.1, p.2), xor p.2 p.1.2)
  left_inv := by rintro ⟨⟨a, y1⟩, y2⟩; cases y1 <;> cases y2 <;> rfl
  right_inv := by rintro ⟨⟨a, d⟩, y1⟩; cases y1 <;> cases d <;> rfl

lemma ck_Kp_mem {q : ℝ} (hq : 2 ≤ q) (d : Bool) : Kp q d ∈ Ioo (0:ℝ) 1 := by
  cases d
  · exact rr_mem_Ioo hq
  · exact ⟨by norm_num [Kp], by norm_num [Kp]⟩

/-- Conditional chain rule inside a pair, in the coordinates `(y₁, y₂)` vs `(y₁ ⊕ y₂, y₁)`:
uses `Bern(x_*)⊗Bern(x_*) = Bern(β)(d) · K(d)(y₁)`. -/
lemma condKL_pair_chain {q : ℝ} (hq : 2 ≤ q) {μ : Ω → ℝ} (hμ : IsLaw μ) (F : Ω → α)
    (Y₁ Y₂ : Ω → Bool) :
    condKL μ Y₁ F (fun _ => xs q) + condKL μ Y₂ (fun ω => (F ω, Y₁ ω)) (fun _ => xs q)
      = condKL μ (fun ω => xor (Y₁ ω) (Y₂ ω)) F (fun _ => beta q)
        + condKL μ Y₁ (fun ω => (F ω, xor (Y₁ ω) (Y₂ ω))) (fun ad => Kp q ad.2) := by
  have hx := xs_mem_Ioo hq
  have hb := beta_mem_Ioo hq
  have s1 : KL (push (fun ω => (F ω, Y₁ ω)) μ) (fun ab => 1 * bern (xs q) ab.2)
      = KL (push F μ) (fun _ => 1) + condKL μ Y₁ F (fun _ => xs q) :=
    KL_chain_step hμ F Y₁ (rF := fun _ => 1) (fun _ => one_pos) (ρ := fun _ => xs q)
      (fun _ => hx)
  have s2 : KL (push (fun ω => ((F ω, Y₁ ω), Y₂ ω)) μ)
        (fun x => (1 * bern (xs q) x.1.2) * bern (xs q) x.2)
      = KL (push (fun ω => (F ω, Y₁ ω)) μ) (fun ab => 1 * bern (xs q) ab.2)
        + condKL μ Y₂ (fun ω => (F ω, Y₁ ω)) (fun _ => xs q) :=
    KL_chain_step hμ (fun ω => (F ω, Y₁ ω)) Y₂ (rF := fun ab => 1 * bern (xs q) ab.2)
      (fun ab => mul_pos one_pos (bern_pos hx.1 hx.2 _)) (ρ := fun _ => xs q) (fun _ => hx)
  have t1 : KL (push (fun ω => (F ω, xor (Y₁ ω) (Y₂ ω))) μ) (fun ab => 1 * bern (beta q) ab.2)
      = KL (push F μ) (fun _ => 1) + condKL μ (fun ω => xor (Y₁ ω) (Y₂ ω)) F (fun _ => beta q) :=
    KL_chain_step hμ F (fun ω => xor (Y₁ ω) (Y₂ ω)) (rF := fun _ => 1) (fun _ => one_pos)
      (ρ := fun _ => beta q) (fun _ => hb)
  have t2 : KL (push (fun ω => ((F ω, xor (Y₁ ω) (Y₂ ω)), Y₁ ω)) μ)
        (fun x => (1 * bern (beta q) x.1.2) * bern (Kp q x.1.2) x.2)
      = KL (push (fun ω => (F ω, xor (Y₁ ω) (Y₂ ω))) μ) (fun ab => 1 * bern (beta q) ab.2)
        + condKL μ Y₁ (fun ω => (F ω, xor (Y₁ ω) (Y₂ ω))) (fun ad => Kp q ad.2) :=
    KL_chain_step hμ (fun ω => (F ω, xor (Y₁ ω) (Y₂ ω))) Y₁
      (rF := fun ab => 1 * bern (beta q) ab.2)
      (fun ab => mul_pos one_pos (bern_pos hb.1 hb.2 _)) (ρ := fun ad => Kp q ad.2)
      (fun ad => ck_Kp_mem hq ad.2)
  have hpush : push (fun ω => ((F ω, xor (Y₁ ω) (Y₂ ω)), Y₁ ω)) μ
      = push (ck_pair_equiv α) (push (fun ω => ((F ω, Y₁ ω), Y₂ ω)) μ) := by
    rw [push_push]; rfl
  have key : KL (push (fun ω => ((F ω, xor (Y₁ ω) (Y₂ ω)), Y₁ ω)) μ)
        (fun x => (1 * bern (beta q) x.1.2) * bern (Kp q x.1.2) x.2)
      = KL (push (fun ω => ((F ω, Y₁ ω), Y₂ ω)) μ)
        (fun x => (1 * bern (xs q) x.1.2) * bern (xs q) x.2) := by
    rw [hpush, KL_push_equiv]
    unfold KL
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨⟨a, y1⟩, y2⟩ := x
    have h1 : xs q * xs q = (1 - beta q) * rr q := by rw [← sq]; exact xs_sq_eq hq
    have h2 : (1 - xs q) * (1 - xs q) = (1 - beta q) * (1 - rr q) := by
      rw [← sq]; exact one_sub_xs_sq_eq hq
    have h3 : xs q * (1 - xs q) = beta q * (1 / 2) := by unfold beta; ring
    have h4 : (1 - xs q) * xs q = beta q * (1 / 2) := by unfold beta; ring
    cases y1 <;> cases y2 <;> simp [bern, Kp, ck_pair_equiv, h1, h2, h3, h4, (by norm_num : (1:ℝ) - 2⁻¹ = 2⁻¹)]
  linarith

end PCG
