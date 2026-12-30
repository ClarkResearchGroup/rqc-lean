import Misc.Designs.Sharpenings.StrongAdditiveUniform.ConeState

/-!
# Few bad light cones for gates on uniformly random pairs

`sum_bad_le`: put `s` gates on independent uniformly random pairs of `n` sites and follow the light cones of the sites of
`B`. A site is bad if its cone is dead, has more than `b` sites or has a site of depth less than `j`. If `s` is large
enough for the depth `j` and small enough for the size `b`, and `B` is small, then the mean of `x⁻¹` to the number of bad
sites is at most `2 ^ |B|`.

The proof bounds the mean from a state of the cones by a potential: a product over the sites of `B` times an exponential
of the size of the union of the cones.
-/

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign

namespace PairBad

open ConeSt

variable {n : ℕ}

/-! ## Sums over pairs -/

theorem sum_edge (g : Fin n × Fin n → ℝ) (hg : ∀ a, g (a, a) = 0) : ∑ e : Edge n, g e.1 = ∑ x, g x := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 ≠ x.2) (by simp) g]
  refine Finset.sum_filter_of_ne fun x _ hx h => hx ?_
  obtain ⟨a, c⟩ := x
  simp only at h
  rw [h]
  exact hg c

theorem sum_edge_one (C : Finset (Fin n)) (G : Fin n → ℝ) :
    ∑ e : Edge n, ((if e.1.1 ∈ C ∧ e.1.2 ∉ C then G e.1.1 else 0) + (if e.1.2 ∈ C ∧ e.1.1 ∉ C then G e.1.2 else 0)) =
      2 * ((n : ℝ) - C.card) * ∑ a ∈ C, G a := by
  have h1 : ∑ x : Fin n × Fin n, (if x.1 ∈ C ∧ x.2 ∉ C then G x.1 else 0) = ((n : ℝ) - C.card) * ∑ a ∈ C, G a := by
    have e : ∀ x : Fin n × Fin n, (if x.1 ∈ C ∧ x.2 ∉ C then G x.1 else 0) =
        (if x.1 ∈ C then G x.1 else 0) * (if x.2 ∈ Cᶜ then 1 else 0) := by
      intro x
      by_cases h : x.1 ∈ C <;> by_cases h' : x.2 ∈ C <;> simp [h, h']
    have hle : C.card ≤ n := by simpa using Finset.card_le_univ C
    rw [Finset.sum_congr rfl fun x _ => e x, Fintype.sum_prod_type]
    dsimp only
    refine (Fintype.sum_mul_sum (fun a => if a ∈ C then G a else 0) fun c => if c ∈ Cᶜ then (1 : ℝ) else 0).symm.trans ?_
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, Finset.univ_inter, Finset.sum_const,
      Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hle, mul_one, mul_comm]
  have h2 : ∑ x : Fin n × Fin n, (if x.2 ∈ C ∧ x.1 ∉ C then G x.2 else 0) = ((n : ℝ) - C.card) * ∑ a ∈ C, G a := by
    rw [← h1]
    exact Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun x => rfl
  rw [sum_edge (fun x => (if x.1 ∈ C ∧ x.2 ∉ C then G x.1 else 0) + (if x.2 ∈ C ∧ x.1 ∉ C then G x.2 else 0))
    (by simp), Finset.sum_add_distrib, h1, h2]
  ring

theorem sum_edge_two (C : Finset (Fin n)) :
    ∑ e : Edge n, (if e.1.1 ∈ C ∧ e.1.2 ∈ C then (1 : ℝ) else 0) = (C.card : ℝ) * C.card - C.card := by
  have hne : ∀ e : Edge n, (if e.1.1 ∈ C ∧ e.1.2 ∈ C then (1 : ℝ) else 0) =
      (fun x : Fin n × Fin n => if x ∈ C.offDiag then (1 : ℝ) else 0) e.1 := by
    intro e
    simp [Finset.mem_offDiag, e.2]
  have hle : C.card ≤ C.card * C.card := Nat.le_mul_self _
  rw [Finset.sum_congr rfl fun e _ => hne e, sum_edge (fun x => if x ∈ C.offDiag then (1 : ℝ) else 0) (by simp),
    Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul, mul_one, Nat.cast_sub hle, Nat.cast_mul]

/-! ## Products -/

theorem one_sub_sum_le_prod (B : Finset (Fin n)) (t : Fin n → ℝ) (h0 : ∀ i ∈ B, 0 ≤ t i) (h1 : ∀ i ∈ B, t i ≤ 1) :
    1 - ∑ i ∈ B, t i ≤ ∏ i ∈ B, (1 - t i) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have i1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have a0 := h0 a (Finset.mem_insert_self _ _)
    have a1 := h1 a (Finset.mem_insert_self _ _)
    have s0 : 0 ≤ ∑ i ∈ B, t i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h2 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 a1)
    nlinarith only [h2, mul_nonneg a0 s0]

theorem prod_one_sub_of_single (B : Finset (Fin n)) (t : Fin n → ℝ) (h : ∀ i ∈ B, ∀ k ∈ B, t i ≠ 0 → t k ≠ 0 → i = k) :
    ∏ i ∈ B, (1 - t i) = 1 - ∑ i ∈ B, t i := by
  by_cases h0 : ∀ i ∈ B, t i = 0
  · rw [Finset.sum_eq_zero h0, sub_zero]
    exact Finset.prod_eq_one fun i hi => by rw [h0 i hi, sub_zero]
  · push Not at h0
    obtain ⟨k, hk, hk0⟩ := h0
    have hz : ∀ i ∈ B, i ≠ k → t i = 0 := fun i hi hik => by
      by_contra hi0
      exact hik (h i hi k hk hi0 hk0)
    rw [Finset.prod_eq_single_of_mem k hk fun i hi hik => by rw [hz i hi hik, sub_zero],
      Finset.sum_eq_single_of_mem k hk hz]

/-! ## The potential -/

/-- The weight of a site of depth `d` when `s` gates remain. -/
def psi (n j s d : ℕ) : ℝ := 4 ^ j * (4⁻¹) ^ d * (1 - 1 / (2 * (n : ℝ))) ^ s

/-- The scaled sum of the weights over a cone. -/
def uu (x : ℝ) (j s : ℕ) (σ : ConeSt n) (i : Fin n) : ℝ := x⁻¹ * ∑ v ∈ σ.c i, psi n j s (σ.d v)

/-- The factor of a site. -/
def fac (x : ℝ) (j s : ℕ) (σ : ConeSt n) (i : Fin n) : ℝ := if i ∈ σ.dead then x⁻¹ else 1 + uu x j s σ i

/-- The exponent per site of the union of the cones. -/
def beta (n : ℕ) (β0 κ : ℝ) : ℕ → ℝ
  | 0 => β0
  | s + 1 => beta n β0 κ s + 2 / n * (Real.exp (beta n β0 κ s) - 1) + 2 / n * κ

/-- The potential. -/
def pot (B : Finset (Fin n)) (x κ β0 : ℝ) (j s : ℕ) (σ : ConeSt n) : ℝ :=
  (∏ i ∈ B, fac x j s σ i) * Real.exp (beta n β0 κ s * (cov B σ).card)

/-- The mean over `s` random gates. -/
def val (B : Finset (Fin n)) (x : ℝ) (j b s : ℕ) (σ : ConeSt n) : ℝ :=
  ∑ S : Fin s → Edge n, schedWeight (unifW n) S * x⁻¹ ^ (bad B j b (run B σ (List.ofFn S))).card

theorem half_inv_le_one (hn : 2 ≤ n) : 1 / (2 * (n : ℝ)) ≤ 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_one (by positivity)]
  linarith only [h]

theorem psi_nonneg (hn : 2 ≤ n) (j s d : ℕ) : 0 ≤ psi n j s d := by
  have h : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := sub_nonneg.2 (half_inv_le_one hn)
  unfold psi
  exact mul_nonneg (by positivity) (pow_nonneg h s)

theorem psi_succ_depth (j s d : ℕ) : psi n j s (d + 1) = psi n j s d / 4 := by
  unfold psi
  rw [pow_succ (4⁻¹ : ℝ) d]
  ring

theorem uu_succ (x : ℝ) (j s : ℕ) (σ : ConeSt n) (i : Fin n) :
    uu x j (s + 1) σ i = (1 - 1 / (2 * (n : ℝ))) * uu x j s σ i := by
  unfold uu
  rw [mul_left_comm (1 - 1 / (2 * (n : ℝ))), Finset.mul_sum _ _ (1 - 1 / (2 * (n : ℝ)))]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold psi
  rw [pow_succ (1 - 1 / (2 * (n : ℝ))) s]
  ring

theorem uu_nonneg (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (j s : ℕ) (σ : ConeSt n) (i : Fin n) : 0 ≤ uu x j s σ i :=
  mul_nonneg (inv_nonneg.2 hx.le) (Finset.sum_nonneg fun _ _ => psi_nonneg hn _ _ _)

theorem one_le_fac (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (j s : ℕ) (σ : ConeSt n) (i : Fin n) :
    1 ≤ fac x j s σ i := by
  unfold fac
  split_ifs
  · exact (one_le_inv₀ hx).2 hx1
  · exact le_add_of_nonneg_right (uu_nonneg hn hx j s σ i)

/-! ## The exponent -/

theorem beta_succ (β0 κ : ℝ) (s : ℕ) :
    beta n β0 κ (s + 1) = beta n β0 κ s + 2 / n * (Real.exp (beta n β0 κ s) - 1) + 2 / n * κ := rfl

theorem le_beta {β0 κ : ℝ} (h0 : 0 ≤ β0) (hκ : 0 ≤ κ) (s : ℕ) : β0 ≤ beta n β0 κ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    have h1 : 0 ≤ Real.exp (beta n β0 κ s) - 1 := sub_nonneg.2 (Real.one_le_exp (h0.trans ih))
    have h2 : (0 : ℝ) ≤ 2 / n := by positivity
    rw [beta_succ]
    linarith only [ih, mul_nonneg h2 h1, mul_nonneg h2 hκ]

theorem beta_add_le {β0 κ : ℝ} (h0 : 0 ≤ β0) (hκ : 0 ≤ κ) {s0 : ℕ} (h : (β0 + κ) * (1 + 4 / (n : ℝ)) ^ s0 ≤ 1 / 3)
    {s : ℕ} (hs : s ≤ s0) : beta n β0 κ s + κ ≤ (β0 + κ) * (1 + 4 / (n : ℝ)) ^ s := by
  have h4 : (1 : ℝ) ≤ 1 + 4 / (n : ℝ) := le_add_of_nonneg_right (by positivity)
  induction s with
  | zero => simp [beta]
  | succ s ih =>
    have i1 := ih (by omega)
    have i2 : (β0 + κ) * (1 + 4 / (n : ℝ)) ^ s ≤ 1 / 3 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4 (by omega : s ≤ s0)) (add_nonneg h0 hκ)).trans h
    have b0 : 0 ≤ beta n β0 κ s := h0.trans (le_beta h0 hκ s)
    have b1 : beta n β0 κ s ≤ 1 := by linarith only [i1, i2, hκ]
    have e1 := Real.abs_exp_sub_one_le (x := beta n β0 κ s) (by rwa [abs_of_nonneg b0])
    rw [abs_of_nonneg b0] at e1
    have e2 := (le_abs_self _).trans e1
    have h2 : (0 : ℝ) ≤ 2 / n := by positivity
    have e3 := mul_le_mul_of_nonneg_left e2 h2
    have e4 := mul_le_mul_of_nonneg_right i1 (by linarith only [h4] : (0 : ℝ) ≤ 1 + 4 / (n : ℝ))
    have e5 : (4 : ℝ) / n = 2 * (2 / n) := by ring
    rw [beta_succ, pow_succ, ← mul_assoc]
    refine le_trans ?_ e4
    rw [e5]
    nlinarith only [e3, mul_nonneg h2 hκ]

/-! ## The classes of gates -/

variable {B : Finset (Fin n)} {σ : ConeSt n} {e : Edge n}

theorem not_meets_of_notMem (h1 : e.1.1 ∉ cov B σ) (h2 : e.1.2 ∉ cov B σ) {i : Fin n} (hi : i ∈ B) : ¬ σ.Meets e i := by
  rintro (h | h)
  · exact h1 (mem_cov hi h)
  · exact h2 (mem_cov hi h)

theorem pot_step_none (x κ β0 : ℝ) (j s : ℕ) (h1 : e.1.1 ∉ cov B σ) (h2 : e.1.2 ∉ cov B σ) :
    pot B x κ β0 j s (step B σ e) = pot B x κ β0 j s σ := by
  have hc : ∀ i ∈ B, (step B σ e).c i = σ.c i := fun i hi => step_c_of_not (not_meets_of_notMem h1 h2 hi)
  have hcov : cov B (step B σ e) = cov B σ := Finset.biUnion_congr rfl hc
  have hd : (step B σ e).d = σ.d := by
    funext v
    simp [step, h1, h2]
  have hdead : (step B σ e).dead = σ.dead := ite_eq_right fun h => h1 h.1
  unfold pot
  rw [hcov]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  unfold fac uu
  rw [hdead, hc i hi, hd]

theorem card_filter_mem_le (h : Inv B σ) (v : Fin n) : (B.filter fun i => i ∉ σ.dead ∧ v ∈ σ.c i).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi k hk => ?_
  rw [Finset.mem_filter] at hi hk
  by_contra hik
  exact Finset.disjoint_left.1 (h i hi.1 hi.2.1 k hk.1 (Ne.symm hik)) hi.2.2 hk.2.2

theorem pot_step_both (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (κ β0 : ℝ) (j s : ℕ) (h : Inv B σ)
    (h1 : e.1.1 ∈ cov B σ) (h2 : e.1.2 ∈ cov B σ) :
    pot B x κ β0 j s (step B σ e) ≤ x⁻¹ ^ 2 * pot B x κ β0 j s σ := by
  have hx' : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hx1
  have hcov : cov B (step B σ e) = cov B σ := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun i hi => ?_)
      (Finset.biUnion_mono fun i _ => subset_step B σ e i)
    have hsub : σ.c i ⊆ cov B σ := fun v hv => mem_cov hi hv
    by_cases hm : σ.Meets e i
    · rw [step_c_of_meets hm]
      exact Finset.insert_subset h1 (Finset.insert_subset h2 hsub)
    · rw [step_c_of_not hm]
      exact hsub
  have hd : (step B σ e).d = σ.d := by
    funext v
    simp [step, h1, h2]
  have hdead : (step B σ e).dead = σ.dead ∪ B.filter fun i => σ.Meets e i := ite_eq_left ⟨h1, h2⟩
  set K := B.filter fun i => i ∉ σ.dead ∧ σ.Meets e i with hK
  have hKc : K.card ≤ 2 := by
    have hsub : K ⊆ (B.filter fun i => i ∉ σ.dead ∧ e.1.1 ∈ σ.c i) ∪ B.filter fun i => i ∉ σ.dead ∧ e.1.2 ∈ σ.c i := by
      intro i hi
      rw [hK, Finset.mem_filter] at hi
      obtain ⟨hi, hd, hm | hm⟩ := hi
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, hd, hm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, hd, hm⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add (card_filter_mem_le h _) (card_filter_mem_le h _)))
  have hf : ∀ i ∈ B, fac x j s (step B σ e) i ≤ fac x j s σ i * (if i ∈ K then x⁻¹ else 1) := by
    intro i hi
    have hf1 := one_le_fac hn hx hx1 j s σ i
    by_cases hdi : i ∈ σ.dead
    · have hiK : i ∉ K := fun h' => (Finset.mem_filter.1 h').2.1 hdi
      have hdi' : i ∈ (step B σ e).dead := dead_subset_step B σ e hdi
      rw [ite_eq_right hiK, mul_one]
      unfold fac
      rw [ite_eq_left hdi, ite_eq_left hdi']
    · by_cases hm : σ.Meets e i
      · have hiK : i ∈ K := Finset.mem_filter.2 ⟨hi, hdi, hm⟩
        have hdi' : i ∈ (step B σ e).dead := by
          rw [hdead]
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hi, hm⟩)
        have e1 : fac x j s (step B σ e) i = x⁻¹ := ite_eq_left hdi'
        rw [ite_eq_left hiK, e1]
        exact le_mul_of_one_le_left (zero_le_one.trans hx') hf1
      · have hiK : i ∉ K := fun h' => hm (Finset.mem_filter.1 h').2.2
        have hdi' : i ∉ (step B σ e).dead := by
          rw [hdead, Finset.mem_union, Finset.mem_filter]
          rintro (h' | h')
          · exact hdi h'
          · exact hm h'.2
        rw [ite_eq_right hiK, mul_one]
        unfold fac uu
        rw [ite_eq_right hdi, ite_eq_right hdi', step_c_of_not hm, hd]
  have hp : ∏ i ∈ B, fac x j s (step B σ e) i ≤ (∏ i ∈ B, fac x j s σ i) * x⁻¹ ^ 2 := by
    refine (Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j s _ i)) hf).trans ?_
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j s σ i))
    have hKB : B ∩ K = K := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
    rw [Finset.prod_ite_mem, hKB, Finset.prod_const]
    exact pow_le_pow_right₀ hx' hKc
  unfold pot
  rw [hcov]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans (le_of_eq ?_)
  ring

/-- The relative loss of the factor of a site from a gate that leaves the union of the cones at `v`. -/
def loss (x : ℝ) (j s : ℕ) (σ : ConeSt n) (v i : Fin n) : ℝ :=
  if i ∉ σ.dead ∧ v ∈ σ.c i then x⁻¹ * psi n j s (σ.d v) / 2 / fac x j s σ i else 0

/-- The total relative loss at a site `v`. -/
def rr (B : Finset (Fin n)) (x : ℝ) (j s : ℕ) (σ : ConeSt n) (v : Fin n) : ℝ := ∑ i ∈ B, loss x j s σ v i

theorem rr_of_notMem (x : ℝ) (j s : ℕ) {v : Fin n} (hv : v ∉ cov B σ) : rr B x j s σ v = 0 :=
  Finset.sum_eq_zero fun _ hi => ite_eq_right fun h => hv (mem_cov hi h.2)

theorem fac_step_one (x : ℝ) (hn : 2 ≤ n) (hx : 0 < x) (hx1 : x ≤ 1) (j s : ℕ) {a c : Fin n}
    (he : e.1 = (a, c) ∨ e.1 = (c, a)) (ha : a ∈ cov B σ) (hc : c ∉ cov B σ) {i : Fin n} (hi : i ∈ B) :
    fac x j s (step B σ e) i = fac x j s σ i * (1 - loss x j s σ a i) := by
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hdead : (step B σ e).dead = σ.dead := by
    refine ite_eq_right fun h => hc ?_
    rcases he with he | he <;> rw [he] at h
    · exact h.2
    · exact h.1
  have hda : (step B σ e).d a = σ.d a + 1 := by
    rcases he with he | he <;> simp [step, he, ha, hc]
  have hdc : (step B σ e).d c = σ.d a + 1 := by
    rcases he with he | he <;> simp [step, he, ha, hc]
  have hdv : ∀ v, v ≠ a → v ≠ c → (step B σ e).d v = σ.d v := by
    intro v hv hv'
    rcases he with he | he <;> simp [step, he, hv, hv']
  have hcc : c ∉ σ.c i := fun h => hc (mem_cov hi h)
  have hf0 : fac x j s σ i ≠ 0 := (zero_lt_one.trans_le (one_le_fac hn hx hx1 j s σ i)).ne'
  by_cases hdi : i ∈ σ.dead
  · have hdi' : i ∈ (step B σ e).dead := by rwa [hdead]
    have l0 : loss x j s σ a i = 0 := ite_eq_right fun h => h.1 hdi
    rw [l0, sub_zero, mul_one]
    unfold fac
    rw [ite_eq_left hdi, ite_eq_left hdi']
  have hdi' : i ∉ (step B σ e).dead := by rwa [hdead]
  have e1 : fac x j s σ i = 1 + uu x j s σ i := ite_eq_right hdi
  have e2 : fac x j s (step B σ e) i = 1 + uu x j s (step B σ e) i := ite_eq_right hdi'
  by_cases hai : a ∈ σ.c i
  · have hm : σ.Meets e i := by
      rcases he with he | he
      · exact Or.inl (by rw [he]; exact hai)
      · exact Or.inr (by rw [he]; exact hai)
    have hci : (step B σ e).c i = insert c (σ.c i) := by
      rw [step_c_of_meets hm]
      rcases he with he | he <;> rw [he]
      · exact Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hai)
      · exact (congrArg (insert c) (Finset.insert_eq_of_mem hai))
    have hsum : ∑ v ∈ (step B σ e).c i, psi n j s ((step B σ e).d v) =
        (∑ v ∈ σ.c i, psi n j s (σ.d v)) - psi n j s (σ.d a) / 2 := by
      have hrest : ∑ v ∈ (σ.c i).erase a, psi n j s ((step B σ e).d v) = ∑ v ∈ (σ.c i).erase a, psi n j s (σ.d v) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.mem_erase] at hv
        rw [hdv v hv.1 fun h => hcc (h ▸ hv.2)]
      rw [hci, Finset.sum_insert hcc, ← Finset.add_sum_erase _ _ hai, ← Finset.add_sum_erase (σ.c i) _ hai, hrest, hda,
        hdc, psi_succ_depth]
      ring
    have l1 : loss x j s σ a i = x⁻¹ * psi n j s (σ.d a) / 2 / fac x j s σ i := ite_eq_left ⟨hdi, hai⟩
    rw [l1, mul_sub, mul_one, mul_div_cancel₀ _ hf0, e1, e2]
    unfold uu
    rw [hsum]
    ring
  · have hm : ¬ σ.Meets e i := by
      rintro (h | h) <;> rcases he with he | he <;> rw [he] at h
      · exact hai h
      · exact hcc h
      · exact hcc h
      · exact hai h
    have l0 : loss x j s σ a i = 0 := ite_eq_right fun h => hai h.2
    rw [l0, sub_zero, mul_one, e1, e2]
    unfold uu
    rw [step_c_of_not hm]
    congr 2
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hdv v (fun h => hai (h ▸ hv)) fun h => hcc (h ▸ hv)]

theorem pot_step_one (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (κ β0 : ℝ) (j s : ℕ) (h : Inv B σ) {a c : Fin n}
    (he : e.1 = (a, c) ∨ e.1 = (c, a)) (ha : a ∈ cov B σ) (hc : c ∉ cov B σ) :
    pot B x κ β0 j s (step B σ e) = Real.exp (beta n β0 κ s) * (1 - rr B x j s σ a) * pot B x κ β0 j s σ := by
  have hcov : cov B (step B σ e) = insert c (cov B σ) := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun i hi => ?_) (Finset.insert_subset ?_
      (Finset.biUnion_mono fun i _ => subset_step B σ e i))
    · have hsub : σ.c i ⊆ insert c (cov B σ) := fun v hv => Finset.mem_insert_of_mem (mem_cov hi hv)
      by_cases hm : σ.Meets e i
      · rw [step_c_of_meets hm]
        have ha' := Finset.mem_insert_of_mem (b := c) ha
        have hc' := Finset.mem_insert_self c (cov B σ)
        rcases he with he | he <;> rw [he]
        · exact Finset.insert_subset ha' (Finset.insert_subset hc' hsub)
        · exact Finset.insert_subset hc' (Finset.insert_subset ha' hsub)
      · rw [step_c_of_not hm]
        exact hsub
    · obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 ha
      have hm : σ.Meets e k := by
        rcases he with he | he
        · exact Or.inl (by rw [he]; exact hak)
        · exact Or.inr (by rw [he]; exact hak)
      refine mem_cov hk ?_
      rw [step_c_of_meets hm]
      rcases he with he | he <;> rw [he]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
  have hsingle : ∀ i ∈ B, ∀ k ∈ B, loss x j s σ a i ≠ 0 → loss x j s σ a k ≠ 0 → i = k := by
    intro i hi k hk li lk
    have hm : ∀ i ∈ B, loss x j s σ a i ≠ 0 → i ∈ B.filter fun i => i ∉ σ.dead ∧ a ∈ σ.c i := by
      intro i hi li
      refine Finset.mem_filter.2 ⟨hi, ?_⟩
      by_contra h'
      exact li (ite_eq_right h')
    exact Finset.card_le_one.1 (card_filter_mem_le h a) i (hm i hi li) k (hm k hk lk)
  have hp : ∏ i ∈ B, fac x j s (step B σ e) i = (∏ i ∈ B, fac x j s σ i) * (1 - rr B x j s σ a) := by
    rw [Finset.prod_congr rfl fun i hi => fac_step_one x hn hx hx1 j s he ha hc hi, Finset.prod_mul_distrib,
      prod_one_sub_of_single B _ hsingle, rr]
  unfold pot
  rw [hcov, Finset.card_insert_of_notMem hc, hp, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
  ring

/-- The bound on the potential after one gate, relative to the potential before. -/
theorem pot_step_le (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (κ β0 : ℝ) (j s : ℕ) (h : Inv B σ) (e : Edge n) :
    pot B x κ β0 j s (step B σ e) ≤
      (1 + (Real.exp (beta n β0 κ s) - 1) *
          ((if e.1.1 ∈ cov B σ ∧ e.1.2 ∉ cov B σ then 1 else 0) + (if e.1.2 ∈ cov B σ ∧ e.1.1 ∉ cov B σ then 1 else 0))
        - Real.exp (beta n β0 κ s) * ((if e.1.1 ∈ cov B σ ∧ e.1.2 ∉ cov B σ then rr B x j s σ e.1.1 else 0) +
            (if e.1.2 ∈ cov B σ ∧ e.1.1 ∉ cov B σ then rr B x j s σ e.1.2 else 0))
        + x⁻¹ ^ 2 * (if e.1.1 ∈ cov B σ ∧ e.1.2 ∈ cov B σ then 1 else 0)) * pot B x κ β0 j s σ := by
  have hP : 0 ≤ pot B x κ β0 j s σ :=
    mul_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j s σ i)) (Real.exp_pos _).le
  by_cases h1 : e.1.1 ∈ cov B σ <;> by_cases h2 : e.1.2 ∈ cov B σ
  · refine (pot_step_both hn hx hx1 κ β0 j s h h1 h2).trans (mul_le_mul_of_nonneg_right ?_ hP)
    simp [h1, h2]
  · rw [pot_step_one hn hx hx1 κ β0 j s h (a := e.1.1) (c := e.1.2) (Or.inl rfl) h1 h2]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) hP
    simp [h1, h2]
    ring
  · rw [pot_step_one hn hx hx1 κ β0 j s h (a := e.1.2) (c := e.1.1) (Or.inr rfl) h2 h1]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) hP
    simp [h1, h2]
    ring
  · rw [pot_step_none x κ β0 j s h1 h2]
    simp [h1, h2]

/-- The total relative loss of the factors. -/
def dsum (B : Finset (Fin n)) (x : ℝ) (j s : ℕ) (σ : ConeSt n) : ℝ :=
  ∑ i ∈ B, if i ∈ σ.dead then 0 else uu x j s σ i / (1 + uu x j s σ i)

theorem sum_rr (x : ℝ) (j s : ℕ) : ∑ v ∈ cov B σ, rr B x j s σ v = dsum B x j s σ / 2 := by
  unfold rr dsum
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hd : i ∈ σ.dead
  · rw [ite_eq_left hd, zero_div]
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun h => h.1 hd
  have hsub : σ.c i ⊆ cov B σ := fun v hv => mem_cov hi hv
  have e1 : ∀ v, loss x j s σ v i = if v ∈ σ.c i then x⁻¹ * psi n j s (σ.d v) / 2 / fac x j s σ i else 0 := by
    intro v
    simp only [loss, hd, not_false_eq_true, true_and]
  have e2 : fac x j s σ i = 1 + uu x j s σ i := ite_eq_right hd
  rw [ite_eq_right hd, Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, e2, uu]
  ring

/-- The mean over the gate of the bound of `pot_step_le`. -/
theorem sum_factor (hn : 2 ≤ n) (x β : ℝ) (j s : ℕ) :
    ∑ e : Edge n, unifW n e *
      (1 + (Real.exp β - 1) *
          ((if e.1.1 ∈ cov B σ ∧ e.1.2 ∉ cov B σ then 1 else 0) + (if e.1.2 ∈ cov B σ ∧ e.1.1 ∉ cov B σ then 1 else 0))
        - Real.exp β * ((if e.1.1 ∈ cov B σ ∧ e.1.2 ∉ cov B σ then rr B x j s σ e.1.1 else 0) +
            (if e.1.2 ∈ cov B σ ∧ e.1.1 ∉ cov B σ then rr B x j s σ e.1.2 else 0))
        + x⁻¹ ^ 2 * (if e.1.1 ∈ cov B σ ∧ e.1.2 ∈ cov B σ then 1 else 0)) =
      1 + (Real.exp β - 1) * (2 * ((n : ℝ) - (cov B σ).card) * (cov B σ).card / ((n : ℝ) * (n - 1)))
        - Real.exp β * (((n : ℝ) - (cov B σ).card) * dsum B x j s σ / ((n : ℝ) * (n - 1)))
        + x⁻¹ ^ 2 * ((((cov B σ).card : ℝ) * (cov B σ).card - (cov B σ).card) / ((n : ℝ) * (n - 1))) := by
  have hw : 1 / ((n : ℝ) * (n - 1)) * ∑ _e : Edge n, (1 : ℝ) = 1 := by
    rw [Finset.mul_sum]
    simpa only [mul_one, unifW] using sum_unifW hn
  have h1 := sum_edge_one (cov B σ) (fun _ => (1 : ℝ))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have h2 := sum_edge_one (cov B σ) (rr B x j s σ)
  rw [sum_rr] at h2
  have h3 := sum_edge_two (cov B σ)
  unfold unifW
  rw [← Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h2, h3, mul_add, mul_sub, mul_add]
  linear_combination hw

/-- The real inequality of one step. -/
theorem step_real {N m x κ β D : ℝ} (hN : 2 ≤ N) (hm0 : 0 ≤ m) (hm1 : m = 0 ∨ 1 ≤ m) (hx : 0 < x) (hx1 : x ≤ 1)
    (hκ : 0 ≤ κ) (hm : m ≤ κ * x ^ 2 * N) (hβ : 0 ≤ β) (hβκ : β + κ ≤ 1 / 3) (hD : 0 ≤ D) :
    1 + (Real.exp β - 1) * (2 * (N - m) * m / (N * (N - 1))) - Real.exp β * ((N - m) * D / (N * (N - 1)))
        + x⁻¹ ^ 2 * ((m * m - m) / (N * (N - 1))) ≤
      (1 - 1 / (2 * N) * D) * (1 + (2 / N * (Real.exp β - 1) + 2 / N * κ) * m) := by
  have hN0 : 0 < N := by linarith only [hN]
  have hN1 : 0 < N - 1 := by linarith only [hN]
  have he1 : 1 ≤ Real.exp β := Real.one_le_exp hβ
  have hb1 : β ≤ 1 := by linarith only [hβκ, hκ]
  have he2 : Real.exp β - 1 ≤ 2 * β := by
    have e1 := Real.abs_exp_sub_one_le (x := β) (by rwa [abs_of_nonneg hβ])
    rw [abs_of_nonneg hβ] at e1
    exact (le_abs_self _).trans e1
  have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1
  have hmκ : m ≤ κ * N :=
    hm.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hκ hx2) hN0.le)
  have hm3 : 3 * m ≤ N := by
    have h1 : κ * N ≤ 1 / 3 * N := mul_le_mul_of_nonneg_right (by linarith only [hβκ, hβ]) hN0.le
    linarith only [hmκ, h1]
  -- one end
  have p1 : 2 * (N - m) * m / (N * (N - 1)) ≤ 2 / N * m := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hN0 hN1) hN0]
    have h1 : (N - m) * m ≤ (N - 1) * m := by
      rcases hm1 with h | h
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (by linarith only [h]) hm0
    linarith only [mul_le_mul_of_nonneg_right h1 (by linarith only [hN0] : (0 : ℝ) ≤ 2 * N)]
  -- two ends
  have p2 : (m * m - m) / (N * (N - 1)) ≤ (m / N) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (mul_pos hN0 hN1) (pow_pos hN0 2)]
    have h1 : 0 ≤ N * m * (N - m) := mul_nonneg (mul_nonneg hN0.le hm0) (by linarith only [hm3, hm0])
    nlinarith only [h1]
  have p3 : x⁻¹ ^ 2 * ((m * m - m) / (N * (N - 1))) ≤ κ * m / N := by
    refine (mul_le_mul_of_nonneg_left p2 (sq_nonneg _)).trans ?_
    have h1 : x⁻¹ ^ 2 * (m / N) ≤ κ := by
      rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos hx 2), div_le_iff₀ hN0]
      exact hm
    have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hm0 hN0.le)
    have e1 : x⁻¹ ^ 2 * (m / N) ^ 2 = x⁻¹ ^ 2 * (m / N) * (m / N) := by ring
    rw [e1, mul_div_assoc]
    exact h2
  -- the loss
  have p4 : 2 / 3 * D / N ≤ Real.exp β * ((N - m) * D / (N * (N - 1))) := by
    have h1 : 2 / 3 * D / N ≤ (N - m) * D / (N * (N - 1)) := by
      rw [div_le_div_iff₀ hN0 (mul_pos hN0 hN1)]
      have h2 : 2 / 3 * (N - 1) ≤ N - m := by linarith only [hm3]
      linarith only [mul_le_mul_of_nonneg_right h2 (mul_nonneg hD hN0.le)]
    exact h1.trans (le_mul_of_one_le_left (div_nonneg (mul_nonneg (by linarith only [hm3, hm0]) hD)
      (mul_nonneg hN0.le hN1.le)) he1)
  -- the size of the correction
  have q1 : (2 / N * (Real.exp β - 1) + 2 / N * κ) * m ≤ 1 / 3 := by
    have e1 : (2 / N * (Real.exp β - 1) + 2 / N * κ) * m = 2 * (m / N) * (Real.exp β - 1 + κ) := by ring
    have h1 : m / N ≤ κ := (div_le_iff₀ hN0).2 hmκ
    have h2 : Real.exp β - 1 + κ ≤ 2 / 3 - κ := by linarith only [he2, hβκ]
    have h3 : 0 ≤ Real.exp β - 1 + κ := by linarith only [he1, hκ]
    have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)) h2 h3
      (by linarith only [hκ])
    rw [e1]
    nlinarith only [h4, sq_nonneg (κ - 1 / 3)]
  have p5 := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 he1)
  have p6 : κ * m / N ≤ (2 / N * κ) * m := by
    have h1 : 0 ≤ κ * m / N := div_nonneg (mul_nonneg hκ hm0) hN0.le
    have e1 : (2 / N * κ) * m = 2 * (κ * m / N) := by ring
    linarith only [h1, e1]
  have p7 := mul_le_mul_of_nonneg_left q1 (div_nonneg hD (by linarith only [hN0] : (0 : ℝ) ≤ 2 * N))
  have e2 : (1 - 1 / (2 * N) * D) * (1 + (2 / N * (Real.exp β - 1) + 2 / N * κ) * m) =
      1 + (2 / N * (Real.exp β - 1) + 2 / N * κ) * m - D / (2 * N)
        - D / (2 * N) * ((2 / N * (Real.exp β - 1) + 2 / N * κ) * m) := by ring
  have e3 : (2 / N * (Real.exp β - 1) + 2 / N * κ) * m =
      (Real.exp β - 1) * (2 / N * m) + (2 / N * κ) * m := by ring
  have e4 : D / (2 * N) * (1 / 3) + D / (2 * N) = 2 / 3 * D / N := by ring
  rw [e2]
  linarith only [p3, p4, p5, p6, p7, e3, e4]

/-- The factors after one more remaining gate. -/
theorem prod_fac_succ (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (j s : ℕ) :
    (∏ i ∈ B, fac x j s σ i) * (1 - 1 / (2 * (n : ℝ)) * dsum B x j s σ) ≤ ∏ i ∈ B, fac x j (s + 1) σ i := by
  set h : ℝ := 1 / (2 * (n : ℝ)) with hh
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ 1 := half_inv_le_one hn
  set t : Fin n → ℝ := fun i => h * (if i ∈ σ.dead then 0 else uu x j s σ i / (1 + uu x j s σ i)) with ht
  have hu : ∀ i, 0 ≤ uu x j s σ i := fun i => uu_nonneg hn hx j s σ i
  have hfac : ∀ i ∈ B, fac x j (s + 1) σ i = fac x j s σ i * (1 - t i) := by
    intro i _
    simp only [fac, ht]
    split_ifs
    · ring
    · have : (1 : ℝ) + uu x j s σ i ≠ 0 := by linarith only [hu i]
      rw [uu_succ, ← hh]
      field_simp
      ring
  have t0 : ∀ i ∈ B, 0 ≤ t i := by
    intro i _
    refine mul_nonneg h0 ?_
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hu i) (add_nonneg zero_le_one (hu i))
  have t1 : ∀ i ∈ B, t i ≤ 1 := by
    intro i _
    refine (mul_le_of_le_one_right h0 ?_).trans h1
    · split_ifs
      · exact zero_le_one
      · exact (div_le_one (by linarith only [hu i])).2 (by linarith only)
  have e1 : h * dsum B x j s σ = ∑ i ∈ B, t i := by rw [dsum, Finset.mul_sum]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, e1]
  exact mul_le_mul_of_nonneg_left (one_sub_sum_le_prod B t t0 t1)
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j s σ i))

/-- One step of the potential, while the union of the cones is small. -/
theorem sum_pot_step_le (hn : 2 ≤ n) {x κ β0 : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hκ : 0 ≤ κ) (j s : ℕ) (h : Inv B σ)
    (hβ : 0 ≤ beta n β0 κ s) (hβκ : beta n β0 κ s + κ ≤ 1 / 3) (hm : ((cov B σ).card : ℝ) ≤ κ * x ^ 2 * n) :
    ∑ e : Edge n, unifW n e * pot B x κ β0 j s (step B σ e) ≤ pot B x κ β0 j (s + 1) σ := by
  have hP : 0 ≤ pot B x κ β0 j s σ :=
    mul_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j s σ i)) (Real.exp_pos _).le
  have hD : 0 ≤ dsum B x j s σ := by
    refine Finset.sum_nonneg fun i _ => ?_
    have := uu_nonneg hn hx j s σ i
    split_ifs
    · exact le_rfl
    · exact div_nonneg this (add_nonneg zero_le_one this)
  have hm1 : ((cov B σ).card : ℝ) = 0 ∨ (1 : ℝ) ≤ (cov B σ).card := by
    rcases Nat.eq_zero_or_pos (cov B σ).card with h' | h'
    · exact Or.inl (by exact_mod_cast h')
    · exact Or.inr (by exact_mod_cast h')
  have key := step_real (N := (n : ℝ)) (by exact_mod_cast hn) (Nat.cast_nonneg _) hm1 hx hx1 hκ hm hβ hβκ hD
  refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (pot_step_le hn hx hx1 κ β0 j s h e)
    (ApproxDesign.unifW_nonneg hn e)).trans ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, sum_factor hn]
  refine (mul_le_mul_of_nonneg_right key hP).trans ?_
  set a : ℝ := (2 / (n : ℝ) * (Real.exp (beta n β0 κ s) - 1) + 2 / n * κ) * (cov B σ).card with ha
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ Real.exp (beta n β0 κ s) - 1 := sub_nonneg.2 (Real.one_le_exp hβ)
    have h2 : (0 : ℝ) ≤ 2 / n := by positivity
    exact mul_nonneg (add_nonneg (mul_nonneg h2 h1) (mul_nonneg h2 hκ)) (Nat.cast_nonneg _)
  have hexp : Real.exp (beta n β0 κ (s + 1) * (cov B σ).card) =
      Real.exp (beta n β0 κ s * (cov B σ).card) * Real.exp a := by
    rw [← Real.exp_add, beta_succ, ha]
    congr 1
    ring
  have h1 := prod_fac_succ (B := B) (σ := σ) hn hx hx1 j s
  have h2 : 1 + a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
  have h3 := mul_le_mul h1 h2 (by linarith only [ha0])
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j (s + 1) σ i))
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (beta n β0 κ s * (cov B σ).card)).le
  unfold pot
  rw [hexp]
  refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_))
  · ring
  · ring

/-! ## The mean -/

theorem val_succ (x : ℝ) (j b s : ℕ) (σ : ConeSt n) :
    val B x j b (s + 1) σ = ∑ e : Edge n, unifW n e * val B x j b s (step B σ e) := by
  unfold val
  rw [← (Fin.consEquiv fun _ : Fin (s + 1) => Edge n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : (Fin.consEquiv fun _ : Fin (s + 1) => Edge n) (e, S) = Fin.cons e S := rfl
  have h2 : schedWeight (unifW n) (Fin.cons e S : Fin (s + 1) → Edge n) = unifW n e * schedWeight (unifW n) S := by
    unfold schedWeight
    rw [Fin.prod_univ_succ]
    simp
  rw [h1, h2, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, run_cons]
  ring

theorem val_le_pow (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (j b s : ℕ) (σ : ConeSt n) :
    val B x j b s σ ≤ x⁻¹ ^ B.card := by
  have hx' : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hx1
  refine (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx' (Finset.card_le_card (Finset.filter_subset _ _)))
    (schedWeight_nonneg _ (ApproxDesign.unifW_nonneg hn) S)).trans_eq ?_
  rw [← Finset.sum_mul, sum_schedWeight _ s (sum_unifW hn), one_mul]

/-- Without gates the number of bad sites is bounded by the potential. -/
theorem pow_bad_le_pot (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (κ : ℝ) (j b : ℕ) (hb : 1 ≤ b) (h : Inv B σ) :
    x⁻¹ ^ (bad B j b σ).card ≤ pot B x κ (Real.log (1 / x) / b) j 0 σ := by
  have hx' : 1 ≤ x⁻¹ := (one_le_inv₀ hx).2 hx1
  set B1 := B.filter fun i => i ∈ σ.dead ∨ ∃ v ∈ σ.c i, σ.d v < j with hB1
  set B2 := B.filter fun i => i ∉ σ.dead ∧ b < (σ.c i).card with hB2
  have hsub : bad B j b σ ⊆ B1 ∪ B2 := by
    intro i hi
    rw [bad, Finset.mem_filter] at hi
    obtain ⟨hi, h1⟩ := hi
    rw [Finset.mem_union, hB1, hB2, Finset.mem_filter, Finset.mem_filter]
    by_cases hd : i ∈ σ.dead
    · exact Or.inl ⟨hi, Or.inl hd⟩
    rcases h1 with h1 | h1 | h1
    · exact absurd h1 hd
    · exact Or.inr ⟨hi, hd, h1⟩
    · exact Or.inl ⟨hi, Or.inr h1⟩
  have h1 : x⁻¹ ^ B1.card ≤ ∏ i ∈ B, fac x j 0 σ i := by
    have hf : ∀ i ∈ B1, x⁻¹ ≤ fac x j 0 σ i := by
      intro i hi
      rw [hB1, Finset.mem_filter] at hi
      unfold fac
      split_ifs with hd
      · exact le_rfl
      obtain ⟨v, hv, hvj⟩ := hi.2.resolve_left hd
      have h1 : 1 ≤ psi n j 0 (σ.d v) := by
        unfold psi
        rw [pow_zero, mul_one, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hvj.le
      have h2 := h1.trans (Finset.single_le_sum (f := fun v => psi n j 0 (σ.d v)) (fun _ _ => psi_nonneg hn _ _ _) hv)
      have h3 : x⁻¹ * 1 ≤ uu x j 0 σ i := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hx.le)
      linarith only [h3]
    rw [← Finset.prod_const]
    refine (Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.2 hx.le) hf).trans ?_
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
      (fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j 0 σ i)) fun i _ _ => one_le_fac hn hx hx1 j 0 σ i
  have h2 : x⁻¹ ^ B2.card ≤ Real.exp (Real.log (1 / x) / b * (cov B σ).card) := by
    have hcard : B2.card * b ≤ (cov B σ).card := by
      have hdis : (B2 : Set (Fin n)).PairwiseDisjoint σ.c := by
        intro i hi k hk hik
        rw [hB2, Finset.coe_filter] at hi hk
        exact h i hi.1 hi.2.1 k hk.1 (Ne.symm hik)
      have hs : B2.biUnion σ.c ⊆ cov B σ := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
      refine le_trans ?_ (Finset.card_le_card hs)
      rw [Finset.card_biUnion hdis, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
      rw [hB2, Finset.mem_filter] at hi
      exact hi.2.2.le
    have hl : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rwa [one_div])
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    have e1 : x⁻¹ ^ B2.card = Real.exp (B2.card * Real.log (1 / x)) := by
      rw [Real.exp_nat_mul, one_div, Real.exp_log (inv_pos.2 hx)]
    have h3 : (B2.card : ℝ) ≤ (cov B σ).card / b := by
      rw [le_div_iff₀ hbR]
      exact_mod_cast hcard
    rw [e1, Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_right h3 hl).trans_eq ?_
    ring
  refine (pow_le_pow_right₀ hx' ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))).trans ?_
  rw [pow_add]
  exact mul_le_mul h1 h2 (pow_nonneg (inv_nonneg.2 hx.le) _)
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_fac hn hx hx1 j 0 σ i))

/-- **The mean is at most the potential.** -/
theorem val_le_pot (hn : 2 ≤ n) {x κ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hκ : 0 ≤ κ) (j b : ℕ) (hb : 1 ≤ b) {s0 : ℕ}
    (hβ : (Real.log (1 / x) / b + κ) * (1 + 4 / (n : ℝ)) ^ s0 ≤ 1 / 3) (hB : (b * B.card : ℝ) ≤ κ * x ^ 2 * n)
    (s : ℕ) (hs : s ≤ s0) (σ : ConeSt n) (h : Inv B σ) :
    val B x j b s σ ≤ pot B x κ (Real.log (1 / x) / b) j s σ := by
  set β0 : ℝ := Real.log (1 / x) / b with hβ0
  have hl : 0 ≤ Real.log (1 / x) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hx).2 hx1)
  have h0 : 0 ≤ β0 := div_nonneg hl (Nat.cast_nonneg _)
  induction s generalizing σ with
  | zero =>
    have e1 : val B x j b 0 σ = x⁻¹ ^ (bad B j b σ).card := by
      simp [val, schedWeight, run_nil]
    rw [e1]
    exact pow_bad_le_pot hn hx hx1 κ j b hb h
  | succ s ih =>
    by_cases hm : ((cov B σ).card : ℝ) ≤ κ * x ^ 2 * n
    · rw [val_succ]
      refine (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (ih (by omega) _ (h.step e))
        (ApproxDesign.unifW_nonneg hn e)).trans ?_
      have h1 := beta_add_le (n := n) h0 hκ hβ (s := s) (by omega)
      have h2 : (β0 + κ) * (1 + 4 / (n : ℝ)) ^ s ≤ (β0 + κ) * (1 + 4 / (n : ℝ)) ^ s0 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega))
          (add_nonneg h0 hκ)
      exact sum_pot_step_le hn hx hx1 hκ j s h (h0.trans (le_beta h0 hκ s)) (h1.trans (h2.trans hβ)) hm
    · refine (val_le_pow hn hx hx1 j b _ σ).trans ?_
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have e1 : x⁻¹ ^ B.card = Real.exp (β0 * (b * B.card)) := by
        have e2 : β0 * (b * B.card) = B.card * Real.log (1 / x) := by
          rw [hβ0]
          field_simp
        rw [e2, Real.exp_nat_mul, one_div, Real.exp_log (inv_pos.2 hx)]
      have h1 : β0 * (b * B.card) ≤ beta n β0 κ (s + 1) * (cov B σ).card :=
        mul_le_mul (le_beta h0 hκ _) (hB.trans (not_le.1 hm).le) (by positivity) (h0.trans (le_beta h0 hκ _))
      rw [e1]
      refine (Real.exp_le_exp.2 h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le ?_)
      calc (1 : ℝ) = ∏ _i ∈ B, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ i ∈ B, fac x j (s + 1) σ i :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun i _ => one_le_fac hn hx hx1 j _ σ i

/-- The potential without gates on the cones. -/
theorem pot_start_le (hn : 2 ≤ n) {x κ β0 : ℝ} (hx : 0 < x) (j s : ℕ)
    (hs : x⁻¹ * 4 ^ j * Real.exp (-(s / (2 * n))) ≤ 1 / 4) (hβ : beta n β0 κ s ≤ 1 / 3) :
    pot B x κ β0 j s (start n) ≤ 2 ^ B.card := by
  have hcov : cov B (start n) = B := Finset.biUnion_singleton_eq_self
  have h1 := half_inv_le_one hn
  have hf : ∀ i ∈ B, fac x j s (start n) i ≤ 5 / 4 := by
    intro i _
    have e1 : fac x j s (start n) i = 1 + x⁻¹ * 4 ^ j * (1 - 1 / (2 * (n : ℝ))) ^ s := by
      simp [fac, uu, start, psi, mul_assoc]
    have h2 : (1 - 1 / (2 * (n : ℝ))) ^ s ≤ Real.exp (-(s / (2 * n))) := by
      refine (pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg _) s).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.2 hx.le) (by positivity : (0 : ℝ) ≤ 4 ^ j))
    rw [e1]
    linarith only [h3, hs]
  have h0 : ∀ i ∈ B, 0 ≤ fac x j s (start n) i := by
    intro i _
    have e1 : fac x j s (start n) i = 1 + uu x j s (start n) i := ite_eq_right (Finset.notMem_empty _)
    rw [e1]
    exact add_nonneg zero_le_one (uu_nonneg hn hx j s _ i)
  have hp : ∏ i ∈ B, fac x j s (start n) i ≤ (5 / 4) ^ B.card :=
    (Finset.prod_le_prod₀ h0 hf).trans_eq (Finset.prod_const _)
  have he : Real.exp (beta n β0 κ s * B.card) ≤ (3 / 2) ^ B.card := by
    have h2 : Real.exp (1 / 3) ≤ 3 / 2 := by
      refine (Real.exp_bound_div_one_sub_of_interval (x := 1 / 3) (by norm_num) (by norm_num)).trans_eq ?_
      norm_num
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le ((Real.exp_le_exp.2 hβ).trans h2) _
  unfold pot
  rw [hcov]
  refine (mul_le_mul hp he (Real.exp_pos _).le (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Reversing every schedule does not change a mean over i.i.d. edges. -/
theorem sum_reverse (w : Edge n → ℝ) (T : ℕ) (f : List (Edge n) → ℝ) :
    ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S).reverse =
      ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S) := by
  have hrev : ∀ S : Fin T → Edge n, (List.ofFn S).reverse = List.ofFn fun i => S i.rev := by
    intro S
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Edge n))) _ _ fun S => ?_
  have e : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Edge n))) S = fun i => S i.rev := by
    funext i
    simp [Equiv.arrowCongr]
  rw [e, hrev]
  congr 1
  unfold schedWeight
  exact (Equiv.prod_comp Fin.revPerm fun i => w (S i)).symm.trans (by simp [Fin.revPerm_apply])

end PairBad

/-- **Few bad light cones for random pairs.** Put `s` gates on independent uniformly random pairs and follow the light
cones of the sites of `B`. Under the three smallness conditions, the mean of `x⁻¹` to the number of bad sites is at most
`2 ^ |B|`. -/
theorem sum_bad_le {n : ℕ} (hn : 2 ≤ n) (B : Finset (Fin n)) (j b s : ℕ) {x κ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hκ : 0 < κ)
    (hb : 1 ≤ b) (hs : x⁻¹ * 4 ^ j * Real.exp (-(s / (2 * n))) ≤ 1 / 4)
    (hβ : (Real.log (1 / x) / b + κ) * Real.exp (4 * s / n) ≤ 1 / 3)
    (hB : (b * B.card : ℝ) ≤ κ * x ^ 2 * n) :
    ∑ S : Fin s → Edge n, schedWeight (unifW n) S *
      x⁻¹ ^ (ConeSt.bad B j b (ConeSt.run B (ConeSt.start n) (List.ofFn S).reverse)).card ≤ 2 ^ B.card := by
  rw [PairBad.sum_reverse (unifW n) s fun l => x⁻¹ ^ (ConeSt.bad B j b (ConeSt.run B (ConeSt.start n) l)).card]
  have h0 : 0 ≤ Real.log (1 / x) / b :=
    div_nonneg (Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hx).2 hx1)) (Nat.cast_nonneg _)
  have h1 : (1 + 4 / (n : ℝ)) ^ s ≤ Real.exp (4 * s / n) := by
    have h2 : 1 + 4 / (n : ℝ) ≤ Real.exp (4 / n) := by linarith only [Real.add_one_le_exp (4 / (n : ℝ))]
    refine (pow_le_pow_left₀ (by positivity) h2 s).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hβ' : (Real.log (1 / x) / b + κ) * (1 + 4 / (n : ℝ)) ^ s ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left h1 (add_nonneg h0 hκ.le)).trans hβ
  have hβs := PairBad.beta_add_le (n := n) h0 hκ.le hβ' (s := s) le_rfl
  refine (PairBad.val_le_pot hn hx hx1 hκ.le j b hb hβ' hB s le_rfl _ (ConeSt.inv_start B)).trans ?_
  exact PairBad.pot_start_le hn hx j s hs (by linarith only [hβs, hβ', hκ])

end StrongKDesign.UnifAdd

end
