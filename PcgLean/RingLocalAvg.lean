import PcgLean.RingChainDefs
open Real
noncomputable section
namespace PCG

set_option linter.unusedSectionVars false

/-- Re-encoding the conditioning variable along an injective map does not change `condKL`
(the extra atoms outside the range have mass `0`). -/
lemma ra_condKL_comp_inj {Ω α α' : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype α'] [DecidableEq α'] (μ : Ω → ℝ) (Y : Ω → Bool) (F : Ω → α) (e : α → α')
    (he : Function.Injective e) (ρ' : α' → ℝ) :
    condKL μ Y (fun ω => e (F ω)) ρ' = condKL μ Y F (fun a => ρ' (e a)) := by
  unfold condKL
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro a' ha'
    have : push (fun ω => e (F ω)) μ a' = 0 := by
      unfold push
      refine Finset.sum_eq_zero fun ω _ => ?_
      have hne : ¬ e (F ω) = a' := fun h => ha' ⟨F ω, h⟩
      simp [hne]
    rw [this, zero_mul]
  · intro a
    have h1 : push (fun ω => e (F ω)) μ (e a) = push F μ a := by
      unfold push
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [he.eq_iff]
    have h2 : push (fun ω => (e (F ω), Y ω)) μ (e a, true)
        = push (fun ω => (F ω, Y ω)) μ (a, true) := by
      unfold push
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [Prod.ext_iff, he.eq_iff]
    rw [h1, h2]


/-- Events: Bool-valued predicates on four bits. -/
abbrev Ev4 := Bool → Bool → Bool → Bool → Bool

/-- Past together with the four bits `x_{2i},…,x_{2i+3}`. -/
abbrev Zt (n : ℕ) := (Fin n → Bool) × Bool × Bool × Bool × Bool

/-- Slice of a law on `Zt n` at a fixed past `p`, as a 4-bit weight function. -/
def ra_sl {n : ℕ} (ν : Zt n → ℝ) (p : Fin n → Bool) : Bool → Bool → Bool → Bool → ℝ :=
  fun a b c d => ν (p, a, b, c, d)

/-- Apply a curried 4-bit function to the last four coordinates of `z`. -/
def ra_q4 {n : ℕ} {β : Type*} (f : Bool → Bool → Bool → Bool → β) (z : Zt n) : β :=
  f z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

/-- Unnormalised conditional-KL sum for a 4-bit weight `u`, conditioning on the atoms `r : R`
(`E r` is the event of atom `r`). -/
def ra_T {R : Type*} [Fintype R] (u : Bool → Bool → Bool → Bool → ℝ) (E : R → Ev4) (Y : Ev4)
    (ρ : R → ℝ) : ℝ :=
  ∑ r : R, pr u (E r) * klb (cnd u Y (E r)) (ρ r)

lemma ra_push_eq_pr {n : ℕ} {α : Type*} [DecidableEq α] (ν : Zt n → ℝ) (H : Zt n → α) (t : α)
    (p : Fin n → Bool) (E : Ev4)
    (h : ∀ p' a b c d, H (p', a, b, c, d) = t ↔ (p' = p ∧ E a b c d = true)) :
    push H ν t = pr (ra_sl ν p) E := by
  unfold push
  rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
  · simp only [Fintype.sum_prod_type, pr, ra_sl]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    have := h p a b c d
    simp only [true_and] at this
    simp only [this]
  · intro p' _ hp'
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    have := h p' a b c d
    have hn : ¬ H (p', a, b, c, d) = t := by
      rw [this]; exact fun h' => hp' h'.1
    simp [hn]
  · intro hp; exact absurd (Finset.mem_univ p) hp


/-- Averaging the conditional KL over the past: `condKL` of a law on `Zt n`, conditioning on
`(past, g(bits))`, is the sum over pasts of the slice functionals `ra_T`. -/
lemma ra_condKL_eq_sum {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (ν : Zt n → ℝ)
    (E : R → Ev4) (g : Bool → Bool → Bool → Bool → R)
    (hE : ∀ r a b c d, E r a b c d = true ↔ g a b c d = r) (Y : Ev4) (ρ : R → ℝ) :
    condKL ν (ra_q4 Y) (fun z => (z.1, ra_q4 g z)) (fun pr' => ρ pr'.2)
      = ∑ p : Fin n → Bool, ra_T (ra_sl ν p) E Y ρ := by
  unfold condKL ra_T
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  have h1 : push (fun z : Zt n => (z.1, ra_q4 g z)) ν (p, r) = pr (ra_sl ν p) (E r) := by
    refine ra_push_eq_pr ν _ _ p (E r) fun p' a b c d => ?_
    simp [ra_q4, Prod.ext_iff, hE]
  have h2 : push (fun z : Zt n => ((z.1, ra_q4 g z), ra_q4 Y z)) ν ((p, r), true)
      = pr (ra_sl ν p) (fun a b c d => Y a b c d && E r a b c d) := by
    refine ra_push_eq_pr ν _ _ p _ fun p' a b c d => ?_
    simp [ra_q4, Prod.ext_iff, hE]
    tauto
  rw [h1, h2]
  rfl


/-- Chain-rule quantity of `μ`, expressed through the law `ν = push Φ μ` of past + four bits. -/
lemma ra_avg {Ω : Type*} [Fintype Ω] {n : ℕ} {R α : Type*} [Fintype R] [DecidableEq R]
    [Fintype α] [DecidableEq α] (μ : Ω → ℝ) (Φ : Ω → Zt n)
    (E : R → Ev4) (g : Bool → Bool → Bool → Bool → R)
    (hE : ∀ r a b c d, E r a b c d = true ↔ g a b c d = r) (Y : Ev4)
    (e : (Fin n → Bool) × R → α) (he : Function.Injective e)
    (F' : Ω → α) (Y' : Ω → Bool) (ρ' : α → ℝ) (ρ : R → ℝ)
    (hF' : ∀ x, F' x = e ((Φ x).1, ra_q4 g (Φ x))) (hY' : ∀ x, Y' x = ra_q4 Y (Φ x))
    (hρ : ∀ p r, ρ' (e (p, r)) = ρ r) :
    condKL μ Y' F' ρ'
      = ∑ p : Fin n → Bool, ra_T (ra_sl (push Φ μ) p) E Y ρ := by
  have hF : F' = (fun z : Zt n => e (z.1, ra_q4 g z)) ∘ Φ := funext hF'
  have hY : Y' = ra_q4 Y ∘ Φ := funext hY'
  rw [hF, hY, ← condKL_push]
  rw [ra_condKL_comp_inj (push Φ μ) (ra_q4 Y) (fun z : Zt n => (z.1, ra_q4 g z)) e he ρ']
  rw [← ra_condKL_eq_sum (push Φ μ) E g hE Y ρ]
  congr 1
  funext pr'
  exact hρ pr'.1 pr'.2


/-- Total mass of a 4-bit weight function. -/
def ra_mass (u : Bool → Bool → Bool → Bool → ℝ) : ℝ := pr u (fun _ _ _ _ => true)

lemma ra_pr_div (u : Bool → Bool → Bool → Bool → ℝ) (m : ℝ) (E : Ev4) :
    pr (fun a b c d => u a b c d / m) E = pr u E / m := by
  unfold pr
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

lemma ra_cnd_div (u : Bool → Bool → Bool → Bool → ℝ) {m : ℝ} (hm : m ≠ 0) (Y F : Ev4) :
    cnd (fun a b c d => u a b c d / m) Y F = cnd u Y F := by
  unfold cnd
  rw [ra_pr_div, ra_pr_div]
  exact div_div_div_cancel_right₀ hm _ _

/-- Scaling: for `w = u / m`, `m · T(w) = T(u)`. -/
lemma ra_scale_T {R : Type*} [Fintype R] (u : Bool → Bool → Bool → Bool → ℝ) {m : ℝ}
    (hm : m ≠ 0) (E : R → Ev4) (Y : Ev4) (ρ : R → ℝ) :
    m * ra_T (fun a b c d => u a b c d / m) E Y ρ = ra_T u E Y ρ := by
  unfold ra_T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ra_pr_div, ra_cnd_div u hm]
  field_simp

/-- If the total mass vanishes (and `u ≥ 0`) all slice functionals vanish. -/
lemma ra_T_zero {R : Type*} [Fintype R] {u : Bool → Bool → Bool → Bool → ℝ}
    (hu : ∀ a b c d, 0 ≤ u a b c d) (hm : ra_mass u = 0) (E : R → Ev4) (Y : Ev4) (ρ : R → ℝ) :
    ra_T u E Y ρ = 0 := by
  unfold ra_T
  refine Finset.sum_eq_zero fun r _ => ?_
  have h1 : pr u (E r) ≤ 0 := by
    have := loc_pr_mono hu (E r) (fun _ _ _ _ => true) (fun _ _ _ _ _ => rfl)
    unfold ra_mass at hm
    linarith
  have h2 : pr u (E r) = 0 := le_antisymm h1 (loc_pr_nonneg hu _)
  rw [h2, zero_mul]


/-- Slice version of `c_A`: atoms `Unit`, `Y = d₀₁`. -/
def ra_TA (q : ℝ) (u : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ra_T u (R := Unit) (fun _ _ _ _ _ => true) (fun y₀ y₁ _ _ => xor y₀ y₁) (fun _ => beta q)

/-- Slice version of `b_A`: atoms `d₀₁`, `Y = y₀`. -/
def ra_TbA (q : ℝ) (u : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ra_T u (R := Bool) (fun d y₀ y₁ _ _ => xor y₀ y₁ == d) (fun y₀ _ _ _ => y₀) (Kp q)

/-- Slice version of `c_B`: atoms `y₀`, `Y = d₁₂`. -/
def ra_TB (q : ℝ) (u : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ra_T u (R := Bool) (fun a y₀ _ _ _ => y₀ == a) (fun _ y₁ y₂ _ => xor y₁ y₂) (fun _ => beta q)

/-- Slice version of `c_C`: atoms `(y₀,y₁)`, `Y = d₂₃`. -/
def ra_TC (q : ℝ) (u : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ra_T u (R := Bool × Bool) (fun r y₀ y₁ _ _ => (y₀ == r.1) && (y₁ == r.2))
    (fun _ _ y₂ y₃ => xor y₂ y₃) (fun _ => beta q)

/-- Slice version of `b_C`: atoms `(y₀,y₁,d₂₃)`, `Y = y₂`. -/
def ra_TbC (q : ℝ) (u : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  ra_T u (R := Bool × Bool × Bool)
    (fun r y₀ y₁ y₂ y₃ => (y₀ == r.1) && (y₁ == r.2.1) && (xor y₂ y₃ == r.2.2))
    (fun _ _ y₂ _ => y₂) (fun r => Kp q r.2.2)

section slice
variable {u : Bool → Bool → Bool → Bool → ℝ} {m : ℝ}

lemma ra_scale_A (q : ℝ) (hm' : ra_mass u = m) :
    m * cA q (fun a b c d => u a b c d / m) = ra_TA q u := by
  unfold ra_TA ra_T cA
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have h1 : pr (fun a b c d => u a b c d / m) (fun y₀ y₁ _ _ => xor y₀ y₁)
      = pr u (fun y₀ y₁ _ _ => xor y₀ y₁) / m := ra_pr_div u m _
  have h2 : pr u (fun _ _ _ _ => true) = m := hm'
  have h3 : cnd u (fun y₀ y₁ _ _ => xor y₀ y₁) (fun _ _ _ _ => true)
      = pr u (fun y₀ y₁ _ _ => xor y₀ y₁) / m := by
    unfold cnd
    rw [h2]
    simp
  rw [h1, h2, h3]

lemma ra_scale_bA (q : ℝ) (hm : m ≠ 0) :
    m * bA q (fun a b c d => u a b c d / m) = ra_TbA q u := by
  have := ra_scale_T u hm (R := Bool) (fun d y₀ y₁ _ _ => xor y₀ y₁ == d) (fun y₀ _ _ _ => y₀)
    (Kp q)
  exact this

lemma ra_scale_B (q : ℝ) (hm : m ≠ 0) :
    m * cB q (fun a b c d => u a b c d / m) = ra_TB q u :=
  ra_scale_T u hm (R := Bool) (fun a y₀ _ _ _ => y₀ == a) (fun _ y₁ y₂ _ => xor y₁ y₂)
    (fun _ => beta q)

lemma ra_scale_C (q : ℝ) (hm : m ≠ 0) :
    m * cC q (fun a b c d => u a b c d / m) = ra_TC q u := by
  have := ra_scale_T u hm (R := Bool × Bool) (fun r y₀ y₁ _ _ => (y₀ == r.1) && (y₁ == r.2))
    (fun _ _ y₂ y₃ => xor y₂ y₃) (fun _ => beta q)
  unfold ra_TC
  rw [← this]
  unfold cC ra_T
  rw [Fintype.sum_prod_type]

lemma ra_scale_bC (q : ℝ) (hm : m ≠ 0) :
    m * bC q (fun a b c d => u a b c d / m) = ra_TbC q u := by
  have := ra_scale_T u hm (R := Bool × Bool × Bool)
    (fun r y₀ y₁ y₂ y₃ => (y₀ == r.1) && (y₁ == r.2.1) && (xor y₂ y₃ == r.2.2))
    (fun _ _ y₂ _ => y₂) (fun r => Kp q r.2.2)
  unfold ra_TbC
  rw [← this]
  unfold bC ra_T
  simp only [Fintype.sum_prod_type]

end slice


/-- The local lemma for an unnormalised nonnegative slice. -/
lemma ra_slice {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁) {u : Bool → Bool → Bool → Bool → ℝ}
    (hu : ∀ a b c d, 0 ≤ u a b c d) :
    ra_TB q u ≤ η₀ * ra_TA q u + C₀ * κ₀ * ra_TC q u + η₀ * ra_TbA q u
      + C₀ * C₁ * ra_TbC q u := by
  have hm0 : 0 ≤ ra_mass u := loc_pr_nonneg hu _
  rcases hm0.eq_or_lt with h0 | hm
  · have hA : ra_TA q u = 0 := by unfold ra_TA; exact ra_T_zero hu h0.symm _ _ _
    have hbA : ra_TbA q u = 0 := by unfold ra_TbA; exact ra_T_zero hu h0.symm _ _ _
    have hB : ra_TB q u = 0 := by unfold ra_TB; exact ra_T_zero hu h0.symm _ _ _
    have hC : ra_TC q u = 0 := by unfold ra_TC; exact ra_T_zero hu h0.symm _ _ _
    have hbC : ra_TbC q u = 0 := by unfold ra_TbC; exact ra_T_zero hu h0.symm _ _ _
    rw [hA, hbA, hB, hC, hbC]; simp
  · set m := ra_mass u with hmdef
    have hmne : m ≠ 0 := hm.ne'
    have hw : ∀ a b c d, 0 ≤ u a b c d / m := fun a b c d => div_nonneg (hu a b c d) hm.le
    have hw1 : ∑ a, ∑ b, ∑ c, ∑ d, u a b c d / m = 1 := by
      have h := ra_pr_div u m (fun _ _ _ _ => true)
      have h' : pr u (fun _ _ _ _ => true) / m = 1 := div_self hmne
      rw [h'] at h
      simpa [pr] using h
    have key := local_lemma hq hη₀ hC₀ hJ1 hJ2 (fun a b c d => u a b c d / m) hw hw1
    have key' := mul_le_mul_of_nonneg_left key hm.le
    rw [← ra_scale_B q hmne, ← ra_scale_A q hmdef.symm, ← ra_scale_C q hmne,
      ← ra_scale_bA q hmne, ← ra_scale_bC q hmne]
    nlinarith [key']


/-- Appending a bit to a prefix. -/
def ra_e1 (n : ℕ) (pr : (Fin n → Bool) × Bool) : Fin (n + 1) → Bool := Fin.snoc pr.1 pr.2

lemma ra_e1_inj (n : ℕ) : Function.Injective (ra_e1 n) := by
  intro a b h
  have := congrArg (ck_split n) h
  simpa [ra_e1, ck_split] using this

lemma ra_preN_succ {k : ℕ} (x : Cfg k) (n : ℕ) :
    preN x (n + 1) = ra_e1 n (preN x n, xAt x n) := by
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [ra_e1, preN]
  · simp [ra_e1, preN]

/-- Past `x_{<2i}` together with `x_{2i},…,x_{2i+3}`. -/
def ra_Phi {k : ℕ} (i : ℕ) (x : Cfg k) : Zt (2 * i) :=
  (preN x (2 * i), xAt x (2 * i), xAt x (2 * i + 1), xAt x (2 * i + 2), xAt x (2 * i + 3))

section ident
variable {k : ℕ} (q : ℝ) (μ : Cfg k → ℝ) (i : ℕ)

lemma ra_id_cA : cc q μ (2 * i) = ∑ p, ra_TA q (ra_sl (push (ra_Phi i) μ) p) := by
  unfold ra_TA
  refine ra_avg μ (ra_Phi i) (R := Unit) (fun _ _ _ _ _ => true) (fun _ _ _ _ => ())
    (fun r a b c d => by simp) (fun y₀ y₁ _ _ => xor y₀ y₁) (fun pr => pr.1)
    (fun a b h => Prod.ext h (Subsingleton.elim _ _)) _ _ (fun _ => beta q) (fun _ => beta q)
    (fun x => rfl) (fun x => rfl) (fun _ _ => rfl)

lemma ra_id_bA : bb q μ i = ∑ p, ra_TbA q (ra_sl (push (ra_Phi i) μ) p) := by
  unfold ra_TbA
  refine ra_avg μ (ra_Phi i) (R := Bool) (fun d y₀ y₁ _ _ => xor y₀ y₁ == d)
    (fun y₀ y₁ _ _ => xor y₀ y₁) (fun r a b c d => by simp) (fun y₀ _ _ _ => y₀)
    (fun pr => pr) (fun a b h => h) _ _ (fun pd => Kp q pd.2) (Kp q)
    (fun x => rfl) (fun x => rfl) (fun _ _ => rfl)

lemma ra_id_cB : cc q μ (2 * i + 1) = ∑ p, ra_TB q (ra_sl (push (ra_Phi i) μ) p) := by
  unfold ra_TB
  refine ra_avg μ (ra_Phi i) (R := Bool) (fun a y₀ _ _ _ => y₀ == a)
    (fun y₀ _ _ _ => y₀) (fun r a b c d => by simp) (fun _ y₁ y₂ _ => xor y₁ y₂)
    (ra_e1 (2 * i)) (ra_e1_inj _) _ _ (fun _ => beta q) (fun _ => beta q)
    (fun x => ?_) (fun x => rfl) (fun _ _ => rfl)
  exact ra_preN_succ x (2 * i)

lemma ra_id_cC : cc q μ (2 * i + 2) = ∑ p, ra_TC q (ra_sl (push (ra_Phi i) μ) p) := by
  unfold ra_TC
  refine ra_avg μ (ra_Phi i) (R := Bool × Bool) (fun r y₀ y₁ _ _ => (y₀ == r.1) && (y₁ == r.2))
    (fun y₀ y₁ _ _ => (y₀, y₁)) (fun r a b c d => by simp [Prod.ext_iff])
    (fun _ _ y₂ y₃ => xor y₂ y₃)
    (fun pr => ra_e1 (2 * i + 1) (ra_e1 (2 * i) (pr.1, pr.2.1), pr.2.2)) ?_ _ _
    (fun _ => beta q) (fun _ => beta q) (fun x => ?_) (fun x => rfl) (fun _ _ => rfl)
  · intro a b h
    have h1 := ra_e1_inj _ h
    have h2 := ra_e1_inj _ (Prod.ext_iff.mp h1).1
    exact Prod.ext (Prod.ext_iff.mp h2).1 (Prod.ext (Prod.ext_iff.mp h2).2 (Prod.ext_iff.mp h1).2)
  · simp only [ra_Phi, ra_q4]
    rw [ra_preN_succ x (2 * i + 1), ra_preN_succ x (2 * i)]

lemma ra_id_bC : bb q μ (i + 1) = ∑ p, ra_TbC q (ra_sl (push (ra_Phi i) μ) p) := by
  unfold ra_TbC
  refine ra_avg μ (ra_Phi i) (R := Bool × Bool × Bool)
    (fun r y₀ y₁ y₂ y₃ => (y₀ == r.1) && (y₁ == r.2.1) && (xor y₂ y₃ == r.2.2))
    (fun y₀ y₁ y₂ y₃ => (y₀, y₁, xor y₂ y₃)) (fun r a b c d => by simp [Prod.ext_iff, and_assoc])
    (fun _ _ y₂ _ => y₂)
    (fun pr => (ra_e1 (2 * i + 1) (ra_e1 (2 * i) (pr.1, pr.2.1), pr.2.2.1), pr.2.2.2)) ?_ _ _
    (fun pd => Kp q pd.2) (fun r => Kp q r.2.2) (fun x => ?_) (fun x => rfl) (fun _ _ => rfl)
  · intro a b h
    have h0 := Prod.ext_iff.mp h
    have h1 := ra_e1_inj _ h0.1
    have h2 := ra_e1_inj _ (Prod.ext_iff.mp h1).1
    exact Prod.ext (Prod.ext_iff.mp h2).1 (Prod.ext (Prod.ext_iff.mp h2).2
      (Prod.ext (Prod.ext_iff.mp h1).2 h0.2))
  · simp only [ra_Phi, ra_q4]
    refine Prod.ext ?_ rfl
    have h1 := ra_preN_succ x (2 * i + 1)
    rw [ra_preN_succ x (2 * i)] at h1
    exact h1

end ident

set_option linter.unusedVariables false in
/-- Averaging the local lemma over the past gives the ring inequality (`hi` is not needed since
`xAt` is junk-extended outside the ring). -/
theorem local_avg {q η₀ C₀ κ₀ C₁ : ℝ} (hq : 2 ≤ q) (hη₀ : 0 ≤ η₀) (hC₀ : 0 ≤ C₀)
    (hJ1 : J1 q η₀ C₀) (hJ2 : J2 q κ₀ C₁) {k : ℕ} {μ : Cfg k → ℝ} (hμ : IsLaw μ)
    {i : ℕ} (hi : i + 2 ≤ k) :
    cc q μ (2 * i + 1) ≤ η₀ * cc q μ (2 * i) + C₀ * κ₀ * cc q μ (2 * i + 2)
      + η₀ * bb q μ i + C₀ * C₁ * bb q μ (i + 1) := by
  have hν := isLaw_push (ra_Phi i) hμ
  rw [ra_id_cB q μ i, ra_id_cA q μ i, ra_id_cC q μ i, ra_id_bA q μ i, ra_id_bC q μ i,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  exact ra_slice hq hη₀ hC₀ hJ1 hJ2 (fun a b c d => hν.1 _)

end PCG
