import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.EdgePotential

/-!
# The potentials at the starts

End of the proof of Lemma 6 and of Section 5.3 of `Notes/13_12_single_log_middle_any_graph.tex`. For starts
`(A_i, Γ_i, |A_i|)` with weights `w_i ≥ 0`, `1 ≤ |A_i| ≤ a_max`, every site of `A_i` on an edge of `Γ_i`, and edge
multiplicity `∑_{i : g ∈ Γ_i} w_i ≤ ℓ₀`:

* `start_res_le`: `∑ᵢ wᵢ ∑_{x ∈ Aᵢ} R_δ(x, u) ≤ ℓ₀/δ` (a site of degree `d` is in at most `ℓ₀ d` weighted starts,
  and `∑ₓ deg x · R_δ(x, u) = 1/δ`);
* `start_Vu_le`: `∑ᵢ wᵢ V_u(startᵢ) ≤ ℓ₀ a_max (4/(1 − λ) + 4/(1 − √λ)^3)`;
* `start_Psi_le`: `∑ᵢ wᵢ Ψ_f(startᵢ) ≤ countConst λ · ℓ₀ a_max`, with
  `countConst λ = 2/(1 − λ) + 4 (2/(1 − λ) + 1) (4/(1 − λ) + 4/(1 − √λ)^3)`.

Also `sum_succ_mul_pow_le` (`∑_{n<M} (n+1) ρ^n ≤ 1/(1 − ρ)^2`) and `sum_dyadic_le`
(`∑_{j<J} 2^j ρ^(2^j − 1) ≤ 1/(1 − ρ)^2`).
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

/-- The constant of the weighted count. -/
def countConst (lam : ℝ) : ℝ :=
  2 / (1 - lam) + 4 * (2 / (1 - lam) + 1) * (4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3)

theorem sum_succ_mul_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℕ) :
    ∑ n ∈ range M, ((n : ℝ) + 1) * ρ ^ n ≤ 1 / (1 - ρ) ^ 2 := by
  have closed : ∀ M : ℕ, (∑ n ∈ range M, ((n : ℝ) + 1) * ρ ^ n) * (1 - ρ) ^ 2
      = 1 - ((M : ℝ) + 1) * ρ ^ M + M * ρ ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
  have hpos : 0 < (1 - ρ) ^ 2 := pow_pos (by linarith) 2
  rw [le_div_iff₀ hpos, closed]
  have hp : 0 ≤ ρ ^ M := pow_nonneg h0 M
  have : (M : ℝ) * ρ ^ (M + 1) ≤ ((M : ℝ) + 1) * ρ ^ M := by
    rw [pow_succ]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [mul_nonneg hM hp, mul_le_mul_of_nonneg_left h1.le (mul_nonneg hM hp)]
  linarith

theorem sum_dyadic_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (J : ℕ) :
    ∑ j ∈ range J, (2 : ℝ) ^ j * ρ ^ (2 ^ j - 1) ≤ 1 / (1 - ρ) ^ 2 := by
  have hinj : Set.InjOn (fun j : ℕ => 2 ^ j - 1) (range J : Set ℕ) := by
    intro a _ b _ h
    have ha := Nat.one_le_two_pow (n := a)
    have hb := Nat.one_le_two_pow (n := b)
    have h' : 2 ^ a = 2 ^ b := by
      have : 2 ^ a - 1 + 1 = 2 ^ b - 1 + 1 := congrArg (· + 1) h
      rwa [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at this
    exact Nat.pow_right_injective le_rfl h'
  have himg : ∑ j ∈ range J, (2 : ℝ) ^ j * ρ ^ (2 ^ j - 1) =
      ∑ n ∈ (range J).image (fun j : ℕ => (2 ^ j - 1 : ℕ)), ((n : ℝ) + 1) * ρ ^ n := by
    rw [Finset.sum_image (f := fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n) hinj]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_sub (Nat.one_le_two_pow (n := j))]
    push_cast
    ring
  rw [himg]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (2 ^ J)) ?_ ?_)
    (sum_succ_mul_pow_le h0 h1 _)
  · intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos j) one_pos)
      (Nat.pow_le_pow_right two_pos (mem_range.mp hj).le))
  · intro n _ _
    exact mul_nonneg (by positivity) (pow_nonneg h0 n)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {A₀ : ι → Finset V} {Γ₀ : ι → Finset (Sym2 V)} {ell0 : ℝ}

/-- A site of degree `d` lies in at most `ℓ₀ d` weighted starts. -/
theorem sum_mem_le (hw : ∀ i, 0 ≤ w i)
    (hinc : ∀ i, ∀ x ∈ A₀ i, ∃ y, G.Adj x y ∧ s(x, y) ∈ Γ₀ i)
    (hmult : ∀ g : Sym2 V, ∑ i, (if g ∈ Γ₀ i then w i else 0) ≤ ell0) (x : V) :
    ∑ i, (if x ∈ A₀ i then w i else 0) ≤ ell0 * deg G x := by
  calc ∑ i, (if x ∈ A₀ i then w i else 0)
      ≤ ∑ i, ∑ y ∈ nbr G x, (if s(x, y) ∈ Γ₀ i then w i else 0) := by
        refine sum_le_sum fun i _ => ?_
        have hnn : ∀ y ∈ nbr G x, (0 : ℝ) ≤ if s(x, y) ∈ Γ₀ i then w i else 0 :=
          fun y _ => by split_ifs <;> simp [hw i]
        by_cases hx : x ∈ A₀ i
        · obtain ⟨y, hy, hyΓ⟩ := hinc i x hx
          rw [ite_eq_left hx]
          calc w i = if s(x, y) ∈ Γ₀ i then w i else 0 := (ite_eq_left hyΓ).symm
            _ ≤ _ := single_le_sum hnn (mem_nbr.mpr hy)
        · rw [ite_eq_right hx]; exact sum_nonneg hnn
    _ = ∑ y ∈ nbr G x, ∑ i, (if s(x, y) ∈ Γ₀ i then w i else 0) := sum_comm
    _ ≤ ∑ _y ∈ nbr G x, ell0 := sum_le_sum fun y _ => hmult _
    _ = ell0 * deg G x := by rw [sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- `∑ᵢ wᵢ ∑_{x ∈ Aᵢ} R_δ(x, u) ≤ ℓ₀/δ`. -/
theorem start_res_le (hdeg : ∀ x, 1 ≤ deg G x) {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 < δ) (u : V)
    (hw : ∀ i, 0 ≤ w i) (hinc : ∀ i, ∀ x ∈ A₀ i, ∃ y, G.Adj x y ∧ s(x, y) ∈ Γ₀ i)
    (hmult : ∀ g : Sym2 V, ∑ i, (if g ∈ Γ₀ i then w i else 0) ≤ ell0) :
    ∑ i, w i * ∑ x ∈ A₀ i, res G lam δ u x ≤ ell0 / δ := by
  have hr := res_nonneg (G := G) hlam hδ hdeg u
  have e : ∑ i, w i * ∑ x ∈ A₀ i, res G lam δ u x =
      ∑ x, res G lam δ u x * ∑ i, (if x ∈ A₀ i then w i else 0) := by
    have e1 : ∀ i, w i * ∑ x ∈ A₀ i, res G lam δ u x =
        ∑ x, (if x ∈ A₀ i then w i * res G lam δ u x else 0) := fun i => by
      rw [mul_sum, ← sum_filter]; congr 1; ext x; simp
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [e]
  calc ∑ x, res G lam δ u x * ∑ i, (if x ∈ A₀ i then w i else 0)
      ≤ ∑ x, res G lam δ u x * (ell0 * deg G x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_mem_le hw hinc hmult x) (hr x)
    _ = ell0 * ∑ x, (deg G x : ℝ) * res G lam δ u x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = ell0 / δ := by rw [sum_deg_mul_res hlam hδ hdeg u]; ring

omit [Fintype V] [DecidableEq V] in
theorem gk_one (r : V → ℝ) (A : Finset V) : gk 1 r A = ∑ x ∈ A, r x := by
  rw [gk, one_pow, one_mul]

/-- The coefficient of stage `j + 1` at a start. -/
theorem stage_coef_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {amax : ℕ} (ha : 1 ≤ amax) (j : ℕ) :
    Real.sqrt lam ^ (2 ^ j * amax + 1) * (Real.sqrt lam)⁻¹ ^ amax / dS' lam amax (j + 1)
      ≤ 4 * amax * ((2 : ℝ) ^ j * Real.sqrt lam ^ (2 ^ j - 1)) / (1 - Real.sqrt lam) := by
  obtain ⟨hρ0, hρ1, -, -, -, -⟩ := sqrt_facts hlam0 hlam1
  rw [show dS' lam amax (j + 1) = Real.sqrt lam * (1 - Real.sqrt lam) / (4 * (hiS amax j : ℝ)) from rfl]
  set ρ := Real.sqrt lam
  have hlo : amax ≤ 2 ^ j * amax := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j)
  have e1 : ρ ^ (2 ^ j * amax + 1) * ρ⁻¹ ^ amax = ρ * ρ ^ (2 ^ j * amax - amax) := by
    have : 2 ^ j * amax + 1 = (2 ^ j * amax - amax) + amax + 1 := by omega
    have hk : ρ ^ amax * ρ⁻¹ ^ amax = 1 := by rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
    rw [this, pow_succ, pow_add]
    linear_combination (ρ ^ (2 ^ j * amax - amax) * ρ) * hk
  have hhi : (0 : ℝ) < (hiS amax j : ℝ) := by exact_mod_cast hiS_pos ha j
  have e2 : ρ * ρ ^ (2 ^ j * amax - amax) / (ρ * (1 - ρ) / (4 * (hiS amax j : ℝ))) =
      4 * (hiS amax j : ℝ) * ρ ^ (2 ^ j * amax - amax) / (1 - ρ) := by
    have : 0 < 1 - ρ := by linarith
    field_simp
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have hexp : 2 ^ j - 1 ≤ 2 ^ j * amax - amax := by
    have : 2 ^ j * amax - amax = (2 ^ j - 1) * amax := by rw [Nat.sub_mul, one_mul]
    rw [this]; exact Nat.le_mul_of_pos_right _ ha
  have hpow : ρ ^ (2 ^ j * amax - amax) ≤ ρ ^ (2 ^ j - 1) := pow_le_pow_of_le_one hρ0.le hρ1.le hexp
  have hh : (hiS amax j : ℝ) = 2 ^ j * amax := by unfold hiS; push_cast; ring
  rw [hh]
  have : (0 : ℝ) ≤ 4 * (2 ^ j * amax) := by positivity
  calc 4 * (2 ^ j * (amax : ℝ)) * ρ ^ (2 ^ j * amax - amax) ≤ 4 * (2 ^ j * amax) * ρ ^ (2 ^ j - 1) :=
        mul_le_mul_of_nonneg_left hpow this
    _ = 4 * amax * (2 ^ j * ρ ^ (2 ^ j - 1)) := by ring

/-- `∑ᵢ wᵢ V_u(startᵢ) ≤ ℓ₀ a_max (4/(1 − λ) + 4/(1 − √λ)^3)`. -/
theorem start_Vu_le (hdeg : ∀ x, 1 ≤ deg G x) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {L amax : ℕ} (ha : 1 ≤ amax) (u : V) (hell0 : 0 ≤ ell0)
    (hw : ∀ i, 0 ≤ w i) (hA1 : ∀ i, 1 ≤ (A₀ i).card) (hAmax : ∀ i, (A₀ i).card ≤ amax)
    (hinc : ∀ i, ∀ x ∈ A₀ i, ∃ y, G.Adj x y ∧ s(x, y) ∈ Γ₀ i)
    (hmult : ∀ g : Sym2 V, ∑ i, (if g ∈ Γ₀ i then w i else 0) ≤ ell0) :
    ∑ i, w i * Vu G lam L amax u (A₀ i, Γ₀ i, (A₀ i).card)
      ≤ ell0 * amax * (4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3) := by
  obtain ⟨hρ0, hρ1, -, -, hκ1, -⟩ := sqrt_facts hlam0 hlam1
  set ρ := Real.sqrt lam with hρ
  set κ := ρ⁻¹
  -- stage 0
  have hW0 : ∀ i, W G lam u (loS amax 0) (hiS amax 0) (dS' lam amax 0) (dS lam amax 0)
      (A₀ i, Γ₀ i, (A₀ i).card) = ∑ x ∈ A₀ i, res G lam (dS lam amax 0) u x := by
    intro i
    rw [W_mid (t := (A₀ i, Γ₀ i, (A₀ i).card))
      (by show ¬ (A₀ i).card ≤ 0; have := hA1 i; omega)
      (by show (A₀ i).card ≤ 2 ^ 0 * amax; simpa using hAmax i), gk_one]
  obtain ⟨-, hd0', hdd0, -, -⟩ := stage_params hlam0 hlam1 ha 0
  have hd0 : 0 < dS lam amax 0 := lt_of_lt_of_le hd0' hdd0
  have hS0 : ∑ i, w i * W G lam u (loS amax 0) (hiS amax 0) (dS' lam amax 0) (dS lam amax 0)
      (A₀ i, Γ₀ i, (A₀ i).card) ≤ ell0 * amax * (4 / (1 - lam)) := by
    simp_rw [hW0]
    refine (start_res_le hdeg hlam0.le hd0 u hw hinc hmult).trans (le_of_eq ?_)
    unfold dS hiS
    have : (0 : ℝ) < 1 - lam := by linarith
    have : (1 : ℝ) ≤ amax := by exact_mod_cast ha
    field_simp
    push_cast
    ring
  -- stages j + 1
  have hWj : ∀ j i, W G lam u (loS amax (j + 1)) (hiS amax (j + 1)) (dS' lam amax (j + 1))
      (dS lam amax (j + 1)) (A₀ i, Γ₀ i, (A₀ i).card)
      ≤ ρ ^ (2 ^ j * amax + 1) * κ ^ amax * ∑ x ∈ A₀ i, res G lam (dS' lam amax (j + 1)) u x := by
    intro j i
    obtain ⟨-, hd', -, -, -⟩ := stage_params hlam0 hlam1 ha (j + 1)
    have hm : (A₀ i).card ≤ loS amax (j + 1) :=
      (hAmax i).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))
    rw [W_lo (t := (A₀ i, Γ₀ i, (A₀ i).card)) hm, gk]
    simp only [loS]
    refine le_of_le_of_eq ?_ (mul_assoc _ _ _).symm
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hκ1 (hAmax i)) (sum_nonneg fun x _ => res_nonneg hlam0.le hd' hdeg u x))
      (pow_nonneg hρ0.le _)
  have hSj : ∀ j, ∑ i, w i * W G lam u (loS amax (j + 1)) (hiS amax (j + 1)) (dS' lam amax (j + 1))
      (dS lam amax (j + 1)) (A₀ i, Γ₀ i, (A₀ i).card)
      ≤ ell0 * (4 * amax * ((2 : ℝ) ^ j * ρ ^ (2 ^ j - 1)) / (1 - ρ)) := by
    intro j
    obtain ⟨-, hd', -, -, -⟩ := stage_params hlam0 hlam1 ha (j + 1)
    set c := ρ ^ (2 ^ j * amax + 1) * κ ^ amax with hc
    have hc0 : 0 ≤ c := mul_nonneg (pow_nonneg hρ0.le _) (pow_nonneg (by positivity) _)
    calc _ ≤ ∑ i, w i * (c * ∑ x ∈ A₀ i, res G lam (dS' lam amax (j + 1)) u x) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hWj j i) (hw i)
      _ = c * ∑ i, w i * ∑ x ∈ A₀ i, res G lam (dS' lam amax (j + 1)) u x := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ c * (ell0 / dS' lam amax (j + 1)) :=
          mul_le_mul_of_nonneg_left (start_res_le hdeg hlam0.le hd' u hw hinc hmult) hc0
      _ = ell0 * (c / dS' lam amax (j + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (stage_coef_le hlam0 hlam1 ha j) hell0
  -- assemble
  have hsplit : ∀ i, Vu G lam L amax u (A₀ i, Γ₀ i, (A₀ i).card) =
      ∑ j ∈ range L, W G lam u (loS amax (j + 1)) (hiS amax (j + 1)) (dS' lam amax (j + 1))
        (dS lam amax (j + 1)) (A₀ i, Γ₀ i, (A₀ i).card)
      + W G lam u (loS amax 0) (hiS amax 0) (dS' lam amax 0) (dS lam amax 0) (A₀ i, Γ₀ i, (A₀ i).card) := by
    intro i
    rw [Vu, Finset.sum_apply, sum_range_succ']
  simp_rw [hsplit, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  have hsumj := sum_le_sum fun j (_ : j ∈ range L) => hSj j
  have hdy := sum_dyadic_le hρ0.le hρ1 L
  have h1ρ : 0 < 1 - ρ := by linarith
  have e : ∑ j ∈ range L, ell0 * (4 * amax * ((2 : ℝ) ^ j * ρ ^ (2 ^ j - 1)) / (1 - ρ))
      = ell0 * (4 * amax) / (1 - ρ) * ∑ j ∈ range L, (2 : ℝ) ^ j * ρ ^ (2 ^ j - 1) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have hcoef : 0 ≤ ell0 * (4 * amax) / (1 - ρ) := div_nonneg (by positivity) h1ρ.le
  have h3 := mul_le_mul_of_nonneg_left hdy hcoef
  have e3 : ell0 * (4 * amax) / (1 - ρ) * (1 / (1 - ρ) ^ 2) = ell0 * amax * (4 / (1 - ρ) ^ 3) := by
    field_simp
  have hj : ∑ j ∈ range L, ∑ i, w i * W G lam u (loS amax (j + 1)) (hiS amax (j + 1))
      (dS' lam amax (j + 1)) (dS lam amax (j + 1)) (A₀ i, Γ₀ i, (A₀ i).card)
      ≤ ell0 * amax * (4 / (1 - ρ) ^ 3) := by
    linarith
  linarith

theorem card_ends_le (f : Sym2 V) : (ends f).card ≤ 2 := by
  induction f using Sym2.ind with
  | _ a b =>
    have : ends s(a, b) ⊆ {a, b} := by
      intro u hu
      simp only [ends, mem_filter, mem_univ, true_and, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> simp
    exact (card_le_card this).trans card_le_two

/-- `∑ᵢ wᵢ Ψ_f(startᵢ) ≤ countConst λ · ℓ₀ a_max`. -/
theorem start_Psi_le (hdeg : ∀ x, 1 ≤ deg G x) {lam mu E : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - Real.sqrt lam) / 2) (hE : 1 ≤ E)
    {L amax : ℕ} (ha : 1 ≤ amax) (f : Sym2 V) (hell0 : 0 ≤ ell0)
    (hw : ∀ i, 0 ≤ w i) (hA1 : ∀ i, 1 ≤ (A₀ i).card) (hAmax : ∀ i, (A₀ i).card ≤ amax)
    (hinc : ∀ i, ∀ x ∈ A₀ i, ∃ y, G.Adj x y ∧ s(x, y) ∈ Γ₀ i)
    (hmult : ∀ g : Sym2 V, ∑ i, (if g ∈ Γ₀ i then w i else 0) ≤ ell0) :
    ∑ i, w i * Psi G lam mu E L amax f (A₀ i, Γ₀ i, (A₀ i).card) ≤ countConst lam * ell0 * amax := by
  obtain ⟨-, -, hα0, -, hα2, hγ0, hγ2⟩ := alphaC_facts hlam0 hlam1 hmu0 hmu hE
  obtain ⟨hρ0, hρ1, -, -, -, -⟩ := sqrt_facts hlam0 hlam1
  set CV := 4 / (1 - lam) + 4 / (1 - Real.sqrt lam) ^ 3 with hCV
  have hCV0 : 0 ≤ CV := by
    have : 0 < 1 - Real.sqrt lam := by linarith
    have : 0 < 1 - lam := by linarith
    positivity
  simp_rw [Psi_apply, mul_add, sum_add_distrib]
  have hchi : ∑ i, w i * (alphaC lam mu E * chi f (A₀ i, Γ₀ i, (A₀ i).card)) ≤ alphaC lam mu E * ell0 := by
    have e : ∀ i, w i * (alphaC lam mu E * chi f (A₀ i, Γ₀ i, (A₀ i).card)) =
        alphaC lam mu E * (if f ∈ Γ₀ i then w i else 0) := fun i => by
      unfold chi; split_ifs <;> simp [mul_comm]
    simp_rw [e]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hmult f) hα0
  have hV : ∑ i, w i * (gammaC lam mu E * ∑ u ∈ ends f, Vu G lam L amax u (A₀ i, Γ₀ i, (A₀ i).card))
      ≤ gammaC lam mu E * (2 * (ell0 * amax * CV)) := by
    have e : ∑ i, w i * (gammaC lam mu E * ∑ u ∈ ends f, Vu G lam L amax u (A₀ i, Γ₀ i, (A₀ i).card)) =
        gammaC lam mu E * ∑ u ∈ ends f, ∑ i, w i * Vu G lam L amax u (A₀ i, Γ₀ i, (A₀ i).card) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc ∑ u ∈ ends f, ∑ i, w i * Vu G lam L amax u (A₀ i, Γ₀ i, (A₀ i).card)
        ≤ ∑ _u ∈ ends f, ell0 * amax * CV :=
          sum_le_sum fun u _ => start_Vu_le hdeg hlam0 hlam1 ha u hell0 hw hA1 hAmax hinc hmult
      _ = (ends f).card * (ell0 * amax * CV) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (ell0 * amax * CV) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast card_ends_le f) ?_
          positivity
  have ha' : (1 : ℝ) ≤ amax := by exact_mod_cast ha
  have h1 : alphaC lam mu E * ell0 ≤ 2 / (1 - lam) * ell0 * amax := by
    have := mul_le_mul_of_nonneg_right hα2 hell0
    have h2 : 0 ≤ 2 / (1 - lam) * ell0 := by
      have : 0 < 1 - lam := by linarith
      positivity
    nlinarith
  have h2 : gammaC lam mu E * (2 * (ell0 * amax * CV)) ≤ 2 * (2 / (1 - lam) + 1) * (2 * (ell0 * amax * CV)) :=
    mul_le_mul_of_nonneg_right hγ2 (by positivity)
  have e : countConst lam * ell0 * amax =
      2 / (1 - lam) * ell0 * amax + 2 * (2 / (1 - lam) + 1) * (2 * (ell0 * amax * CV)) := by
    rw [countConst, hCV]; ring
  rw [e]
  linarith

end StrongKDesign.SetChain
