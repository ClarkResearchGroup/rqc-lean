import Misc.Designs.Sharpenings.HubCircuit.ActiveCube

/-!
# One layer in each direction of the cube

Proof of the statement `LineDecay` (`Misc/Designs/Sharpenings/HubCircuit/Defs.lean`): after one layer in each of the `T` directions
of the cube `{0,1}^T`, in any order, from independent sites with random laws, the mean square distance from equilibrium is at most
`Λ (2 κ)^T z`.

The proof is by induction on `T`. The last layer joins the two halves of the cube, which are independent. The size `Theta` of the
coefficients satisfies `Θ ≤ a (Θ₀ + Θ₁) + B Θ₀ Θ₁` with `a` close to `4 ρ⁴` (`Theta_glue_le`), and the means over the random
laws satisfy the same inequality (`mean_pair`).

## Main results

* `mean_Theta_le`: the induction.
* `lineDecay`: the statement `LineDecay`.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Active

/-! ## Numbers -/

theorem step_arith {a B A₀ A₁ X z₀ k : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) (h0' : A₀ ≤ X)
    (h1' : A₁ ≤ X) (hX : X ≤ z₀) (hk : 2 * a + B * z₀ ≤ k) : a * (A₀ + A₁) + B * (A₀ * A₁) ≤ k * X := by
  have hX0 : 0 ≤ X := h0.trans h0'
  have m1 : A₀ * A₁ ≤ X * z₀ := mul_le_mul h0' (h1'.trans hX) h1 hX0
  have m2 : B * (A₀ * A₁) ≤ B * (X * z₀) := mul_le_mul_of_nonneg_left m1 hB
  have m3 : a * (A₀ + A₁) ≤ a * (X + X) := mul_le_mul_of_nonneg_left (add_le_add h0' h1') ha
  have m4 : (2 * a + B * z₀) * X ≤ k * X := mul_le_mul_of_nonneg_right hk hX0
  have m5 : a * (X + X) + B * (X * z₀) = (2 * a + B * z₀) * X := by ring
  linarith only [m2, m3, m4, m5]

/-- The mean over two independent parameters. -/
theorem mean_pair {α β : Type} [Fintype α] [Fintype β] (P₀ G₀ : α → ℝ) (P₁ G₁ : β → ℝ) (a B : ℝ) (h₀ : ∑ u, P₀ u = 1)
    (h₁ : ∑ v, P₁ v = 1) :
    ∑ u : α × β, P₀ u.1 * P₁ u.2 * (a * (G₀ u.1 + G₁ u.2) + B * (G₀ u.1 * G₁ u.2)) =
      a * (∑ u, P₀ u * G₀ u + ∑ v, P₁ v * G₁ v) + B * ((∑ u, P₀ u * G₀ u) * ∑ v, P₁ v * G₁ v) := by
  have e1 : ∑ u : α × β, P₀ u.1 * G₀ u.1 * P₁ u.2 = ∑ u, P₀ u * G₀ u := by
    have h := sum_pair_mul (fun u => P₀ u * G₀ u) P₁
    rw [h₁, mul_one] at h
    exact h
  have e2 : ∑ u : α × β, P₀ u.1 * (P₁ u.2 * G₁ u.2) = ∑ v, P₁ v * G₁ v := by
    have h := sum_pair_mul P₀ fun v => P₁ v * G₁ v
    rw [h₀, one_mul] at h
    exact h
  have e3 : ∑ u : α × β, P₀ u.1 * G₀ u.1 * (P₁ u.2 * G₁ u.2) = (∑ u, P₀ u * G₀ u) * ∑ v, P₁ v * G₁ v :=
    sum_pair_mul (fun u => P₀ u * G₀ u) fun v => P₁ v * G₁ v
  rw [← e3, ← e1, ← e2, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

/-! ## The cube without directions -/

/-- The point of the cube `{0,1}^0`. -/
def pt0 : Cube 0 := fun j => j.elim0

theorem eq_pt0 (i : Cube 0) : i = pt0 := funext fun j => j.elim0

/-- Functions on one point. -/
def constEquiv (X : Type) : X ≃ (Cube 0 → X) where
  toFun c := fun _ => c
  invFun f := f pt0
  left_inv _ := rfl
  right_inv f := funext fun i => congrArg f (eq_pt0 i).symm

theorem sum_cube_zero {X : Type} [Fintype X] (G : (Cube 0 → X) → ℝ) : ∑ f, G f = ∑ c, G fun _ => c :=
  (Equiv.sum_comp (constEquiv X) G).symm

theorem prod_cube_zero (f : Cube 0 → ℝ) : ∏ i, f i = f pt0 :=
  Finset.prod_eq_single pt0 (fun i _ h => absurd (eq_pt0 i) h) fun h => absurd (Finset.mem_univ _) h

theorem deg_cube_zero : deg (fun _ : Cube 0 => true) = 1 := by
  have h : (∑ i : Cube 0, if ((fun _ : Cube 0 => true) i) = true then 1 else 0 : ℕ) =
      if ((fun _ : Cube 0 => true) pt0) = true then 1 else 0 :=
    Finset.sum_eq_single pt0 (fun i _ h => absurd (eq_pt0 i) h) fun h => absurd (Finset.mem_univ _) h
  exact h.trans (ite_eq_left rfl)

theorem Theta_base (C : PairChain) (lam : ℝ) (β : Cube 0 → Bool → ℝ) :
    Theta lam (lineCoef C [] β) = (∑ c, β pt0 c * C.g c) ^ 2 := by
  have h1 : lineCoef C [] β (fun _ => true) = ∑ c, β pt0 c * C.g c := by
    calc lineCoef C [] β (fun _ => true)
        = ∑ c : Bool, (∏ i, β i c) * prodG C (fun _ : Cube 0 => true) (fun _ => c) :=
          sum_cube_zero fun x : Cube 0 → Bool => (∏ i, β i (x i)) * run C [] (prodG C fun _ => true) x
      _ = ∑ c, β pt0 c * C.g c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have h2 : prodG C (fun _ : Cube 0 => true) (fun _ => c) = C.g c :=
            (prod_cube_zero fun _ : Cube 0 => if (true : Bool) = true then C.g c else 1).trans (ite_eq_left rfl)
          rw [h2, prod_cube_zero fun i => β i c]
  have h3 : deg (fun _ : Cube 0 => false) = 0 := deg_zf
  calc Theta lam (lineCoef C [] β)
      = ∑ c : Bool, cw lam (deg fun _ : Cube 0 => c) * lineCoef C [] β (fun _ => c) ^ 2 :=
        sum_cube_zero fun A : Cube 0 → Bool => cw lam (deg A) * lineCoef C [] β A ^ 2
    _ = cw lam (deg fun _ : Cube 0 => true) * lineCoef C [] β (fun _ => true) ^ 2 +
          cw lam (deg fun _ : Cube 0 => false) * lineCoef C [] β (fun _ => false) ^ 2 := Fintype.sum_bool _
    _ = (∑ c, β pt0 c * C.g c) ^ 2 := by
        rw [deg_cube_zero, h3, cw_one, cw_zero, one_mul, zero_mul, add_zero, h1]

/-! ## The last layer -/

variable {T : ℕ}

theorem Theta_glue (C : PairChain) (lam : ℝ) (j : Fin (T + 1)) {M L : List (Cube (T + 1) × Cube (T + 1))}
    (hM : ∀ e ∈ M, e.1 j = e.2 j)
    (hL : IsLayer (fun x : Cube (T + 1) => x j = false) (fun x => Function.update x j true) L)
    (β : Cube (T + 1) → Bool → ℝ) :
    Theta lam (lineCoef C (M ++ L) β) =
      ∑ z : (Cube T → Bool) × (Cube T → Bool), cw lam (deg z.1 + deg z.2) *
        (∑ y : (Cube T → Bool) × (Cube T → Bool), Kp C z y *
          (lineCoef C (half j false M) (fun w => β (ins j false w)) y.1 *
            lineCoef C (half j true M) (fun w => β (ins j true w)) y.2)) ^ 2 := by
  refine (Equiv.sum_comp (glueEquiv Bool j)
    (fun A : Cube (T + 1) → Bool => cw lam (deg A) * lineCoef C (M ++ L) β A ^ 2)).symm.trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  change cw lam (deg (glue j z)) * lineCoef C (M ++ L) β (glue j z) ^ 2 = _
  rw [deg_glue, lineCoef_split C j hM hL β z]

/-- The size of the coefficients at the end, from those of the two halves. -/
theorem Theta_glue_le (C : PairChain) {lam e : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (he : 0 < e) (j : Fin (T + 1))
    {M L : List (Cube (T + 1) × Cube (T + 1))} (hM : ∀ e ∈ M, e.1 j = e.2 j)
    (hL : IsLayer (fun x : Cube (T + 1) => x j = false) (fun x => Function.update x j true) L)
    (β : Cube (T + 1) → Bool → ℝ) (hβ : ∀ i, ∑ c, β i c = 1) :
    Theta lam (lineCoef C (M ++ L) β) ≤
      (1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2 *
          (Theta lam (lineCoef C (half j false M) fun w => β (ins j false w)) +
            Theta lam (lineCoef C (half j true M) fun w => β (ins j true w))) +
        (1 + 1 / e) / lam ^ 2 *
          (Theta lam (lineCoef C (half j false M) fun w => β (ins j false w)) *
            Theta lam (lineCoef C (half j true M) fun w => β (ins j true w))) := by
  rw [Theta_glue C lam j hM hL β]
  refine (merge_bound C h0 h1 he (F₀ := lineCoef C (half j false M) fun w => β (ins j false w))
    (F₁ := lineCoef C (half j true M) fun w => β (ins j true w))
    (lineCoef_zf C (half j false M) (fun w => β (ins j false w)) fun w => hβ _)
    (lineCoef_zf C (half j true M) (fun w => β (ins j true w)) fun w => hβ _)).trans (le_of_eq ?_)
  generalize Theta lam (lineCoef C (half j false M) fun w => β (ins j false w)) = X
  generalize Theta lam (lineCoef C (half j true M) fun w => β (ins j true w)) = Y
  have hl : lam ≠ 0 := h0.ne'
  have h2 : X / lam * (Y / lam) = X * Y / lam ^ 2 := by
    rw [div_mul_div_comm, sq]
  rw [h2]
  ring

/-- The last direction of a sweep. -/
theorem split_last (ds : List (Fin (T + 1))) (hN : ds.Nodup) (hA : ∀ j, j ∈ ds) :
    ∃ (j : Fin (T + 1)) (ds' : List (Fin T)), ds = ds'.map j.succAbove ++ [j] ∧ ds'.Nodup ∧ ∀ i, i ∈ ds' := by
  have hne : ds ≠ [] := by
    intro h
    have h1 := hA 0
    rw [h] at h1
    exact List.not_mem_nil h1
  obtain ⟨L, j, hL⟩ := exists_eq_append_singleton ds hne
  have h1 : (j :: L).Nodup := by
    have h2 : (L ++ [j]).Perm ([j] ++ L) := List.perm_append_comm
    rw [hL] at hN
    exact h2.nodup_iff.1 hN
  obtain ⟨h2, h3⟩ := List.nodup_cons.1 h1
  obtain ⟨ds', hds'⟩ := exists_map_eq j.succAbove L fun y hy =>
    Fin.exists_succAbove_eq fun h : y = j => h2 (h ▸ hy)
  refine ⟨j, ds', by rw [hds', hL], ?_, fun i => ?_⟩
  · rw [← hds'] at h3
    exact List.Nodup.of_map _ h3
  · have h4 := hA (j.succAbove i)
    rw [hL] at h4
    rcases List.mem_append.1 h4 with h5 | h5
    · rw [← hds'] at h5
      obtain ⟨i', hi', h6⟩ := List.mem_map.1 h5
      have h7 : i' = i := Fin.succAbove_right_injective h6
      rw [← h7]
      exact hi'
    · exact absurd (List.mem_singleton.1 h5) (Fin.succAbove_ne j i)

/-! ## The induction -/

/-- **The induction.** The mean size of the coefficients after one layer in each direction. -/
theorem mean_Theta_le (C : PairChain) {k lam e z₀ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (he : 0 < e) (hk0 : 0 ≤ k)
    (hk1 : k ≤ 1)
    (hc : 2 * ((1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2) + (1 + 1 / e) / lam ^ 2 * z₀ ≤ k) (T : ℕ) :
    ∀ (ds : List (Fin T)) (M : List (Cube T × Cube T)), ds.Nodup → (∀ j, j ∈ ds) → CubeSweep ds M →
      ∀ (Ω : Type) [Fintype Ω] (p : Cube T → Ω → ℝ) (b : Cube T → Ω → Bool → ℝ) (z : ℝ),
        (∀ i ω, 0 ≤ p i ω) → (∀ i, ∑ ω, p i ω = 1) → (∀ i ω, ∑ c, b i ω c = 1) →
        (∀ i, ∑ ω, p i ω * (∑ c, b i ω c * C.g c) ^ 2 ≤ z) → z ≤ z₀ →
        ∑ o : Cube T → Ω, (∏ i, p i (o i)) * Theta lam (lineCoef C M fun i => b i (o i)) ≤ k ^ T * z := by
  induction T with
  | zero =>
    intro ds M _ _ hM Ω _ p b z _ _ _ hz _
    have hds : ds = [] := by
      cases ds with
      | nil => rfl
      | cons j ds => exact j.elim0
    subst hds
    have hM' : M = [] := hM
    subst hM'
    rw [pow_zero, one_mul]
    refine le_trans (le_of_eq ?_) (hz pt0)
    calc ∑ o : Cube 0 → Ω, (∏ i, p i (o i)) * Theta lam (lineCoef C [] fun i => b i (o i))
        = ∑ ω, (∏ i, p i ω) * Theta lam (lineCoef C [] fun i => b i ω) :=
          sum_cube_zero fun o : Cube 0 → Ω => (∏ i, p i (o i)) * Theta lam (lineCoef C [] fun i => b i (o i))
      _ = ∑ ω, p pt0 ω * (∑ c, b pt0 ω c * C.g c) ^ 2 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [prod_cube_zero fun i => p i ω, Theta_base C lam fun i => b i ω]
  | succ T ih =>
    intro ds M hN hA hM Ω _ p b z hp0 hp1 hb hz hz0
    obtain ⟨j, ds', hds, hN', hA'⟩ := split_last ds hN hA
    rw [hds] at hM
    obtain ⟨M₁, M₂, hM₁, hM₂, hM12⟩ := (isSweepOf_append (ds'.map j.succAbove) [j] M).1 hM
    have hM₂' : ∃ L M', IsLayer (fun x : Cube (T + 1) => x j = false) (fun x => Function.update x j true) L ∧
        M' = [] ∧ M₂ = L ++ M' := hM₂
    obtain ⟨L, M', hL, hM', hM₂''⟩ := hM₂'
    have hMe : M = M₁ ++ L := by rw [hM12, hM₂'', hM', List.append_nil]
    obtain ⟨hs1, hs2⟩ := sweep_half j ds' M₁ hM₁
    -- the two halves
    obtain ⟨P, hP⟩ : ∃ P : Bool → (Cube T → Ω) → ℝ, ∀ c o, P c o = ∏ w, p (ins j c w) (o w) :=
      ⟨fun c o => ∏ w, p (ins j c w) (o w), fun _ _ => rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : Bool → (Cube T → Ω) → ℝ,
        ∀ c o, G c o = Theta lam (lineCoef C (half j c M₁) fun w => b (ins j c w) (o w)) :=
      ⟨fun c o => Theta lam (lineCoef C (half j c M₁) fun w => b (ins j c w) (o w)), fun _ _ => rfl⟩
    have hP0 : ∀ c o, 0 ≤ P c o := fun c o => by
      rw [hP]
      exact Finset.prod_nonneg fun w _ => hp0 _ _
    have hP1 : ∀ c, ∑ o, P c o = 1 := fun c => by
      calc ∑ o, P c o = ∑ o : Cube T → Ω, ∏ w, p (ins j c w) (o w) := Finset.sum_congr rfl fun o _ => hP c o
        _ = ∏ w, ∑ ω, p (ins j c w) ω := sum_fn_prod fun w ω => p (ins j c w) ω
        _ = 1 := Finset.prod_eq_one fun w _ => hp1 _
    have hG0 : ∀ c o, 0 ≤ G c o := fun c o => by
      rw [hG]
      exact Theta_nonneg h0.le _
    have hzn : 0 ≤ z := by
      refine le_trans ?_ (hz fun _ => false)
      exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp0 (fun _ => false) ω) (sq_nonneg _)
    have hX1 : k ^ T * z ≤ z₀ :=
      (mul_le_of_le_one_left hzn (pow_le_one₀ hk0 hk1)).trans hz0
    have hmean : ∀ c, ∑ o, P c o * G c o ≤ k ^ T * z := fun c => by
      have h2 := ih ds' (half j c M₁) hN' hA' (hs2 c) Ω (fun w => p (ins j c w)) (fun w => b (ins j c w)) z
        (fun w ω => hp0 _ _) (fun w => hp1 _) (fun w ω => hb _ _) (fun w => hz _) hz0
      refine le_trans (le_of_eq ?_) h2
      exact Finset.sum_congr rfl fun o _ => by rw [hP, hG]
    have hmean0 : ∀ c, 0 ≤ ∑ o, P c o * G c o := fun c =>
      Finset.sum_nonneg fun o _ => mul_nonneg (hP0 c o) (hG0 c o)
    -- the last layer
    have hprod : ∀ u : (Cube T → Ω) × (Cube T → Ω), ∏ i, p i (glue j u i) = P false u.1 * P true u.2 := by
      intro u
      rw [prod_halves j fun i => p i (glue j u i), hP, hP]
      refine congrArg₂ (fun r s : ℝ => r * s) (Finset.prod_congr rfl fun w _ => ?_)
        (Finset.prod_congr rfl fun w _ => ?_)
      · rw [glue_false]
      · rw [glue_true]
    have hTh : ∀ u : (Cube T → Ω) × (Cube T → Ω), Theta lam (lineCoef C M fun i => b i (glue j u i)) ≤
        (1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2 * (G false u.1 + G true u.2) +
          (1 + 1 / e) / lam ^ 2 * (G false u.1 * G true u.2) := by
      intro u
      have h2 := Theta_glue_le C h0 h1 he j hs1 hL (fun i => b i (glue j u i)) fun i => hb _ _
      have h3 : (fun w => b (ins j false w) (glue j u (ins j false w))) = fun w => b (ins j false w) (u.1 w) :=
        funext fun w => by rw [glue_false]
      have h4 : (fun w => b (ins j true w) (glue j u (ins j true w))) = fun w => b (ins j true w) (u.2 w) :=
        funext fun w => by rw [glue_true]
      have h5 : Theta lam (lineCoef C (half j false M₁) fun w => b (ins j false w) (glue j u (ins j false w))) =
          G false u.1 := by
        rw [hG]
        exact congrArg (fun β => Theta lam (lineCoef C (half j false M₁) β)) h3
      have h6 : Theta lam (lineCoef C (half j true M₁) fun w => b (ins j true w) (glue j u (ins j true w))) =
          G true u.2 := by
        rw [hG]
        exact congrArg (fun β => Theta lam (lineCoef C (half j true M₁) β)) h4
      rw [hMe, ← h5, ← h6]
      exact h2
    have ha : 0 ≤ (1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2 :=
      mul_nonneg (mul_nonneg (add_nonneg zero_le_one he.le)
        (add_nonneg (mul_nonneg zero_le_two (pow_nonneg C.ρ_nonneg 4)) (mul_nonneg h0.le (sq_nonneg _)))) zero_le_two
    have hB : 0 ≤ (1 + 1 / e) / lam ^ 2 :=
      div_nonneg (add_nonneg zero_le_one (div_nonneg zero_le_one he.le)) (sq_nonneg _)
    calc ∑ o : Cube (T + 1) → Ω, (∏ i, p i (o i)) * Theta lam (lineCoef C M fun i => b i (o i))
        = ∑ u : (Cube T → Ω) × (Cube T → Ω),
            (∏ i, p i (glue j u i)) * Theta lam (lineCoef C M fun i => b i (glue j u i)) :=
          (Equiv.sum_comp (glueEquiv Ω j) fun o : Cube (T + 1) → Ω =>
            (∏ i, p i (o i)) * Theta lam (lineCoef C M fun i => b i (o i))).symm
      _ ≤ ∑ u : (Cube T → Ω) × (Cube T → Ω), P false u.1 * P true u.2 *
            ((1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2 * (G false u.1 + G true u.2) +
              (1 + 1 / e) / lam ^ 2 * (G false u.1 * G true u.2)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [hprod u]
          exact mul_le_mul_of_nonneg_left (hTh u) (mul_nonneg (hP0 _ _) (hP0 _ _))
      _ = (1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2 * (∑ o, P false o * G false o + ∑ o, P true o * G true o) +
            (1 + 1 / e) / lam ^ 2 * ((∑ o, P false o * G false o) * ∑ o, P true o * G true o) :=
          mean_pair (P false) (G false) (P true) (G true) _ _ (hP1 false) (hP1 true)
      _ ≤ k * (k ^ T * z) :=
          step_arith ha hB (hmean0 false) (hmean0 true) (hmean false) (hmean true) hX1 hc
      _ = k ^ (T + 1) * z := by ring

/-! ## The constants -/

theorem const_arith {r d lam e Q z₀ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (hd0 : 0 < d) (hd : d ≤ 1 / 2)
    (hlam : lam = d / 4) (he : e = d / 8) (hQ : 0 < Q) (hz₀ : z₀ = d * lam ^ 2 / Q) :
    2 * ((1 + e) * (2 * r ^ 2 + lam * r) * 2) + Q / lam ^ 2 * z₀ ≤ 2 * ((2 * r) ^ 2 + d) := by
  have hl : lam ≠ 0 := by
    rw [hlam]
    exact (div_pos hd0 (by norm_num)).ne'
  have h1 : Q / lam ^ 2 * z₀ = d := by
    rw [hz₀, div_mul_div_comm, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hl) hQ.ne')]
    ring
  have a0 : r * r ≤ 1 / 2 * (1 / 2) := mul_le_mul hr hr hr0 (by norm_num)
  have a1 : d * r ≤ d * (1 / 2) := mul_le_mul_of_nonneg_left hr hd0.le
  have a2 : d * (r * r) ≤ d * (1 / 2 * (1 / 2)) := mul_le_mul_of_nonneg_left a0 hd0.le
  have a3 : d * (d * r) ≤ d * (1 / 2 * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hd hr hr0 (by norm_num)) hd0.le
  have h2 : 2 * ((1 + e) * (2 * r ^ 2 + lam * r) * 2) =
      8 * r ^ 2 + d * r + d * (r * r) + 1 / 8 * (d * (d * r)) := by
    rw [hlam, he]
    ring
  have h3 : 2 * ((2 * r) ^ 2 + d) = 8 * r ^ 2 + 2 * d := by ring
  rw [h1, h2, h3]
  linarith only [a1, a2, a3, hd0]

/-- The plain sum of the squares of the coefficients of the nonempty sets. -/
theorem sum_erase_sq_le {W : Type} [Fintype W] [DecidableEq W] {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (F : (W → Bool) → ℝ) : ∑ A ∈ Finset.univ.erase (fun _ : W => false), F A ^ 2 ≤ 1 / lam * Theta lam F := by
  have h2 : lam * ∑ A ∈ Finset.univ.erase (fun _ : W => false), F A ^ 2 ≤ Theta lam F := by
    rw [Finset.mul_sum]
    have h4 : ∑ A ∈ Finset.univ.erase (fun _ : W => false), cw lam (deg A) * F A ^ 2 ≤ Theta lam F :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun A : W → Bool => cw lam (deg A) * F A ^ 2)
        (Finset.subset_univ _) fun A _ _ => mul_nonneg (cw_nonneg h0.le (deg A)) (sq_nonneg (F A))
    refine le_trans (Finset.sum_le_sum fun A hA => ?_) h4
    exact mul_le_mul_of_nonneg_right (le_cw h1 (deg_pos (Finset.ne_of_mem_erase hA))) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_one h0.le : (0 : ℝ) ≤ 1 / lam)
  rw [← mul_assoc, one_div_mul_cancel h0.ne', one_mul] at h3
  exact h3

end Active

open Active in
/-- **One layer in each direction of the cube**, in any order. -/
theorem lineDecay (C : PairChain) : LineDecay C := by
  intro κ hκ hκ2
  have hr0 : 0 ≤ C.ρ ^ 2 := sq_nonneg _
  have hr := rho_sq_le C
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = κ - (2 * C.ρ ^ 2) ^ 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact sub_pos.2 hκ
  have hd1 : d ≤ 1 / 2 := by
    rw [hd]
    linarith only [hκ2, sq_nonneg (2 * C.ρ ^ 2)]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = d / 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = d / 8 := ⟨_, rfl⟩
  have hl0 : 0 < lam := by
    rw [hlam]
    linarith only [hd0]
  have hl1 : lam ≤ 1 := by
    rw [hlam]
    linarith only [hd1]
  have he0 : 0 < e := by
    rw [he]
    linarith only [hd0]
  have hQ : 0 < 1 + 1 / e := add_pos zero_lt_one (div_pos zero_lt_one he0)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ, z₀ = d * lam ^ 2 / (1 + 1 / e) := ⟨_, rfl⟩
  have hz₀0 : 0 < z₀ := by
    rw [hz₀]
    exact div_pos (mul_pos hd0 (pow_pos hl0 2)) hQ
  have hc : 2 * ((1 + e) * (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * 2) + (1 + 1 / e) / lam ^ 2 * z₀ ≤ 2 * κ := by
    have h1 := const_arith hr0 hr hd0 hd1 hlam he hQ hz₀
    have h2 : (C.ρ ^ 2) ^ 2 = C.ρ ^ 4 := by ring
    have h3 : (2 * C.ρ ^ 2) ^ 2 + d = κ := by
      rw [hd]
      ring
    rw [h2, h3] at h1
    exact h1
  have hκ0 : 0 ≤ κ := le_trans (sq_nonneg _) hκ.le
  refine ⟨1 / lam, z₀, div_pos zero_lt_one hl0, hz₀0, ?_⟩
  intro T ds M hds hM Ω _ p b z hp0 hp1 hb hz hz0
  have hN : ds.Nodup := hds.nodup_iff.2 (List.nodup_finRange T)
  have hA : ∀ j, j ∈ ds := fun j => hds.mem_iff.2 (List.mem_finRange j)
  have h1 := mean_Theta_le C hl0 hl1 he0 (by linarith only [hκ0] : 0 ≤ 2 * κ) (by linarith only [hκ2] : 2 * κ ≤ 1)
    hc T ds M hN hA hM Ω p b z hp0 hp1 hb hz hz0
  calc ∑ o : Cube T → Ω, (∏ i, p i (o i)) *
        ∑ A ∈ Finset.univ.erase (fun _ : Cube T => false), lineCoef C M (fun i => b i (o i)) A ^ 2
      ≤ ∑ o : Cube T → Ω, 1 / lam * ((∏ i, p i (o i)) * Theta lam (lineCoef C M fun i => b i (o i))) := by
        refine Finset.sum_le_sum fun o _ => ?_
        have h2 := mul_le_mul_of_nonneg_left (sum_erase_sq_le hl0 hl1 (lineCoef C M fun i => b i (o i)))
          (Finset.prod_nonneg fun i _ => hp0 i (o i) : 0 ≤ ∏ i, p i (o i))
        refine h2.trans (le_of_eq ?_)
        ring
    _ = 1 / lam * ∑ o : Cube T → Ω, (∏ i, p i (o i)) * Theta lam (lineCoef C M fun i => b i (o i)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / lam * ((2 * κ) ^ T * z) := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hl0.le)
    _ = 1 / lam * (2 * κ) ^ T * z := by ring

end HubCircuit

end StrongDesign

end
