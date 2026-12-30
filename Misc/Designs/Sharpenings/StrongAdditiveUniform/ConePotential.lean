import Misc.Designs.Sharpenings.StrongAdditiveUniform.ConeState
import Misc.Designs.Sharpenings.StrongAdditiveUniform.LightCone

/-!
# The operator in a light cone

A traceless one-site operator is evolved backwards through the gates of its light cone. We give a component on the set `S` of
sites the weight `∏ v ∈ S, w v`, where `w v` is a power of `q² + 1` that depends on the depth of `v`. A gate with exactly one end
in the cone does not increase the weighted sum of the squared components. So the normalized squared norm is at most
`(q² + 1) ^ (-j)` if every site of the cone has depth at least `j`. The shape of the cone plays no role.

## Main results

* `conePot_gate_le`: one gate;
* `hsN_run_le`: the bound for the operator in the cone;
* `chanList_mul_run`: the evolved product of the operators of different cones is the product of the evolved operators.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd MatchAdd.ConeOp MatchAdd.ConeProd

variable {n q : ℕ}

section Potential

variable {t : ℕ}

theorem depol_empty (hq : 1 ≤ q) (X : SecOp n q t 0 Unit) : depol ∅ X = X := by
  have h : (Finset.univ : Finset (Fin t)) ×ˢ (∅ : Finset (Fin n)) = ∅ := Finset.product_empty _
  show depolC ((Finset.univ : Finset (Fin t)) ×ˢ (∅ : Finset (Fin n))) X = X
  rw [h]
  exact depolC_empty hq X

/-- The sum of the squared components on the subsets of `C`, with a weight for every site. -/
def conePot (w : Fin n → ℝ) (C : Finset (Fin n)) (Y : SecOp n q t 0 Unit) : ℝ :=
  ∑ S ∈ C.powerset, (∏ v ∈ S, w v) * hsN (siteComp S Y)

theorem siteComp_gateCE_of_off (hq : 1 ≤ q) {e : Edge n} {S : Finset (Fin n)} (h₁ : e.1.1 ∉ S) (h₂ : e.1.2 ∉ S)
    (X : SecOp n q t 0 Unit) : siteComp S (gateCE t 0 Unit e X) = siteComp S X := by
  rw [siteComp_apply, siteComp_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [depol_gateCE_of_mem hq (Finset.mem_union_left V (Finset.mem_compl.2 h₁))
    (Finset.mem_union_left V (Finset.mem_compl.2 h₂)) X]

theorem siteComp_eq_zero_of_depol (hq : 1 ≤ q) {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) {W : SecOp n q t 0 Unit}
    (h : depol {v} W = 0) : siteComp S W = 0 := by
  rw [siteComp_apply]
  refine Finset.sum_eq_zero fun V _ => ?_
  rw [depol_eq_zero_of_site hq (Finset.mem_union_left V (Finset.mem_compl.2 hv)) h, smul_zero]

/-- The components of the output that contain an end of the gate come from one component of the input. -/
theorem siteComp_gateCE_eq (hq : 1 ≤ q) {e : Edge n} {a b : Fin n} (he : e.1 = (a, b) ∨ e.1 = (b, a)) {C : Finset (Fin n)}
    (hb : b ∉ C) {Y : SecOp n q t 0 Unit} (hY : depol Cᶜ Y = Y) {R : Finset (Fin n)} (hR : R ⊆ C.erase a) (haC : a ∈ C)
    {S : Finset (Fin n)} (hS : ∀ v, v ≠ a → v ≠ b → (v ∈ S ↔ v ∈ R)) (hSe : a ∈ S ∨ b ∈ S) :
    siteComp S (gateCE t 0 Unit e Y) = siteComp S (gateCE t 0 Unit e (siteComp (insert a R) Y)) := by
  have hY' : Y = ∑ S' ∈ C.powerset, siteComp S' Y := by
    have h := depol_eq_sum_siteComp Cᶜ Y
    rw [compl_compl, hY] at h
    exact h
  have hbR : b ∉ R := fun h => hb (Finset.mem_of_mem_erase (hR h))
  have haR : a ∉ R := fun h => Finset.notMem_erase a C (hR h)
  have h1 : siteComp S (gateCE t 0 Unit e Y) = ∑ S' ∈ C.powerset, siteComp S (gateCE t 0 Unit e (siteComp S' Y)) := by
    conv_lhs => rw [hY']
    rw [map_sum, map_sum]
  rw [h1]
  refine Finset.sum_eq_single_of_mem (insert a R) ?_ fun S' hS' hne => ?_
  · exact Finset.mem_powerset.2 (Finset.insert_subset haC (hR.trans (Finset.erase_subset _ _)))
  have hS'C := Finset.mem_powerset.1 hS'
  have hbS' : b ∉ S' := fun h => hb (hS'C h)
  by_cases c1 : ∃ v, v ∈ S' ∧ v ∉ S ∧ v ≠ a
  · obtain ⟨v, v1, v2, v3⟩ := c1
    have v4 : v ≠ b := fun h => hbS' (by rw [← h]; exact v1)
    have he' := edge_notMem (V := {v}) he (fun h => v3 (Finset.mem_singleton.1 h).symm)
      fun h => v4 (Finset.mem_singleton.1 h).symm
    refine siteComp_eq_zero_of_depol hq v2 ?_
    rw [depol_gateCE_of_disjoint he'.1 he'.2, depol_siteComp_eq_zero hq v1, map_zero]
  by_cases c2 : ∃ v, v ∈ S ∧ v ∉ S' ∧ v ≠ a ∧ v ≠ b
  · obtain ⟨v, v1, v2, v3, v4⟩ := c2
    have he' := edge_notMem (V := {v}) he (fun h => v3 (Finset.mem_singleton.1 h).symm)
      fun h => v4 (Finset.mem_singleton.1 h).symm
    have h2 : gateCE t 0 Unit e (siteComp S' Y) = depol {v} (gateCE t 0 Unit e (siteComp S' Y)) := by
      rw [depol_gateCE_of_disjoint he'.1 he'.2, depol_siteComp_of_disjoint hq (Finset.disjoint_singleton_right.2 v2)]
    rw [h2]
    exact siteComp_depol_eq_zero hq v1 _
  -- the two sets agree away from `a`
  have h3 : ∀ v, v ≠ a → (v ∈ S' ↔ v ∈ R) := by
    intro v hva
    by_cases hvb : v = b
    · rw [hvb]
      exact ⟨fun h => absurd h hbS', fun h => absurd h hbR⟩
    · rw [← hS v hva hvb]
      exact ⟨fun h => Classical.byContradiction fun h' => c1 ⟨v, h, h', hva⟩,
        fun h => Classical.byContradiction fun h' => c2 ⟨v, h, h', hva, hvb⟩⟩
  have haS' : a ∉ S' := by
    intro h
    refine hne (Finset.ext fun v => ?_)
    by_cases hva : v = a
    · rw [hva]
      exact ⟨fun _ => Finset.mem_insert_self a R, fun _ => h⟩
    · rw [h3 v hva, Finset.mem_insert, or_iff_right hva]
  have hd : Disjoint S' ({a, b} : Finset (Fin n)) :=
    Finset.disjoint_insert_right.2 ⟨haS', Finset.disjoint_singleton_right.2 hbS'⟩
  have he' := edge_mem (V := {a, b}) he (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have h4 : gateCE t 0 Unit e (siteComp S' Y) = siteComp S' Y := by
    have h := gateCE_depol_of_mem hq he'.1 he'.2 (siteComp S' Y)
    rwa [depol_siteComp_of_disjoint hq hd] at h
  have h5 : S ≠ S' := by
    rintro rfl
    exact hSe.elim haS' hbS'
  rw [h4, siteComp_siteComp hq, ite_eq_right h5]

/-- **One gate** with one end in the cone does not increase the weighted sum, if the new weights are at most `1` and at most
`q² + 1` times the weight of the end in the cone. -/
theorem conePot_gate_le (hq : 2 ≤ q) {e : Edge n} {a b : Fin n} (he : e.1 = (a, b) ∨ e.1 = (b, a)) {C : Finset (Fin n)}
    (ha : a ∈ C) (hb : b ∉ C) {Y : SecOp n q t 0 Unit} (hY : depol Cᶜ Y = Y) {w w' : Fin n → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hw' : ∀ v, 0 ≤ w' v) (h1 : w' b ≤ 1) (hv : ∀ v ∈ C, v ≠ a → w' v = w v) (hwa : w' a ≤ ((q : ℝ) ^ 2 + 1) * w a)
    (hwb : w' b ≤ ((q : ℝ) ^ 2 + 1) * w a) : conePot w' (insert b C) (gateCE t 0 Unit e Y) ≤ conePot w C Y := by
  have hq1 : 1 ≤ q := by omega
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C.erase a := ⟨_, rfl⟩
  have ha0 : a ∉ C₀ := by
    rw [hC₀]
    exact Finset.notMem_erase a C
  have hCe : C = insert a C₀ := by
    rw [hC₀]
    exact (Finset.insert_erase ha).symm
  have e1 : conePot w C Y = ∑ R ∈ C₀.powerset, ((∏ v ∈ R, w v) * hsN (siteComp R Y) +
      (∏ v ∈ insert a R, w v) * hsN (siteComp (insert a R) Y)) := by
    unfold conePot
    rw [hCe, Finset.sum_powerset_insert ha0, ← Finset.sum_add_distrib]
  obtain ⟨X, hX⟩ : ∃ X, X = gateCE t 0 Unit e Y := ⟨_, rfl⟩
  have e2 : conePot w' (insert b C) X = ∑ R ∈ C₀.powerset, (((∏ v ∈ R, w' v) * hsN (siteComp R X) +
      (∏ v ∈ insert a R, w' v) * hsN (siteComp (insert a R) X)) +
        ((∏ v ∈ insert b R, w' v) * hsN (siteComp (insert b R) X) +
          (∏ v ∈ insert b (insert a R), w' v) * hsN (siteComp (insert b (insert a R)) X))) := by
    unfold conePot
    rw [Finset.sum_powerset_insert hb, hCe, Finset.sum_powerset_insert ha0, Finset.sum_powerset_insert ha0,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [← hX, e1, e2]
  refine Finset.sum_le_sum fun R hR => ?_
  have hRC : R ⊆ C.erase a := by
    rw [← hC₀]
    exact Finset.mem_powerset.1 hR
  have haR : a ∉ R := fun h => ha0 (Finset.mem_powerset.1 hR h)
  have hbR : b ∉ R := fun h => hb (Finset.mem_of_mem_erase (hRC h))
  have hbaR : b ∉ insert a R := fun h => (Finset.mem_insert.1 h).elim (fun h => hab h.symm) hbR
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ v ∈ R, w v := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact Finset.prod_nonneg fun v _ => hw v
  have hP' : ∏ v ∈ R, w' v = P := by
    rw [hP]
    exact Finset.prod_congr rfl fun v hvR =>
      hv v (Finset.mem_of_mem_erase (hRC hvR)) (Finset.ne_of_mem_erase (hRC hvR))
  rw [Finset.prod_insert haR, Finset.prod_insert haR, Finset.prod_insert hbR, Finset.prod_insert hbaR,
    Finset.prod_insert haR, hP', ← hP]
  have heR := edge_notMem he haR hbR
  have f0 : siteComp R X = siteComp R Y := by
    rw [hX]
    exact siteComp_gateCE_of_off hq1 heR.1 heR.2 Y
  -- the components with an end of the gate
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = siteComp (insert a R) Y := ⟨_, rfl⟩
  have f1 : siteComp (insert a R) X = siteComp (insert a R) (gateCE t 0 Unit e Z) := by
    rw [hX, hZ]
    exact siteComp_gateCE_eq hq1 he hb hY hRC ha (fun v h _ => by rw [Finset.mem_insert, or_iff_right h])
      (Or.inl (Finset.mem_insert_self a R))
  have f2 : siteComp (insert b R) X = siteComp (insert b R) (gateCE t 0 Unit e Z) := by
    rw [hX, hZ]
    exact siteComp_gateCE_eq hq1 he hb hY hRC ha (fun v _ h => by rw [Finset.mem_insert, or_iff_right h])
      (Or.inr (Finset.mem_insert_self b R))
  have f3 : siteComp (insert b (insert a R)) X = siteComp (insert b (insert a R)) (gateCE t 0 Unit e Z) := by
    rw [hX, hZ]
    exact siteComp_gateCE_eq hq1 he hb hY hRC ha
      (fun v h h' => by rw [Finset.mem_insert, or_iff_right h', Finset.mem_insert, or_iff_right h])
      (Or.inr (Finset.mem_insert_self b _))
  have g1 : hsN (gateCE t 0 Unit e Z) ≤ 1 / ((q : ℝ) ^ 2 + 1) * hsN Z := by
    rw [hZ]
    exact hsN_gateCE_le_of_oneSite hq he (depol_siteComp_eq_zero hq1 (Finset.mem_insert_self a R) Y)
      (depol_siteComp_of_disjoint hq1 (Finset.disjoint_singleton_right.2 hbaR) Y)
  have g2 : hsN (siteComp (insert a R) (gateCE t 0 Unit e Z)) + (hsN (siteComp (insert b R) (gateCE t 0 Unit e Z)) +
      hsN (siteComp (insert b (insert a R)) (gateCE t 0 Unit e Z))) ≤ hsN (gateCE t 0 Unit e Z) := by
    have h2 := hsN_depol_eq_sum_siteComp hq1 ∅ (gateCE t 0 Unit e Z)
    rw [depol_empty hq1] at h2
    have n1 : insert a R ∉ ({insert b R, insert b (insert a R)} : Finset (Finset (Fin n))) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hbaR (by rw [h]; exact Finset.mem_insert_self b R)
      · exact hbaR (by rw [Finset.mem_singleton.1 h]; exact Finset.mem_insert_self b _)
    have n2 : insert b R ∉ ({insert b (insert a R)} : Finset (Finset (Fin n))) := by
      intro h
      have h3 : a ∈ insert b R := by
        rw [Finset.mem_singleton.1 h]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self a R)
      exact (Finset.mem_insert.1 h3).elim hab haR
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg
      (s := {insert a R, insert b R, insert b (insert a R)}) (t := (∅ᶜ : Finset (Fin n)).powerset)
      (f := fun S => hsN (siteComp S (gateCE t 0 Unit e Z)))
      (fun S _ => Finset.mem_powerset.2 fun v _ => Finset.mem_compl.2 (Finset.notMem_empty v)) fun S _ _ => hsN_nonneg _
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton, ← h2] at h3
    exact h3
  rw [f0, f1, f2, f3, ← hZ]
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = hsN (siteComp (insert a R) (gateCE t 0 Unit e Z)) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = hsN (siteComp (insert b R) (gateCE t 0 Unit e Z)) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = hsN (siteComp (insert b (insert a R)) (gateCE t 0 Unit e Z)) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by
    rw [hA₁]
    exact hsN_nonneg _
  have hA₂0 : 0 ≤ A₂ := by
    rw [hA₂]
    exact hsN_nonneg _
  have hA₃0 : 0 ≤ A₃ := by
    rw [hA₃]
    exact hsN_nonneg _
  rw [← hA₁, ← hA₂, ← hA₃] at g2 ⊢
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((q : ℝ) ^ 2 + 1) * w a := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg hq2.le (hw a)
  rw [← hc] at hwa hwb
  have k1 : w' a * P * A₁ ≤ c * P * A₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwa hP0) hA₁0
  have k2 : w' b * P * A₂ ≤ c * P * A₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwb hP0) hA₂0
  have k3 : w' b * (w' a * P) * A₃ ≤ c * P * A₃ := by
    refine mul_le_mul_of_nonneg_right ?_ hA₃0
    exact (mul_le_of_le_one_left (mul_nonneg (hw' a) hP0) h1).trans (mul_le_mul_of_nonneg_right hwa hP0)
  have k4 : c * P * (A₁ + (A₂ + A₃)) ≤ w a * P * hsN Z := by
    refine (mul_le_mul_of_nonneg_left (g2.trans g1) (mul_nonneg hc0 hP0)).trans (le_of_eq ?_)
    rw [hc]
    field_simp
  linarith only [k1, k2, k3, k4]

end Potential

/-! ## The operator of one cone -/

section Run

variable {p p' : ℕ}

/-- The weight of a site of depth `d`. -/
def depthWt (q j d : ℕ) : ℝ := (1 / ((q : ℝ) ^ 2 + 1)) ^ (j - d)

theorem depthWt_nonneg (q j d : ℕ) : 0 ≤ depthWt q j d := by
  unfold depthWt
  positivity

theorem depthWt_le_one (q j d : ℕ) : depthWt q j d ≤ 1 := by
  refine pow_le_one₀ (by positivity) ?_
  rw [div_le_one (by positivity)]
  linarith only [sq_nonneg (q : ℝ)]

theorem depthWt_succ_le (q j d : ℕ) : depthWt q j (d + 1) ≤ ((q : ℝ) ^ 2 + 1) * depthWt q j d := by
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  unfold depthWt
  rcases Nat.lt_or_ge d j with h | h
  · have e : j - d = j - (d + 1) + 1 := by omega
    rw [e, pow_succ' (1 / ((q : ℝ) ^ 2 + 1)) (j - (d + 1)), ← mul_assoc, mul_one_div_cancel hq2.ne', one_mul]
  · have e1 : j - (d + 1) = 0 := by omega
    have e2 : j - d = 0 := by omega
    rw [e1, e2, pow_zero, mul_one]
    linarith only [sq_nonneg (q : ℝ)]

open ConeSt

/-- The support and the weighted sum through all gates. -/
theorem conePot_run_le (hq : 2 ≤ q) (j : ℕ) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) (l : List (Edge n)) :
    ∀ (σ : ConeSt n) (X : SecOp n q p p' Unit), i ∉ (run B σ l).dead → ActsOn p p' Unit (σ.c i) X →
      ActsOn p p' Unit ((run B σ l).c i) (chanList p p' Unit l X) ∧
        conePot (fun v => depthWt q j ((run B σ l).d v)) ((run B σ l).c i) (pT (chanList p p' Unit l X)) ≤
          conePot (fun v => depthWt q j (σ.d v)) (σ.c i) (pT X) := by
  have hq1 : 1 ≤ q := by omega
  induction l with
  | nil => exact fun σ X _ hX => ⟨hX, le_rfl⟩
  | cons e l ih =>
    intro σ X hd hX
    rw [run_cons] at hd ⊢
    rw [chanList_cons]
    have hd' : i ∉ (step B σ e).dead := fun h => hd (dead_subset_run B l _ h)
    by_cases hm : σ.Meets e i
    · obtain ⟨a, b, he, ha, hb, hc, da, db, dv⟩ := exists_ends hi hd' hm
      have hb1 : b ∉ σ.c i := fun h' => hb (mem_cov hi h')
      have hb2 : b ∈ (step B σ e).c i := by
        rw [hc]
        exact Finset.mem_insert_self b _
      have ha2 : a ∈ (step B σ e).c i := subset_step B σ e i ha
      have hX' : ActsOn p p' Unit ((step B σ e).c i) (gateCE p p' Unit e X) :=
        actsOn_gateCE hq1 (actsOn_mono hq1 (subset_step B σ e i) hX) (Or.inl (edge_mem he ha2 hb2))
      obtain ⟨h1, h2⟩ := ih (step B σ e) (gateCE p p' Unit e X) hd hX'
      refine ⟨h1, h2.trans ?_⟩
      have hY : depol (σ.c i)ᶜ (pT X) = pT X := by rw [← pT_depW, (actsOn_iff_depW hq1).1 hX]
      rw [pT_gateCE, hc]
      refine conePot_gate_le hq he ha hb1 hY (fun v => depthWt_nonneg q j _) (fun v => depthWt_nonneg q j _)
        (depthWt_le_one q j _) (fun v hv hva => ?_) ?_ ?_
      · have hvb : v ≠ b := fun h => hb1 (by rw [← h]; exact hv)
        rw [dv v hva hvb]
      · rw [da]
        exact depthWt_succ_le q j _
      · rw [db]
        exact depthWt_succ_le q j _
    · have m1 : e.1.1 ∉ σ.c i := fun h => hm (Or.inl h)
      have m2 : e.1.2 ∉ σ.c i := fun h => hm (Or.inr h)
      rw [gateCE_of_actsOn hq1 hX m1 m2]
      have hc := step_c_of_not (B := B) hm
      obtain ⟨h1, h2⟩ := ih (step B σ e) X hd (by rw [hc]; exact hX)
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      rw [hc]
      refine Finset.sum_congr rfl fun S hS => ?_
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvc := Finset.mem_powerset.1 hS hv
      have h3 : (step B σ e).d v = σ.d v :=
        ite_eq_right fun h => h.1.elim (fun h => m1 (by rw [← h]; exact hvc)) fun h => m2 (by rw [← h]; exact hvc)
      exact congrArg (depthWt q j) h3

/-- **The operator of a good cone** has the normalized squared norm `(q² + 1) ^ (-j)`. -/
theorem hsN_run_le (hq : 2 ≤ q) (j : ℕ) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) (l : List (Edge n))
    (hd : i ∉ (run B (start n) l).dead) (hj : ∀ v ∈ (run B (start n) l).c i, j ≤ (run B (start n) l).d v)
    {E : SecOp n q p p' Unit} (hE : SiteTester n q p p' i E) :
    ActsOn p p' Unit ((run B (start n) l).c i) (chanList p p' Unit l E) ∧
      hsN (chanList p p' Unit l E) ≤ (1 / ((q : ℝ) ^ 2 + 1)) ^ j * Fintype.card (PReg n q p p' × Unit) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨h1, h2⟩ := conePot_run_le hq j hi l (start n) E hd hE.acts
  refine ⟨h1, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (run B (start n) l).c i := ⟨_, rfl⟩
  rw [← hC] at h1 h2 hj
  have e1 : conePot (fun v => depthWt q j ((run B (start n) l).d v)) C (pT (chanList p p' Unit l E)) =
      hsN (chanList p p' Unit l E) := by
    have h3 := hsN_depol_eq_sum_siteComp hq1 Cᶜ (pT (chanList p p' Unit l E))
    rw [← pT_depW, (actsOn_iff_depW hq1).1 h1, hsN_pT, compl_compl] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun S hS => ?_
    have h4 : ∏ v ∈ S, depthWt q j ((run B (start n) l).d v) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      unfold depthWt
      rw [Nat.sub_eq_zero_of_le (hj v (Finset.mem_powerset.1 hS hv)), pow_zero]
    rw [h4, one_mul]
  have e2 : conePot (fun v => depthWt q j ((start n).d v)) ((start n).c i) (pT E) ≤
      (1 / ((q : ℝ) ^ 2 + 1)) ^ j * hsN E := by
    have h3 := hsN_depol_eq_sum_siteComp hq1 ({i} : Finset (Fin n))ᶜ (pT E)
    rw [← pT_depW, (actsOn_iff_depW hq1).1 hE.acts, hsN_pT, compl_compl] at h3
    have h5 : siteComp ∅ (pT E) = 0 := by
      have b1 : (pT E).trace = E.trace := Equiv.sum_comp (splitPA n q p p' Unit) fun v => E v v
      rw [siteComp_apply, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
        Finset.compl_empty, Finset.union_empty, Ops.depol_univ_eq, b1, hE.trace_eq, mul_zero, zero_smul]
    have h6 : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
      ext S
      rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    have h7 : (∅ : Finset (Fin n)) ∉ ({{i}} : Finset (Finset (Fin n))) := fun h =>
      Finset.singleton_ne_empty i (Finset.mem_singleton.1 h).symm
    have h8 : hsN (0 : SecOp n q (p + p') 0 Unit) = 0 := by simp [hsN]
    rw [h6, Finset.sum_insert h7, Finset.sum_singleton, h5, h8, zero_add] at h3
    show ∑ S ∈ ({i} : Finset (Fin n)).powerset, (∏ v ∈ S, depthWt q j 0) * hsN (siteComp S (pT E)) ≤ _
    rw [h6, Finset.sum_insert h7, Finset.sum_singleton, h5, h8, mul_zero, zero_add, Finset.prod_singleton, ← h3]
    exact le_rfl
  rw [e1] at h2
  exact (h2.trans e2).trans (mul_le_mul_of_nonneg_left (hsN_siteTester_le hE) (by positivity))

/-- **Different cones.** An operator on the cone of a site that stays alive and an operator on the other cones evolve
independently. -/
theorem chanList_mul_run (hq : 1 ≤ q) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) {U : Finset (Fin n)} (hU : U ⊆ B)
    (hiU : i ∉ U) (l : List (Edge n)) : ∀ (σ : ConeSt n), Inv B σ → i ∉ (run B σ l).dead →
      ∀ X Y : SecOp n q p p' Unit, ActsOn p p' Unit (σ.c i) X → ActsOn p p' Unit (U.biUnion σ.c) Y →
        chanList p p' Unit l (X * Y) = chanList p p' Unit l X * chanList p p' Unit l Y := by
  induction l with
  | nil => exact fun _ _ _ _ _ _ _ => rfl
  | cons e l ih =>
    intro σ hσ hd X Y hX hY
    rw [run_cons] at hd
    have hd' : i ∉ (step B σ e).dead := fun h => hd (dead_subset_run B l _ h)
    have hd0 : i ∉ σ.dead := fun h => hd' (dead_subset_step B σ e h)
    have hF := isCondExp_gateCE (q := q) p p' Unit e
    have hmono : U.biUnion σ.c ⊆ U.biUnion (step B σ e).c := Finset.biUnion_mono fun j _ => subset_step B σ e j
    rw [chanList_cons, chanList_cons, chanList_cons]
    by_cases hm : σ.Meets e i
    · obtain ⟨a, b, he, ha, hb, hc, -⟩ := exists_ends hi hd' hm
      have ha' : a ∉ U.biUnion σ.c := fun h => by
        obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.1 h
        exact Finset.disjoint_left.1 (hσ i hi hd0 j (hU hj) fun h => hiU (by rw [← h]; exact hj)) ha hj'
      have hb' : b ∉ U.biUnion σ.c := fun h => by
        obtain ⟨j, hj, hj'⟩ := Finset.mem_biUnion.1 h
        exact hb (mem_cov (hU hj) hj')
      have he' := edge_notMem he ha' hb'
      have h2 : gateCE p p' Unit e Y = Y := gateCE_of_actsOn hq hY he'.1 he'.2
      have h3 := hF.mul_right X Y
      rw [h2] at h3 ⊢
      rw [h3]
      refine ih _ (hσ.step e) hd _ _ ?_ (actsOn_mono hq hmono hY)
      have hb2 : b ∈ (step B σ e).c i := by
        rw [hc]
        exact Finset.mem_insert_self b _
      exact actsOn_gateCE hq (actsOn_mono hq (subset_step B σ e i) hX)
        (Or.inl (edge_mem he (subset_step B σ e i ha) hb2))
    · have h2 : gateCE p p' Unit e X = X := gateCE_of_actsOn hq hX (fun h => hm (Or.inl h)) fun h => hm (Or.inr h)
      have h3 := hF.mul_left X Y
      rw [h2] at h3 ⊢
      rw [h3]
      refine ih _ (hσ.step e) hd _ _ (by rw [step_c_of_not hm]; exact hX) ?_
      by_cases hj : ∃ j ∈ U, σ.Meets e j
      · obtain ⟨j, hjU, hj⟩ := hj
        have hsub : (step B σ e).c j ⊆ U.biUnion (step B σ e).c := Finset.subset_biUnion_of_mem (step B σ e).c hjU
        have h4 := step_c_of_meets (B := B) hj
        refine actsOn_gateCE hq (actsOn_mono hq hmono hY) (Or.inl ⟨hsub ?_, hsub ?_⟩)
        · rw [h4]
          exact Finset.mem_insert_self _ _
        · rw [h4]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have h5 : ∀ v, (v = e.1.1 ∨ v = e.1.2) → v ∉ U.biUnion σ.c := by
          intro v hv h
          obtain ⟨j, hjU, hj'⟩ := Finset.mem_biUnion.1 h
          exact hj ⟨j, hjU, hv.elim (fun h => Or.inl (by rw [← h]; exact hj')) fun h => Or.inr (by rw [← h]; exact hj')⟩
        rw [gateCE_of_actsOn hq hY (h5 _ (Or.inl rfl)) (h5 _ (Or.inr rfl))]
        exact actsOn_mono hq hmono hY

end Run

end StrongKDesign.UnifAdd

end
