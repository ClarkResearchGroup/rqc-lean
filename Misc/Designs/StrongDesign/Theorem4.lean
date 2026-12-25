import Misc.Designs.StrongDesign.Theorem4Const

/-!
# Theorem 4: the Lyapunov function and the depth bound for `G`-windows

Section 5 of `Designs/TwoCopies/note/depth_proofs.md`: the Lyapunov function `Ly` on subsets, its properties F0 to F5,
the contraction Lemma 5.7 and the proof of Theorem 4.

`Ly V = 0` if `V` is absorbed, and otherwise the least of `Lam D_o(V)` over `o ∈ V` and `val_r` over those
`r < j₁` for which some ball `B(o, r)` lies in `V`, with `Lam = lam^diam` and `val_r = 2 Lam d₁ (1 - θ_r)`.

## Main results

* `StrongDesign.Thm4.ly_contract` (Lemma 5.7): `E Ly(run B V) ≤ (1 - c) Ly(V)` for a `G`-window `B`.
* `StrongDesign.theorem4 : Theorem4`.
-/

open Finset

noncomputable section

namespace StrongDesign.Thm4

open StrongDesign.Coins

variable {n : ℕ}

/-! ## The generic Lyapunov function -/

open Classical in
/-- The candidate values of the Lyapunov function at `V`. -/
def cand (G : SimpleGraph (Fin n)) (lam Lam : ℝ) (j₁ : ℕ) (val : ℕ → ℝ) (V : Finset (Fin n)) : Finset ℝ :=
  V.image (fun o => Lam * defic lam G o V) ∪
    (((range j₁) ×ˢ (univ : Finset (Fin n))).filter
      (fun p => ∀ z, G.dist p.2 z ≤ p.1 → z ∈ V)).image (fun p => val p.1)

open Classical in
/-- The Lyapunov function. -/
def Ly (G : SimpleGraph (Fin n)) (lam Lam : ℝ) (j₁ : ℕ) (val : ℕ → ℝ) (V : Finset (Fin n)) : ℝ :=
  if h : (cand G lam Lam j₁ val V).Nonempty ∧ ¬ Absorbed V then (cand G lam Lam j₁ val V).min' h.1 else 0

section Generic
variable {G : SimpleGraph (Fin n)} {lam Lam : ℝ} {j₁ : ℕ} {val : ℕ → ℝ} {V : Finset (Fin n)}

theorem mem_cand {x : ℝ} : x ∈ cand G lam Lam j₁ val V ↔
    (∃ o ∈ V, Lam * defic lam G o V = x) ∨
      (∃ r < j₁, ∃ o, (∀ z, G.dist o z ≤ r → z ∈ V) ∧ val r = x) := by
  classical
  unfold cand
  simp only [mem_union, mem_image, mem_filter, mem_product, mem_range, mem_univ, and_true, Prod.exists]
  constructor
  · rintro (h | ⟨r, o, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, h1, o, h2, h3⟩
  · rintro (h | ⟨r, h1, o, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, o, ⟨h1, h2⟩, h3⟩

theorem Ly_absorbed (hV : Absorbed V) : Ly G lam Lam j₁ val V = 0 := by
  simp [Ly, hV]

theorem Ly_spec (hV : ¬ Absorbed V) :
    Ly G lam Lam j₁ val V ∈ cand G lam Lam j₁ val V ∧
      ∀ y ∈ cand G lam Lam j₁ val V, Ly G lam Lam j₁ val V ≤ y := by
  have hne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => hV (Or.inl h)
  obtain ⟨o, ho⟩ := hne
  have hc : (cand G lam Lam j₁ val V).Nonempty := ⟨_, mem_cand.2 (Or.inl ⟨o, ho, rfl⟩)⟩
  unfold Ly
  split_ifs with h
  · exact ⟨min'_mem _ _, fun y hy => min'_le _ _ hy⟩
  · exact absurd ⟨hc, hV⟩ h

theorem Ly_le_D (hV : ¬ Absorbed V) {o : Fin n} (ho : o ∈ V) :
    Ly G lam Lam j₁ val V ≤ Lam * defic lam G o V :=
  (Ly_spec hV).2 _ (mem_cand.2 (Or.inl ⟨o, ho, rfl⟩))

theorem Ly_le_val (hV : ¬ Absorbed V) {r : ℕ} (hr : r < j₁) {o : Fin n}
    (ho : ∀ z, G.dist o z ≤ r → z ∈ V) : Ly G lam Lam j₁ val V ≤ val r :=
  (Ly_spec hV).2 _ (mem_cand.2 (Or.inr ⟨r, hr, o, ho, rfl⟩))

theorem Ly_cases (hV : ¬ Absorbed V) :
    (∃ o ∈ V, Ly G lam Lam j₁ val V = Lam * defic lam G o V) ∨
      (∃ r < j₁, ∃ o, (∀ z, G.dist o z ≤ r → z ∈ V) ∧ Ly G lam Lam j₁ val V = val r) := by
  rcases mem_cand.1 (Ly_spec hV).1 with ⟨o, ho, h⟩ | ⟨r, hr, o, ho, h⟩
  · exact Or.inl ⟨o, ho, h.symm⟩
  · exact Or.inr ⟨r, hr, o, ho, h.symm⟩

theorem Ly_nonneg (hLam : 0 ≤ Lam) (hlam : 0 < lam) (hval : ∀ r < j₁, 0 ≤ val r) :
    0 ≤ Ly G lam Lam j₁ val V := by
  by_cases hV : Absorbed V
  · rw [Ly_absorbed hV]
  · rcases Ly_cases hV with ⟨o, _, h⟩ | ⟨r, hr, o, _, h⟩
    · rw [h]; exact mul_nonneg hLam (defic_nonneg hlam o V)
    · rw [h]; exact hval r hr

theorem le_Ly {m : ℝ} (hV : ¬ Absorbed V) (h1 : ∀ o ∈ V, m ≤ Lam * defic lam G o V)
    (h2 : ∀ r < j₁, m ≤ val r) : m ≤ Ly G lam Lam j₁ val V := by
  rcases Ly_cases hV with ⟨o, ho, h⟩ | ⟨r, hr, o, _, h⟩
  · rw [h]; exact h1 o ho
  · rw [h]; exact h2 r hr

end Generic

/-! ## The parameters -/

/-- Parameters of Theorem 4 with a chosen `j₁`. -/
structure Pm where
  q : ℕ
  Δ : ℕ
  mult : ℕ
  j₁ : ℕ
  hq : 2 ≤ q
  hΔ : 2 ≤ Δ
  hlt : (Δ : ℝ) - 1 < (q : ℝ) ^ 2
  hj : 1 ≤ j₁
  hd : ddf q Δ j₁ ≤ 1 / 2

namespace Pm

variable (P : Pm)

def lam : ℝ := lam4 P.q P.Δ
def pi : ℝ := piN P.q P.Δ P.mult P.j₁
def c : ℝ := cc P.q P.Δ P.mult P.j₁
def d1 : ℝ := ddf P.q P.Δ P.j₁
def th (r : ℕ) : ℝ := theta P.c P.pi r
/-- `val_r = 2 Lam d₁ (1 - θ_r)`. -/
def val (Lam : ℝ) (r : ℕ) : ℝ := 2 * Lam * P.d1 * (1 - P.th r)

theorem lam_gt_one : 1 < P.lam := by
  have := (lam4_facts P.hq P.hΔ P.hlt).1; unfold lam; linarith
theorem lam_gt_pred : (P.Δ : ℝ) - 1 < P.lam := (lam4_facts P.hq P.hΔ P.hlt).2.1
theorem lam_le_Q : P.lam ≤ (P.q : ℝ) ^ 2 := (lam4_facts P.hq P.hΔ P.hlt).2.2.le
theorem lam_pos : 0 < P.lam := by linarith [P.lam_gt_one]
theorem Δ_pos : 1 ≤ P.Δ := by have := P.hΔ; omega
theorem c_pos : 0 < P.c := cc_pos P.hq P.hΔ P.hlt P.hj
theorem c_lt_one : P.c < 1 := cc_lt_one P.hq P.hΔ P.hlt
theorem c_le_rho : P.c ≤ rho P.q P.Δ P.lam := cc_le_rho _ _ _ _
theorem pi_pos : 0 < P.pi := piN_pos P.hq _ _ _
theorem pi_le_one : P.pi ≤ 1 := piN_le_one _ _ _
theorem d1_pos : 0 < P.d1 := ddf_pos P.hq P.hΔ P.hlt _
theorem d1_le_half : P.d1 ≤ 1 / 2 := P.hd
theorem th_nonneg (r : ℕ) : 0 ≤ P.th r := theta_nonneg P.c_pos.le P.pi_pos r
theorem th_succ (r : ℕ) : P.pi * P.th (r + 1) = P.c + P.th r := theta_succ P.pi_pos r
theorem th_le_half {r : ℕ} (hr : r ≤ P.j₁) : P.th r ≤ 1 / 2 :=
  theta_le_half P.c_pos.le P.pi_pos P.pi_le_one P.hj (cc_le_pi _ _ _ _) hr

theorem val_zero {Lam : ℝ} : P.val Lam 0 = 2 * Lam * P.d1 := by
  unfold val th; simp [theta]

theorem val_le_zero {Lam : ℝ} (hLam : 0 ≤ Lam) (r : ℕ) : P.val Lam r ≤ P.val Lam 0 := by
  rw [val_zero]
  unfold val
  have := P.th_nonneg r
  have h : 0 ≤ 2 * Lam * P.d1 := by have := P.d1_pos; positivity
  nlinarith

theorem val_ge {Lam : ℝ} (hLam : 0 ≤ Lam) {r : ℕ} (hr : r ≤ P.j₁) : Lam * P.d1 ≤ P.val Lam r := by
  unfold val
  have := P.th_le_half hr
  have h : 0 ≤ Lam * P.d1 := by have := P.d1_pos; positivity
  nlinarith

end Pm

/-! ## The Lyapunov function of a graph -/

section Main

variable (P : Pm) (G : SimpleGraph (Fin n))

/-- `Lam = lam ^ diam`. -/
def Pm.Lam : ℝ := P.lam ^ G.diam

/-- The Lyapunov function of Section 5. -/
def Pm.Lyap (V : Finset (Fin n)) : ℝ := Ly G P.lam (P.Lam G) P.j₁ (P.val (P.Lam G)) V

theorem Pm.Lam_ge_one : 1 ≤ P.Lam G := one_le_pow₀ P.lam_gt_one.le

variable {P G}

theorem Lyap_nonneg (V : Finset (Fin n)) : 0 ≤ P.Lyap G V := by
  refine Ly_nonneg (by linarith [P.Lam_ge_one G]) P.lam_pos fun r hr => ?_
  have := P.val_ge (by linarith [P.Lam_ge_one G]) (r := r) hr.le
  have h : 0 ≤ P.Lam G * P.d1 := by have := P.d1_pos; have := P.Lam_ge_one G; positivity
  linarith

/-- (F4) -/
theorem Lyap_le_val_zero (hG : G.Connected) (V : Finset (Fin n)) :
    P.Lyap G V ≤ P.val (P.Lam G) 0 := by
  by_cases hV : Absorbed V
  · unfold Pm.Lyap; rw [Ly_absorbed hV]
    rw [Pm.val_zero]
    have := P.d1_pos; have := P.Lam_ge_one G
    positivity
  · have hne : V.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; exact fun h => hV (Or.inl h)
    obtain ⟨o, ho⟩ := hne
    refine Ly_le_val hV (r := 0) (o := o) P.hj ?_
    intro z hz
    have h0 : G.dist o z = 0 := by omega
    rw [hG.dist_eq_zero_iff] at h0
    exact h0 ▸ ho

theorem val_pos {r : ℕ} (hr : r ≤ P.j₁) : 0 < P.val (P.Lam G) r := by
  have := P.val_ge (by linarith [P.Lam_ge_one G]) hr
  have h : 0 < P.Lam G * P.d1 := by have := P.d1_pos; have := P.Lam_ge_one G; positivity
  linarith

/-- (F2) -/
theorem Lyap_le_defic (hG : G.Connected) (o : Fin n) (V : Finset (Fin n)) :
    P.Lyap G V ≤ P.Lam G * defic P.lam G o V := by
  have hLam := P.Lam_ge_one G
  by_cases hV : Absorbed V
  · unfold Pm.Lyap; rw [Ly_absorbed hV]
    exact mul_nonneg (by linarith) (defic_nonneg P.lam_pos o V)
  · by_cases ho : o ∈ V
    · exact (Ly_le_D hV ho : P.Lyap G V ≤ P.Lam G * defic P.lam G o V)
    · have h1 := one_le_defic P.lam_pos (G := G) ho
      have h2 := Lyap_le_val_zero hG (P := P) V
      rw [Pm.val_zero] at h2
      have := P.d1_le_half
      nlinarith

/-- (F5) -/
theorem Lyap_ge (hG : G.Connected) {V : Finset (Fin n)} (hV : ¬ Absorbed V) :
    min 1 (P.Lam G * P.d1) ≤ P.Lyap G V := by
  have hLam := P.Lam_ge_one G
  refine le_Ly hV ?_ ?_
  · intro o _
    have hne : V ≠ Finset.univ := fun h => hV (Or.inr h)
    have h1 := defic_ge_of_ne_univ hG P.lam_gt_one (o := o) hne
    have h2 : P.Lam G * (P.lam ^ G.diam)⁻¹ = 1 := mul_inv_cancel₀ (by have := P.Lam_ge_one G; unfold Pm.Lam at this ⊢; positivity)
    have h3 : 1 ≤ P.Lam G * defic P.lam G o V := by
      calc (1 : ℝ) = P.Lam G * (P.lam ^ G.diam)⁻¹ := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
    exact (min_le_left _ _).trans h3
  · intro r hr
    exact (min_le_right _ _).trans (P.val_ge (by linarith) hr.le)

variable [DecidableRel G.Adj]

/-- (F3) -/
theorem Lyap_le_val (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ P.Δ) {V : Finset (Fin n)}
    {o : Fin n} {r : ℕ} (hr : r ≤ P.j₁) (hV : ∀ z, G.dist o z ≤ r → z ∈ V) :
    P.Lyap G V ≤ P.val (P.Lam G) r := by
  have hLam := P.Lam_ge_one G
  by_cases hA : Absorbed V
  · unfold Pm.Lyap; rw [Ly_absorbed hA]; exact (val_pos hr).le
  · rcases Nat.lt_or_ge r P.j₁ with h | h
    · exact Ly_le_val hA h hV
    · have hr' : r = P.j₁ := le_antisymm hr h
      subst hr'
      have ho : o ∈ V := hV o (by simp)
      have h1 : P.Lyap G V ≤ P.Lam G * defic P.lam G o V := Ly_le_D hA ho
      have h2 : defic P.lam G o V ≤ P.d1 :=
        defic_ball_le hG hdeg P.Δ_pos P.lam_gt_one P.lam_gt_pred hV
      have h3 := P.val_ge (Lam := P.Lam G) (by linarith) (le_refl P.j₁)
      have h4 : P.Lam G * defic P.lam G o V ≤ P.Lam G * P.d1 :=
        mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ P.Lam G)
      exact le_trans h1 (h4.trans h3)

/-- Lemma 5.7: the Lyapunov function contracts over a `G`-window. -/
theorem ly_contract (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ P.Δ) {B : List (Edge n)}
    (hB : IsGWindow G P.mult B) (V : Finset (Fin n)) :
    ex P.q B V (P.Lyap G) ≤ (1 - P.c) * P.Lyap G V := by
  have hLam := P.Lam_ge_one G
  have hLy0 := Lyap_nonneg (P := P) (G := G) V
  by_cases hV : Absorbed V
  · rw [ex_of_absorbed _ _ hV]
    unfold Pm.Lyap at hLy0 ⊢
    rw [Ly_absorbed hV]; simp
  · rcases Ly_cases (G := G) (lam := P.lam) (Lam := P.Lam G) (j₁ := P.j₁) (val := P.val (P.Lam G)) hV with
      ⟨o, ho, h⟩ | ⟨r, hr, o, hbo, h⟩
    · have h1 : ex P.q B V (P.Lyap G) ≤ ex P.q B V (fun D => P.Lam G * defic P.lam G o D) :=
        ex_mono _ _ _ fun D => Lyap_le_defic hG o D
      rw [ex_smul] at h1
      have h2 := contraction hG P.hq hdeg P.Δ_pos P.lam_gt_one P.lam_gt_pred P.lam_le_Q hB ho
      have h3 : P.Lam G * ex P.q B V (defic P.lam G o) ≤
          P.Lam G * ((1 - rho P.q P.Δ P.lam) * defic P.lam G o V) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : P.Lyap G V = P.Lam G * defic P.lam G o V := h
      have h5 := P.c_le_rho
      have h6 : P.Lam G * ((1 - rho P.q P.Δ P.lam) * defic P.lam G o V) =
          (1 - rho P.q P.Δ P.lam) * P.Lyap G V := by rw [h4]; ring
      nlinarith
    · have hr1 : r + 1 ≤ P.j₁ := hr
      have hF : ∀ D : Finset (Fin n), 0 ≤ P.val (P.Lam G) 0 - P.Lyap G D :=
        fun D => sub_nonneg.2 (Lyap_le_val_zero hG D)
      have hc0 : 0 ≤ P.val (P.Lam G) 0 - P.val (P.Lam G) (r + 1) :=
        sub_nonneg.2 (P.val_le_zero (by linarith) _)
      have hc : ∀ D : Finset (Fin n), (∀ z, G.dist o z ≤ r + 1 → z ∈ D) →
          P.val (P.Lam G) 0 - P.val (P.Lam G) (r + 1) ≤ P.val (P.Lam G) 0 - P.Lyap G D := by
        intro D hD
        have := Lyap_le_val hG hdeg hr1 hD (P := P)
        linarith
      have hign := ignition hG hdeg hB hbo hF hc0 hc (q := P.q)
      have hexp : P.mult * (P.Δ * (P.Δ + 1) ^ (r + 1)) ≤ P.mult * (P.Δ * (P.Δ + 1) ^ P.j₁) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hr1))
      have hpi : P.pi ≤ coefP P.q ^ (P.mult * (P.Δ * (P.Δ + 1) ^ (r + 1))) :=
        pow_le_pow_of_le_one (coefP_nonneg _) (coefP_le_one _) hexp
      have hexF : ex P.q B V (fun D => P.val (P.Lam G) 0 - P.Lyap G D) =
          P.val (P.Lam G) 0 - ex P.q B V (P.Lyap G) := by
        have e1 : (fun D => P.val (P.Lam G) 0 - P.Lyap G D) =
            fun D => (fun _ => P.val (P.Lam G) 0) D + (-1) * P.Lyap G D := by
          funext D; ring
        rw [e1, ex_add, ex_const, ex_smul]; ring
      rw [hexF] at hign
      have hA : 0 ≤ 2 * P.Lam G * P.d1 := by have := P.d1_pos; positivity
      have hdiff : P.val (P.Lam G) 0 - P.val (P.Lam G) (r + 1) = 2 * P.Lam G * P.d1 * P.th (r + 1) := by
        rw [Pm.val_zero]; unfold Pm.val; ring
      have hkey : P.pi * (P.val (P.Lam G) 0 - P.val (P.Lam G) (r + 1)) =
          2 * P.Lam G * P.d1 * (P.c + P.th r) := by
        rw [hdiff, ← P.th_succ r]; ring
      have hh : P.Lyap G V = 2 * P.Lam G * P.d1 * (1 - P.th r) := h
      have hmono : P.pi * (P.val (P.Lam G) 0 - P.val (P.Lam G) (r + 1)) ≤
          coefP P.q ^ (P.mult * (P.Δ * (P.Δ + 1) ^ (r + 1))) *
            (P.val (P.Lam G) 0 - P.val (P.Lam G) (r + 1)) :=
        mul_le_mul_of_nonneg_right hpi hc0
      have hv0 : P.val (P.Lam G) 0 = 2 * P.Lam G * P.d1 := Pm.val_zero P
      have ht := P.th_nonneg r
      have hcp := P.c_pos
      nlinarith [mul_nonneg (mul_nonneg hA hcp.le) ht]

/-- Contraction over a concatenation of `G`-windows. -/
theorem ex_flatten_le (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ P.Δ) :
    ∀ (Bs : List (List (Edge n))), (∀ B ∈ Bs, IsGWindow G P.mult B) → ∀ V : Finset (Fin n),
      ex P.q Bs.flatten V (P.Lyap G) ≤ (1 - P.c) ^ Bs.length * P.Lyap G V := by
  intro Bs
  induction Bs with
  | nil => intro _ V; simp
  | cons B Bs ih =>
    intro hBs V
    have hB := hBs B List.mem_cons_self
    have hc0 : 0 ≤ (1 - P.c) ^ Bs.length := pow_nonneg (by linarith [P.c_lt_one]) _
    rw [List.flatten_cons, ex_append]
    calc ex P.q B V (fun V' => ex P.q Bs.flatten V' (P.Lyap G))
        ≤ ex P.q B V (fun V' => (1 - P.c) ^ Bs.length * P.Lyap G V') :=
          ex_mono _ _ _ fun D => ih (fun B' hB' => hBs B' (List.mem_cons_of_mem _ hB')) D
      _ = (1 - P.c) ^ Bs.length * ex P.q B V (P.Lyap G) := ex_smul _ _ _ _ _
      _ ≤ (1 - P.c) ^ Bs.length * ((1 - P.c) * P.Lyap G V) :=
          mul_le_mul_of_nonneg_left (ly_contract hG hdeg hB V) hc0
      _ = (1 - P.c) ^ (B :: Bs).length * P.Lyap G V := by rw [List.length_cons]; ring

end Main

end StrongDesign.Thm4

namespace StrongDesign

open Coins Thm4

theorem theorem4 : Theorem4 := by
  intro q Δ mult hq hΔ hlt _hmult
  obtain ⟨j₁, hj, hd⟩ := exists_j1 hq hΔ hlt
  let P : Pm := ⟨q, Δ, mult, j₁, hq, hΔ, hlt, hj, hd⟩
  refine ⟨P.c, P.c_pos, P.c_lt_one, ?_⟩
  intro n G _ hG hdeg L R S V ⟨Bw, hBw, hS⟩
  have hLam := P.Lam_ge_one G
  have hc1 := P.c_lt_one
  have hX : 0 ≤ (1 - P.c) ^ R := pow_nonneg (by linarith) _
  change alphaFrom q S V ≤ 2 * P.Lam G * (1 - P.c) ^ R
  rw [alphaFrom_eq_ex, hS]
  by_cases hV : Absorbed V
  · rw [ex_of_absorbed _ _ hV]
    simp only [notAbs, hV, ↓reduceIte]
    positivity
  · have hm : 0 < min 1 (P.Lam G * P.d1) :=
      lt_min one_pos (by have := P.d1_pos; positivity)
    set m := min 1 (P.Lam G * P.d1) with hmdef
    have hle : ∀ D : Finset (Fin n), notAbs D ≤ (1 / m) * P.Lyap G D := by
      intro D
      by_cases hD : Absorbed D
      · simp only [notAbs, hD, ↓reduceIte]
        exact mul_nonneg (by positivity) (Lyap_nonneg D)
      · simp only [notAbs, hD, ↓reduceIte]
        have := Lyap_ge (P := P) hG hD
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]
        linarith
    have hfl := ex_flatten_le (P := P) hG hdeg (List.ofFn Bw)
      (by intro B hB; obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hB; exact hBw k) V
    rw [List.length_ofFn] at hfl
    have hv0 := Lyap_le_val_zero (P := P) hG V
    rw [Pm.val_zero] at hv0
    have hfin : 2 * P.Lam G * P.d1 ≤ 2 * P.Lam G * m := by
      have hd1 := P.d1_le_half
      have hd0 := P.d1_pos
      by_cases h1 : 1 ≤ P.Lam G * P.d1
      · rw [hmdef, min_eq_left h1]; nlinarith
      · rw [hmdef, min_eq_right (not_le.1 h1).le]
        have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ P.Lam G) hd0.le)
          (by linarith : (0 : ℝ) ≤ P.Lam G - 1)
        nlinarith
    calc ex q (List.ofFn Bw).flatten V notAbs
        ≤ ex q (List.ofFn Bw).flatten V (fun D => (1 / m) * P.Lyap G D) := ex_mono _ _ _ hle
      _ = (1 / m) * ex q (List.ofFn Bw).flatten V (P.Lyap G) := ex_smul _ _ _ _ _
      _ ≤ (1 / m) * ((1 - P.c) ^ R * P.Lyap G V) :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
      _ ≤ (1 / m) * ((1 - P.c) ^ R * (2 * P.Lam G * m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv0.trans hfin) hX) (by positivity)
      _ = 2 * P.Lam G * (1 - P.c) ^ R := by field_simp

end StrongDesign
