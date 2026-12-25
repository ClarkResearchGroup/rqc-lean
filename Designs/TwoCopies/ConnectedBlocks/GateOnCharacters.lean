import Designs.TwoCopies.ConnectedBlocks.SetPartitions
import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement

/-!
# Gates on characters (Step 1 of the sketch)
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- The character `χ_T`. -/
def charF (T : Finset (Fin n)) (x : Config n) : ℝ := ∏ i ∈ T, spin (x i)

/-- The edge `h` has exactly one endpoint in `T`. -/
def Crosses (T : Finset (Fin n)) (h : Fin n × Fin n) : Prop := ¬ (h.1 ∈ T ↔ h.2 ∈ T)

instance (T : Finset (Fin n)) (h : Fin n × Fin n) : Decidable (Crosses T h) := by
  unfold Crosses; infer_instance

/-- `η = 2q/(q²+1)`. -/
def eta (q : ℝ) : ℝ := 2 * q / (q ^ 2 + 1)

/-- The set `T` after site `u` copies the membership of `v`. -/
def pullback (T : Finset (Fin n)) (u v : Fin n) : Finset (Fin n) :=
  univ.filter (fun i => relabel u v i ∈ T)

/-- A single-site factor of `π`. -/
def siteW (q : ℝ) (b : Bool) : ℝ := (1 + spin b / q) / 2

theorem siteW_true {q : ℝ} (hq : 1 < q) : siteW q true = (q + 1) / (2 * q) := by
  have : q ≠ 0 := by linarith
  simp only [siteW, spin, ite_true]
  field_simp

theorem siteW_false {q : ℝ} (hq : 1 < q) : siteW q false = (q - 1) / (2 * q) := by
  have : q ≠ 0 := by linarith
  simp only [siteW, spin, Bool.false_eq_true, ite_false]
  field_simp
  ring

theorem siteW_pos {q : ℝ} (hq : 1 < q) (b : Bool) : 0 < siteW q b := by
  have h0 : 0 < q := by linarith
  cases b
  · rw [siteW_false hq]
    exact div_pos (by linarith) (by linarith)
  · rw [siteW_true hq]
    exact div_pos (by linarith) (by linarith)

theorem piWeight_pos {q : ℝ} (hq : 1 < q) (x : Config n) : 0 < piWeight q x :=
  Finset.prod_pos fun i _ => siteW_pos hq (x i)

/-- Split the two sites `u`, `v` out of a product. -/
private lemma prod_split (s : Finset (Fin n)) (f : Fin n → ℝ) {u v : Fin n} (h : u ≠ v) :
    ∏ i ∈ s, f i = (if u ∈ s then f u else 1) * (if v ∈ s then f v else 1) *
      ∏ i ∈ (s.erase u).erase v, f i := by
  have hu : ∏ i ∈ s, f i = (if u ∈ s then f u else 1) * ∏ i ∈ s.erase u, f i := by
    split_ifs with h1
    · exact (Finset.mul_prod_erase s f h1).symm
    · rw [Finset.erase_eq_of_notMem h1, one_mul]
  have hmem : v ∈ s.erase u ↔ v ∈ s := by simp [Finset.mem_erase, h.symm]
  have hv : ∏ i ∈ s.erase u, f i =
      (if v ∈ s then f v else 1) * ∏ i ∈ (s.erase u).erase v, f i := by
    split_ifs with h1
    · exact (Finset.mul_prod_erase _ f (hmem.2 h1)).symm
    · rw [Finset.erase_eq_of_notMem (fun h2 => h1 (hmem.1 h2)), one_mul]
  rw [hu, hv, mul_assoc]

theorem flip_fst (e : Gate n) (x : Config n) : e.flip x e.fst = !x e.fst := by
  simp [Gate.flip]

theorem flip_snd (e : Gate n) (x : Config n) : e.flip x e.snd = !x e.snd := by
  simp [Gate.flip]

theorem flip_rest (e : Gate n) (x : Config n) (s : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ (s.erase e.fst).erase e.snd) : e.flip x i = x i := by
  simp only [Finset.mem_erase] at hi
  simp [Gate.flip, hi.1, hi.2.1]

theorem flip_flip (e : Gate n) (x : Config n) : e.flip (e.flip x) = x := by
  funext k
  by_cases h : k = e.fst ∨ k = e.snd <;> simp [Gate.flip, h]

theorem flip_comm (e e' : Gate n) (x : Config n) : e.flip (e'.flip x) = e'.flip (e.flip x) := by
  funext k
  by_cases h : k = e.fst ∨ k = e.snd <;> by_cases h' : k = e'.fst ∨ k = e'.snd <;> simp [Gate.flip, h, h']

theorem spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

theorem piWeight_split (q : ℝ) (e : Gate n) (x : Config n) :
    piWeight q x = siteW q (x e.fst) * siteW q (x e.snd) *
      ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) := by
  have := prod_split univ (fun i => siteW q (x i)) e.ne
  simpa [piWeight, siteW] using this

theorem piWeight_split_flip (q : ℝ) (e : Gate n) (x : Config n) :
    piWeight q (e.flip x) = siteW q (!x e.fst) * siteW q (!x e.snd) *
      ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) := by
  rw [piWeight_split q e (e.flip x), flip_fst, flip_snd]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [flip_rest e x _ hi]

theorem charF_split (T : Finset (Fin n)) (x : Config n) {u v : Fin n} (h : u ≠ v) :
    charF T x = (if u ∈ T then spin (x u) else 1) * (if v ∈ T then spin (x v) else 1) *
      charF ((T.erase u).erase v) x :=
  prod_split T (fun i => spin (x i)) h

theorem charF_flip_rest (e : Gate n) (T : Finset (Fin n)) (x : Config n) :
    charF ((T.erase e.fst).erase e.snd) (e.flip x) = charF ((T.erase e.fst).erase e.snd) x :=
  Finset.prod_congr rfl fun i hi => by rw [flip_rest e x _ hi]

private lemma mem_pullback (T : Finset (Fin n)) (u v i : Fin n) :
    i ∈ pullback T u v ↔ relabel u v i ∈ T :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

private lemma mem_pullback_left (T : Finset (Fin n)) (u v : Fin n) :
    u ∈ pullback T u v ↔ v ∈ T := by
  rw [mem_pullback, relabel, Function.update_self]

private lemma mem_pullback_right (T : Finset (Fin n)) {u v : Fin n} (h : u ≠ v) :
    v ∈ pullback T u v ↔ v ∈ T := by
  rw [mem_pullback, relabel, Function.update_of_ne h.symm, id]

private lemma pullback_erase (T : Finset (Fin n)) (u v : Fin n) :
    ((pullback T u v).erase u).erase v = (T.erase u).erase v := by
  ext i
  simp only [Finset.mem_erase, pullback, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [relabel, Function.update_of_ne h2] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [relabel, Function.update_of_ne h2]
    exact h3

theorem mulVec_gate (q : ℝ) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    (gateKernel q e).mulVec f x =
      (piWeight q x * f x + piWeight q (e.flip x) * f (e.flip x)) /
        (piWeight q x + piWeight q (e.flip x)) := by
  simp only [Matrix.mulVec, dotProduct, gateKernel, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The two-site computation behind `gate_char`. -/
private lemma gate_alg {q : ℝ} (hq : 1 < q) {R : ℝ} (Z : ℝ) (hR : 0 < R) (s t : Bool)
    (a b : Prop) [Decidable a] [Decidable b] (c : ℝ) (h1 : (a ↔ b) → c = 1)
    (h2 : ¬ (a ↔ b) → c = eta q) :
    (siteW q s * siteW q t * R *
          ((if a then spin s else 1) * (if b then spin t else 1) * Z) +
        siteW q (!s) * siteW q (!t) * R *
          ((if a then spin (!s) else 1) * (if b then spin (!t) else 1) * Z)) /
        (siteW q s * siteW q t * R + siteW q (!s) * siteW q (!t) * R) =
      c * (((if b then spin s else 1) * (if b then spin t else 1) * Z +
        (if a then spin s else 1) * (if a then spin t else 1) * Z) / 2) := by
  have hden : siteW q s * siteW q t * R + siteW q (!s) * siteW q (!t) * R ≠ 0 := by
    have := siteW_pos hq s
    have := siteW_pos hq t
    have := siteW_pos hq (!s)
    have := siteW_pos hq (!t)
    positivity
  rw [div_eq_iff hden]
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hT := siteW_true hq
  have hF := siteW_false hq
  by_cases ha : a <;> by_cases hb : b
  · rw [h1 (by simp [ha, hb])]
    cases s <;> cases t <;>
      simp only [ha, hb, ite_true, Bool.not_true, Bool.not_false, hT, hF, spin,
        Bool.false_eq_true, ite_false] <;> ring
  · rw [h2 (by simp [ha, hb])]
    cases s <;> cases t <;>
      simp only [ha, hb, ite_true, ite_false, Bool.not_true, Bool.not_false, hT, hF, spin,
        Bool.false_eq_true, eta] <;> field_simp <;> ring
  · rw [h2 (by simp [ha, hb])]
    cases s <;> cases t <;>
      simp only [ha, hb, ite_true, ite_false, Bool.not_true, Bool.not_false, hT, hF, spin,
        Bool.false_eq_true, eta] <;> field_simp <;> ring
  · rw [h1 (by simp [ha, hb])]
    simp only [ha, hb, ite_false]
    ring

/-- Equation (char) of the sketch, averaged over the two copy directions. -/
theorem gate_char {q : ℝ} (hq : 1 < q) (e : Gate n) (T : Finset (Fin n)) (x : Config n) :
    (gateKernel q e).mulVec (charF T) x =
      (if Crosses T (e.fst, e.snd) then eta q else 1) *
        ((charF (pullback T e.fst e.snd) x + charF (pullback T e.snd e.fst) x) / 2) := by
  have hne := e.ne
  have hR : 0 < ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW q (x i) :=
    Finset.prod_pos fun i _ => siteW_pos hq (x i)
  have hf : charF T (e.flip x) =
      (if e.fst ∈ T then spin (!x e.fst) else 1) * (if e.snd ∈ T then spin (!x e.snd) else 1) *
        charF ((T.erase e.fst).erase e.snd) x := by
    rw [charF_split T _ hne, flip_fst, flip_snd, charF_flip_rest]
  have hp1 : charF (pullback T e.fst e.snd) x =
      (if e.snd ∈ T then spin (x e.fst) else 1) * (if e.snd ∈ T then spin (x e.snd) else 1) *
        charF ((T.erase e.fst).erase e.snd) x := by
    rw [charF_split _ x hne, pullback_erase]
    simp only [mem_pullback_left, mem_pullback_right T hne]
  have hp2 : charF (pullback T e.snd e.fst) x =
      (if e.fst ∈ T then spin (x e.fst) else 1) * (if e.fst ∈ T then spin (x e.snd) else 1) *
        charF ((T.erase e.fst).erase e.snd) x := by
    rw [charF_split _ x hne.symm, pullback_erase, Finset.erase_right_comm]
    simp only [mem_pullback_left, mem_pullback_right T hne.symm]
    ring
  rw [mulVec_gate, piWeight_split q e x, piWeight_split_flip q e x, hf, charF_split T x hne,
    hp1, hp2]
  exact gate_alg hq _ hR _ _ _ _ _ (fun h => by simp [Crosses, h])
    (fun h => by have hc : Crosses T (e.fst, e.snd) := h; simp [hc])

theorem indicator_expansion (τ y : Config n) :
    (2 : ℝ) ^ n * (if y = τ then 1 else 0) = ∑ T : Finset (Fin n), charF T τ * charF T y := by
  have h : ∑ T : Finset (Fin n), charF T τ * charF T y =
      ∏ i, (1 + spin (τ i) * spin (y i)) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun T _ => Finset.prod_mul_distrib.symm
  rw [h]
  split_ifs with hy
  · subst hy
    have : ∀ i, 1 + spin (y i) * spin (y i) = 2 := fun i => by
      cases y i <;> norm_num [spin]
    simp [this]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    have : 1 + spin (τ i) * spin (y i) = 0 := by
      revert hi
      cases y i <;> cases τ i <;> norm_num [spin]
    rw [mul_zero, Finset.prod_eq_zero (Finset.mem_univ i) this]

private lemma gate_stationary {q : ℝ} (hq : 1 < q) (e : Gate n) (τ : Config n) :
    ∑ σ, piWeight q σ * gateKernel q e σ τ = piWeight q τ := by
  have hiff : ∀ σ, τ = e.flip σ ↔ σ = e.flip τ := fun σ =>
    ⟨fun h => by rw [h, flip_flip], fun h => by rw [h, flip_flip]⟩
  have hden : piWeight q τ + piWeight q (e.flip τ) ≠ 0 :=
    (add_pos (piWeight_pos hq _) (piWeight_pos hq _)).ne'
  simp only [gateKernel, mul_add, mul_ite, mul_zero, hiff, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, flip_flip]
  rw [add_comm (piWeight q (e.flip τ)) (piWeight q τ)]
  field_simp

/-- `π` is stationary for `P_S`. -/
theorem sched_stationary {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (τ : Config n) :
    ∑ σ, piWeight q σ * schedKernel q S σ τ = piWeight q τ := by
  induction S generalizing τ with
  | nil =>
    simp [schedKernel, Matrix.one_apply]
  | cons e S ih =>
    have hk : schedKernel q (e :: S) = gateKernel q e * schedKernel q S := by
      simp [schedKernel]
    rw [hk]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ ρ, ∑ σ, piWeight q σ * (gateKernel q e σ ρ * schedKernel q S ρ τ) =
        piWeight q ρ * schedKernel q S ρ τ := fun ρ => by
      rw [← gate_stationary hq e ρ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by ring
    simp only [this]
    exact ih τ

private lemma parity_flip (e : Gate n) (x : Config n) : parity (e.flip x) = parity x := by
  have hsplit : ∀ y : Config n, parity y = spin (y e.fst) * spin (y e.snd) *
      ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, spin (y i) := fun y => by
    have := prod_split univ (fun i => spin (y i)) e.ne
    simpa [parity] using this
  rw [hsplit (e.flip x), hsplit x, flip_fst, flip_snd, spin_not, spin_not, neg_mul_neg]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [flip_rest e x _ hi]

private lemma gate_parity (q : ℝ) (e : Gate n) {σ τ : Config n} (h : parity σ ≠ parity τ) :
    gateKernel q e σ τ = 0 := by
  have h1 : τ ≠ σ := fun h' => h (by rw [h'])
  have h2 : τ ≠ e.flip σ := fun h' => h (by rw [h', parity_flip])
  simp [gateKernel, h1, h2]

/-- `P_S` preserves `χ`. -/
theorem sched_parity {q : ℝ} (_hq : 1 < q) (S : List (Gate n)) {σ τ : Config n}
    (h : parity σ ≠ parity τ) : schedKernel q S σ τ = 0 := by
  induction S generalizing σ with
  | nil =>
    have hne : σ ≠ τ := fun h' => h (by rw [h'])
    simp [schedKernel, Matrix.one_apply_ne hne]
  | cons e S ih =>
    have hk : schedKernel q (e :: S) = gateKernel q e * schedKernel q S := by
      simp [schedKernel]
    rw [hk, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases hρ : parity σ = parity ρ
    · rw [ih (hρ ▸ h), mul_zero]
    · rw [gate_parity q e hρ, zero_mul]

end BlockEquilibration
