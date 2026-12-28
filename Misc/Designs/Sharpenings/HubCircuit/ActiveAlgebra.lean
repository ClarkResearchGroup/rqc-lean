import Misc.Designs.Sharpenings.HubCircuit.Defs

/-!
# One layer of gates in the basis of products of `1` and `g`

Part of the proof of `LineDecay` (`Misc/Designs/Sharpenings/HubCircuit/Defs.lean`). In the basis `g^s ⊗ g^t` the mean over one
gate is the matrix `pm`, an orthogonal projection (`pm_symm`, `pm_idem`). A layer of gates acts on the pairs `w : W`; its matrix is
the product `Kp`. If the two halves of the sites are independent, with coefficients `F₀` and `F₁`, the coefficients after the
layer are `∑ y, Kp z y * (F₀ y.1 * F₁ y.2)`.

The size of the coefficients is measured by `Theta lam F`, the sum of `F A ^ 2` over the nonempty sets `A`, with weight `1` if
`A` has one element and weight `lam` otherwise.

## Main results

* `K_g1`: the mean of `g^a ⊗ g^b` after one gate.
* `sum_sq_le_of_proj`: a symmetric idempotent kernel does not increase the sum of squares.
* `half_bound`: the coefficients that are nontrivial in one half only are multiplied by at most `2 ρ⁴ + lam ρ²`.
* `merge_bound`: the bound for one layer.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Active

theorem eq_true_of_ne {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem or_eq_false {a b : Bool} (h : false = (a || b)) : a = false ∧ b = false := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

theorem false_ne : ¬((false : Bool) = true) := by decide

/-! ## One gate -/

/-- `g^a` at the label `b`. -/
def g1 (C : PairChain) (a b : Bool) : ℝ := if a then C.g b else 1

/-- `1` at `(0, 0)` and `0` otherwise. -/
def e0 (a b : Bool) : ℝ := if a then 0 else (if b then 0 else 1)

/-- The coefficients `(ρ, ρ, τ)` on `(1, 0)`, `(0, 1)`, `(1, 1)`. -/
def pmG (C : PairChain) (a b : Bool) : ℝ := if a then (if b then C.τ else C.ρ) else (if b then C.ρ else 0)

/-- The matrix of a gate in the basis `g^s ⊗ g^t`. -/
def pm (C : PairChain) (a b s t : Bool) : ℝ := e0 a b * e0 s t + pmG C a b * pmG C s t

/-- The mean of `g^a ⊗ g^b` after one gate. -/
theorem K_g1 (C : PairChain) (a b x y : Bool) :
    ∑ a', ∑ b', C.K x y a' b' * (g1 C a a' * g1 C b b') = ∑ s, ∑ t, pm C a b s t * (g1 C s x * g1 C t y) := by
  have h0 := C.K_sum x y
  have h1 := C.K_left x y
  have h2 := C.K_right x y
  have h3 := C.K_both x y
  simp only [Fintype.sum_bool] at h0 h1 h2 h3
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool, g1, pm, e0, pmG, Bool.false_eq_true, ite_true, ite_false]
  · linear_combination h0
  · linear_combination h2
  · linear_combination h1
  · linear_combination h3

theorem pm_symm (C : PairChain) (a b s t : Bool) : pm C a b s t = pm C s t a b := by
  unfold pm
  ring

theorem pm_idem (C : PairChain) (a b a' b' : Bool) : ∑ s, ∑ t, pm C a b s t * pm C s t a' b' = pm C a b a' b' := by
  unfold pm
  generalize e0 a b = A
  generalize pmG C a b = G
  generalize e0 a' b' = A'
  generalize pmG C a' b' = G'
  simp only [Fintype.sum_bool, e0, pmG, Bool.false_eq_true, ite_true, ite_false]
  linear_combination (G * G') * C.norm_eq

theorem rho_sq_le (C : PairChain) : C.ρ ^ 2 ≤ 1 / 2 := by
  linarith only [C.norm_eq, sq_nonneg C.τ]

/-- The matrix of a gate for functions that are constant in one of the two arguments. -/
def hk (C : PairChain) (a b s : Bool) : ℝ := if s then C.ρ * pmG C a b else e0 a b

theorem pm_false_right (C : PairChain) (a b s : Bool) : pm C a b s false = hk C a b s := by
  unfold pm hk
  generalize e0 a b = A
  generalize pmG C a b = G
  cases s <;> simp only [e0, pmG, Bool.false_eq_true, ite_true, ite_false] <;> ring

theorem pm_false_left (C : PairChain) (a b s : Bool) : pm C a b false s = hk C a b s := by
  unfold pm hk
  generalize e0 a b = A
  generalize pmG C a b = G
  cases s <;> simp only [e0, pmG, Bool.false_eq_true, ite_true, ite_false] <;> ring

theorem hk_zero (C : PairChain) {a b s : Bool} (h : s ≠ (a || b)) : hk C a b s = 0 := by
  cases a <;> cases b <;> cases s <;> first | exact absurd rfl h | simp [hk, e0, pmG]

theorem sum_hk_sq (C : PairChain) (s : Bool) : ∑ a, ∑ b, hk C a b s ^ 2 = if s then C.ρ ^ 2 else 1 := by
  cases s <;> simp only [Fintype.sum_bool, hk, e0, pmG, Bool.false_eq_true, ite_true, ite_false]
  · ring
  · linear_combination C.ρ ^ 2 * C.norm_eq

/-- `0` at `(1, 1)` and `1` otherwise. -/
def nb (a b : Bool) : ℝ := if a then (if b then 0 else 1) else 1

theorem nb_nonneg (a b : Bool) : 0 ≤ nb a b := by
  cases a <;> cases b <;> simp [nb]

theorem sum_nb_hk_sq (C : PairChain) (s : Bool) :
    ∑ a, ∑ b, nb a b * hk C a b s ^ 2 = if s then 2 * C.ρ ^ 4 else 1 := by
  cases s <;> simp only [Fintype.sum_bool, nb, hk, e0, pmG, Bool.false_eq_true, ite_true, ite_false] <;> ring

/-! ## Sums of squares -/

/-- A symmetric idempotent kernel does not increase the sum of squares. -/
theorem sum_sq_le_of_proj {Z : Type*} [Fintype Z] (K : Z → Z → ℝ) (hs : ∀ z y, K z y = K y z)
    (hi : ∀ z z', ∑ y, K z y * K y z' = K z z') (v : Z → ℝ) : ∑ z, (∑ y, K z y * v y) ^ 2 ≤ ∑ z, v z ^ 2 := by
  obtain ⟨P, hP⟩ : ∃ P : Z → ℝ, ∀ z, P z = ∑ y, K z y * v y := ⟨fun z => ∑ y, K z y * v y, fun _ => rfl⟩
  have h2 : ∀ y, ∑ z, K y z * P z = P y := by
    intro y
    calc ∑ z, K y z * P z = ∑ z, ∑ x, K y z * K z x * v x := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hP z, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x, ∑ z, K y z * K z x * v x := Finset.sum_comm
      _ = ∑ x, K y x * v x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul, hi]
      _ = P y := (hP y).symm
  have h1 : ∑ z, P z ^ 2 = ∑ y, P y * v y := by
    calc ∑ z, P z ^ 2 = ∑ z, ∑ y, K y z * P z * v y := by
          refine Finset.sum_congr rfl fun z _ => ?_
          have h3 : P z ^ 2 = P z * ∑ y, K z y * v y := by rw [← hP z, sq]
          rw [h3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hs z y]
          ring
      _ = ∑ y, ∑ z, K y z * P z * v y := Finset.sum_comm
      _ = ∑ y, P y * v y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_mul, h2]
  have h4 : 0 ≤ ∑ z, (v z - P z) ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
  have h5 : ∑ z, (v z - P z) ^ 2 = ∑ z, v z ^ 2 - 2 * ∑ z, P z * v z + ∑ z, P z ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h6 : ∑ z, (∑ y, K z y * v y) ^ 2 = ∑ z, P z ^ 2 := Finset.sum_congr rfl fun z _ => by rw [hP z]
  rw [h6]
  linarith only [h1, h4, h5]

theorem sq_sum_single {ι : Type*} [Fintype ι] (f : ι → ℝ) (i₀ : ι) (h : ∀ i, i ≠ i₀ → f i = 0) :
    (∑ i, f i) ^ 2 = ∑ i, f i ^ 2 := by
  have h1 : ∑ i, f i = f i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hi => h i hi) fun h' => absurd (Finset.mem_univ i₀) h'
  have h2 : ∑ i, f i ^ 2 = f i₀ ^ 2 :=
    Finset.sum_eq_single i₀ (fun i _ hi => by rw [h i hi]; norm_num) fun h' => absurd (Finset.mem_univ i₀) h'
  rw [h1, h2]

/-! ## Sums over functions -/

section Functions

variable {W : Type} [Fintype W] [DecidableEq W]

theorem sum_fn_prod {β : Type} [Fintype β] (f : W → β → ℝ) : ∑ a : W → β, ∏ w, f w (a w) = ∏ w, ∑ s, f w s := by
  classical
  have h := Finset.prod_univ_sum (fun _ : W => (Finset.univ : Finset β)) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem sum_pair_prod (f : W → Bool → Bool → ℝ) :
    ∑ y : (W → Bool) × (W → Bool), ∏ w, f w (y.1 w) (y.2 w) = ∏ w, ∑ s, ∑ t, f w s t := by
  have h : ∀ a : W → Bool, ∑ b : W → Bool, ∏ w, f w (a w) (b w) = ∏ w, ∑ t, f w (a w) t := fun a =>
    sum_fn_prod fun w t => f w (a w) t
  calc ∑ y : (W → Bool) × (W → Bool), ∏ w, f w (y.1 w) (y.2 w)
      = ∑ a : W → Bool, ∑ b : W → Bool, ∏ w, f w (a w) (b w) := Fintype.sum_prod_type _
    _ = ∑ a : W → Bool, ∏ w, ∑ t, f w (a w) t := Finset.sum_congr rfl fun a _ => h a
    _ = ∏ w, ∑ s, ∑ t, f w s t := sum_fn_prod fun w s => ∑ t, f w s t

theorem sum_pair_mul {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ) :
    ∑ u : α × β, f u.1 * g u.2 = (∑ a, f a) * ∑ b, g b := by
  calc ∑ u : α × β, f u.1 * g u.2 = ∑ a, ∑ b, f a * g b := Fintype.sum_prod_type _
    _ = ∑ a, f a * ∑ b, g b := Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ a, f a) * ∑ b, g b := (Finset.sum_mul _ _ _).symm

/-- The function `false`, the indicator of the empty set. -/
abbrev zf (W : Type) : W → Bool := fun _ => false

omit [Fintype W] [DecidableEq W] in
theorem exists_true_of_ne {a : W → Bool} (h : a ≠ zf W) : ∃ w, a w = true := by
  obtain ⟨w, hw⟩ := Function.ne_iff.1 h
  exact ⟨w, eq_true_of_ne hw⟩

/-! ### The number of elements -/

/-- The number of elements of the set with indicator `a`. -/
def deg (a : W → Bool) : ℕ := ∑ w, if a w then 1 else 0

omit [DecidableEq W] in
theorem prod_ite_eq_pow (c : ℝ) (a : W → Bool) : ∏ w, (if a w then c else 1) = c ^ deg a := by
  unfold deg
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun w _ => by cases a w <;> simp

omit [DecidableEq W] in
theorem deg_zf : deg (zf W) = 0 := by
  unfold deg
  exact Finset.sum_eq_zero fun w _ => ite_eq_right false_ne

omit [DecidableEq W] in
theorem one_le_deg {a : W → Bool} {w : W} (h : a w = true) : 1 ≤ deg a := by
  have h1 : (if a w then 1 else 0 : ℕ) ≤ ∑ v, if a v then 1 else 0 :=
    Finset.single_le_sum (f := fun v => (if a v then 1 else 0 : ℕ)) (fun i _ => Nat.zero_le _) (Finset.mem_univ w)
  have h2 : (if a w then 1 else 0 : ℕ) = 1 := ite_eq_left h
  exact h2.symm.trans_le h1

omit [DecidableEq W] in
theorem deg_pos {a : W → Bool} (h : a ≠ zf W) : 1 ≤ deg a := by
  obtain ⟨w, hw⟩ := exists_true_of_ne h
  exact one_le_deg hw

omit [DecidableEq W] in
theorem deg_or_le (z : (W → Bool) × (W → Bool)) : deg (fun w => z.1 w || z.2 w) ≤ deg z.1 + deg z.2 := by
  unfold deg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  change (if (z.1 w || z.2 w) = true then 1 else 0 : ℕ) ≤
    (if z.1 w = true then 1 else 0 : ℕ) + (if z.2 w = true then 1 else 0 : ℕ)
  cases z.1 w <;> cases z.2 w <;> simp

/-! ### The weight of a set -/

/-- The weight of a set with `d` elements. -/
def cw (lam : ℝ) (d : ℕ) : ℝ := if d = 0 then 0 else (if d = 1 then 1 else lam)

theorem cw_zero (lam : ℝ) : cw lam 0 = 0 := by simp [cw]

theorem cw_one (lam : ℝ) : cw lam 1 = 1 := by simp [cw]

theorem cw_of_two_le (lam : ℝ) {d : ℕ} (h : 1 < d) : cw lam d = lam := by
  unfold cw
  rw [ite_eq_right (by omega : ¬d = 0), ite_eq_right (by omega : ¬d = 1)]

theorem cw_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (d : ℕ) : 0 ≤ cw lam d := by
  unfold cw
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact h0

theorem cw_le_one {lam : ℝ} (h1 : lam ≤ 1) (d : ℕ) : cw lam d ≤ 1 := by
  unfold cw
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact h1

theorem le_cw {lam : ℝ} (h1 : lam ≤ 1) {d : ℕ} (hd : 1 ≤ d) : lam ≤ cw lam d := by
  unfold cw
  rw [ite_eq_right (by omega : ¬d = 0)]
  split_ifs
  · exact h1
  · exact le_rfl

omit [DecidableEq W] in
theorem cw_le {lam : ℝ} (h0 : 0 ≤ lam) (z : (W → Bool) × (W → Bool)) :
    cw lam (deg z.1 + deg z.2) ≤ lam + ∏ w, nb (z.1 w) (z.2 w) := by
  have hp : 0 ≤ ∏ w, nb (z.1 w) (z.2 w) := Finset.prod_nonneg fun w _ => nb_nonneg _ _
  rcases Nat.lt_or_ge 1 (deg z.1 + deg z.2) with h | h
  · rw [cw_of_two_le lam h]
    linarith only [hp]
  · have h1 : ∏ w, nb (z.1 w) (z.2 w) = 1 := by
      refine Finset.prod_eq_one fun w _ => ?_
      by_cases hx : z.1 w = true
      · by_cases hy : z.2 w = true
        · have a1 := one_le_deg hx
          have a2 := one_le_deg hy
          exact absurd h (by omega)
        · unfold nb
          rw [ite_eq_left hx, ite_eq_right hy]
      · unfold nb
        rw [ite_eq_right hx]
    rcases Nat.lt_or_ge 0 (deg z.1 + deg z.2) with h' | h'
    · have h2 : deg z.1 + deg z.2 = 1 := by omega
      rw [h1, h2, cw_one]
      linarith only [h0]
    · have h2 : deg z.1 + deg z.2 = 0 := by omega
      rw [h2, cw_zero]
      exact add_nonneg h0 hp

/-! ## The kernel of a layer -/

/-- The matrix of a layer of gates, one for each `w : W`. -/
def Kp (C : PairChain) (z y : (W → Bool) × (W → Bool)) : ℝ := ∏ w, pm C (z.1 w) (z.2 w) (y.1 w) (y.2 w)

/-- The matrix of a layer for functions of one half of the sites. -/
def kh (C : PairChain) (z : (W → Bool) × (W → Bool)) (a : W → Bool) : ℝ := ∏ w, hk C (z.1 w) (z.2 w) (a w)

omit [DecidableEq W] in
theorem Kp_symm (C : PairChain) (z y : (W → Bool) × (W → Bool)) : Kp C z y = Kp C y z :=
  Finset.prod_congr rfl fun _ _ => pm_symm C _ _ _ _

theorem Kp_idem (C : PairChain) (z z' : (W → Bool) × (W → Bool)) : ∑ y, Kp C z y * Kp C y z' = Kp C z z' := by
  calc ∑ y, Kp C z y * Kp C y z'
      = ∑ y : (W → Bool) × (W → Bool),
          ∏ w, pm C (z.1 w) (z.2 w) (y.1 w) (y.2 w) * pm C (y.1 w) (y.2 w) (z'.1 w) (z'.2 w) :=
        Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib.symm
    _ = ∏ w, ∑ s, ∑ t, pm C (z.1 w) (z.2 w) s t * pm C s t (z'.1 w) (z'.2 w) :=
        sum_pair_prod fun w s t => pm C (z.1 w) (z.2 w) s t * pm C s t (z'.1 w) (z'.2 w)
    _ = Kp C z z' := Finset.prod_congr rfl fun w _ => pm_idem C _ _ _ _

omit [DecidableEq W] in
theorem Kp_right (C : PairChain) (z : (W → Bool) × (W → Bool)) (a : W → Bool) : Kp C z (a, zf W) = kh C z a :=
  Finset.prod_congr rfl fun _ _ => pm_false_right C _ _ _

omit [DecidableEq W] in
theorem Kp_left (C : PairChain) (z : (W → Bool) × (W → Bool)) (a : W → Bool) : Kp C z (zf W, a) = kh C z a :=
  Finset.prod_congr rfl fun _ _ => pm_false_left C _ _ _

omit [DecidableEq W] in
theorem kh_zero (C : PairChain) {z : (W → Bool) × (W → Bool)} {a : W → Bool} (h : a ≠ fun w => z.1 w || z.2 w) :
    kh C z a = 0 := by
  obtain ⟨w, hw⟩ := Function.ne_iff.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ w) (hk_zero C hw)

theorem sum_kh_sq (C : PairChain) (a : W → Bool) :
    ∑ z : (W → Bool) × (W → Bool), kh C z a ^ 2 = (C.ρ ^ 2) ^ deg a := by
  calc ∑ z : (W → Bool) × (W → Bool), kh C z a ^ 2
      = ∑ z : (W → Bool) × (W → Bool), ∏ w, hk C (z.1 w) (z.2 w) (a w) ^ 2 :=
        Finset.sum_congr rfl fun z _ => by
          unfold kh
          rw [Finset.prod_pow]
    _ = ∏ w, ∑ s, ∑ t, hk C s t (a w) ^ 2 := sum_pair_prod fun w s t => hk C s t (a w) ^ 2
    _ = ∏ w, (if a w then C.ρ ^ 2 else 1) := Finset.prod_congr rfl fun w _ => sum_hk_sq C (a w)
    _ = (C.ρ ^ 2) ^ deg a := prod_ite_eq_pow _ a

theorem sum_nb_kh_sq (C : PairChain) (a : W → Bool) :
    ∑ z : (W → Bool) × (W → Bool), (∏ w, nb (z.1 w) (z.2 w)) * kh C z a ^ 2 = (2 * C.ρ ^ 4) ^ deg a := by
  calc ∑ z : (W → Bool) × (W → Bool), (∏ w, nb (z.1 w) (z.2 w)) * kh C z a ^ 2
      = ∑ z : (W → Bool) × (W → Bool), ∏ w, nb (z.1 w) (z.2 w) * hk C (z.1 w) (z.2 w) (a w) ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold kh
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    _ = ∏ w, ∑ s, ∑ t, nb s t * hk C s t (a w) ^ 2 := sum_pair_prod fun w s t => nb s t * hk C s t (a w) ^ 2
    _ = ∏ w, (if a w then 2 * C.ρ ^ 4 else 1) := Finset.prod_congr rfl fun w _ => sum_nb_hk_sq C (a w)
    _ = (2 * C.ρ ^ 4) ^ deg a := prod_ite_eq_pow _ a

/-! ## Coefficients in one half -/

/-- The weighted sum of the squares of the matrix elements of `a`. -/
theorem sum_cw_kh_sq_le (C : PairChain) {lam : ℝ} (h0 : 0 < lam) (a : W → Bool) (ha : 1 ≤ deg a) :
    ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * kh C z a ^ 2 ≤
      (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * cw lam (deg a) := by
  have hr := rho_sq_le C
  have hr0 : 0 ≤ C.ρ ^ 2 := sq_nonneg _
  have hr4 : 0 ≤ C.ρ ^ 4 := pow_nonneg C.ρ_nonneg 4
  rcases Nat.lt_or_ge 1 (deg a) with h2 | h2
  · have t : ∀ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * kh C z a ^ 2 ≤ lam * kh C z a ^ 2 := by
      intro z
      by_cases hz : a = fun w => z.1 w || z.2 w
      · have h3 : deg a ≤ deg z.1 + deg z.2 := by
          rw [hz]
          exact deg_or_le z
        exact (congrArg (fun r => r * kh C z a ^ 2) (cw_of_two_le lam (h2.trans_le h3))).le
      · rw [kh_zero C hz]
        simp
    have h4 : ∑ z : (W → Bool) × (W → Bool), lam * kh C z a ^ 2 = lam * (C.ρ ^ 2) ^ deg a := by
      rw [← Finset.mul_sum, sum_kh_sq]
    have h5 : (C.ρ ^ 2) ^ deg a ≤ (C.ρ ^ 2) ^ 2 := pow_le_pow_of_le_one hr0 (by linarith only [hr]) h2
    refine (Finset.sum_le_sum fun z _ => t z).trans ?_
    rw [h4, cw_of_two_le lam h2]
    refine (mul_le_mul_of_nonneg_left h5 h0.le).trans ?_
    have h6 : 0 ≤ lam * (C.ρ ^ 4 + lam * C.ρ ^ 2) := mul_nonneg h0.le (add_nonneg hr4 (mul_nonneg h0.le hr0))
    have h7 : (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * lam = lam * (C.ρ ^ 2) ^ 2 + lam * (C.ρ ^ 4 + lam * C.ρ ^ 2) := by ring
    linarith only [h6, h7]
  · have hd : deg a = 1 := le_antisymm h2 ha
    have t : ∀ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * kh C z a ^ 2 ≤
        lam * kh C z a ^ 2 + (∏ w, nb (z.1 w) (z.2 w)) * kh C z a ^ 2 := by
      intro z
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (cw_le h0.le z) (sq_nonneg _)
    refine (Finset.sum_le_sum fun z _ => t z).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_kh_sq, sum_nb_kh_sq, hd, cw_one]
    ring

/-- Coefficients that are nontrivial in one half of the sites only. -/
theorem half_bound (C : PairChain) {lam : ℝ} (h0 : 0 < lam) (v : (W → Bool) → ℝ) (hv : v (zf W) = 0) :
    ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * (∑ a, kh C z a * v a) ^ 2 ≤
      (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * ∑ a, cw lam (deg a) * v a ^ 2 := by
  have e1 : ∀ z : (W → Bool) × (W → Bool), (∑ a, kh C z a * v a) ^ 2 = ∑ a, (kh C z a * v a) ^ 2 := fun z =>
    sq_sum_single (fun a => kh C z a * v a) (fun w => z.1 w || z.2 w) fun a ha => by
      change kh C z a * v a = 0
      rw [kh_zero C ha, zero_mul]
  calc ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * (∑ a, kh C z a * v a) ^ 2
      = ∑ z : (W → Bool) × (W → Bool), ∑ a, cw lam (deg z.1 + deg z.2) * kh C z a ^ 2 * v a ^ 2 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [e1 z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * kh C z a ^ 2 * v a ^ 2 := Finset.sum_comm
    _ ≤ ∑ a, (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * (cw lam (deg a) * v a ^ 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [← Finset.sum_mul]
        by_cases ha : a = zf W
        · rw [ha, hv]
          simp
        · have h1 := mul_le_mul_of_nonneg_right (sum_cw_kh_sq_le C h0 a (deg_pos ha)) (sq_nonneg (v a))
          refine h1.trans (le_of_eq ?_)
          ring
    _ = (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * ∑ a, cw lam (deg a) * v a ^ 2 := (Finset.mul_sum _ _ _).symm

/-! ## The size of the coefficients, and one layer -/

/-- The weighted sum of the squares of the coefficients of the nonempty sets. -/
def Theta (lam : ℝ) (F : (W → Bool) → ℝ) : ℝ := ∑ a, cw lam (deg a) * F a ^ 2

theorem Theta_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (F : (W → Bool) → ℝ) : 0 ≤ Theta lam F :=
  Finset.sum_nonneg fun a _ => mul_nonneg (cw_nonneg h0 _) (sq_nonneg _)

/-- `F` without its value at the empty set. -/
def cut (F : (W → Bool) → ℝ) (a : W → Bool) : ℝ := if a = zf W then 0 else F a

/-- `1` at the empty set, `0` elsewhere. -/
def del (a : W → Bool) : ℝ := if a = zf W then 1 else 0

omit [DecidableEq W] in
theorem cut_zf (F : (W → Bool) → ℝ) : cut F (zf W) = 0 := ite_eq_left rfl

omit [DecidableEq W] in
theorem cut_of_ne (F : (W → Bool) → ℝ) {a : W → Bool} (h : a ≠ zf W) : cut F a = F a := ite_eq_right h

omit [DecidableEq W] in
theorem del_zf : del (zf W) = 1 := ite_eq_left rfl

omit [DecidableEq W] in
theorem del_of_ne {a : W → Bool} (h : a ≠ zf W) : del a = 0 := ite_eq_right h

omit [DecidableEq W] in
theorem eq_del_add_cut {F : (W → Bool) → ℝ} (h : F (zf W) = 1) (a : W → Bool) : F a = del a + cut F a := by
  by_cases ha : a = zf W
  · rw [ha, h, del_zf, cut_zf, add_zero]
  · rw [del_of_ne ha, cut_of_ne F ha, zero_add]

theorem Theta_cut (lam : ℝ) (F : (W → Bool) → ℝ) : ∑ a, cw lam (deg a) * cut F a ^ 2 = Theta lam F := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = zf W
  · rw [ha, deg_zf, cw_zero, zero_mul, zero_mul]
  · rw [cut_of_ne F ha]

theorem sum_cut_sq_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (F : (W → Bool) → ℝ) :
    ∑ a, cut F a ^ 2 ≤ Theta lam F / lam := by
  rw [le_div_iff₀ h0, Finset.sum_mul, ← Theta_cut]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a = zf W
  · rw [ha, cut_zf]
    simp
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_cw h1 (deg_pos ha)) (sq_nonneg _)

theorem sum_mul_del_right (f : (W → Bool) × (W → Bool) → ℝ) (c : (W → Bool) → ℝ) :
    ∑ y : (W → Bool) × (W → Bool), f y * (c y.1 * del y.2) = ∑ a, f (a, zf W) * c a := by
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (Finset.sum_eq_single (zf W) (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · change f (a, b) * (c a * del b) = 0
    rw [del_of_ne hb, mul_zero, mul_zero]
  · change f (a, zf W) * (c a * del (zf W)) = f (a, zf W) * c a
    rw [del_zf, mul_one]

theorem sum_mul_del_left (f : (W → Bool) × (W → Bool) → ℝ) (c : (W → Bool) → ℝ) :
    ∑ y : (W → Bool) × (W → Bool), f y * (del y.1 * c y.2) = ∑ b, f (zf W, b) * c b := by
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Finset.sum_eq_single (zf W) (fun a _ ha => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · refine Finset.sum_eq_zero fun b _ => ?_
    change f (a, b) * (del a * c b) = 0
    rw [del_of_ne ha, zero_mul, mul_zero]
  · refine Finset.sum_congr rfl fun b _ => ?_
    change f (zf W, b) * (del (zf W) * c b) = f (zf W, b) * c b
    rw [del_zf, one_mul]

theorem sum_mul_del (f : (W → Bool) → ℝ) : ∑ a, f a * del a = f (zf W) := by
  refine (Finset.sum_eq_single (zf W) (fun a _ ha => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rw [del_of_ne ha, mul_zero]
  · rw [del_zf, mul_one]

omit [DecidableEq W] in
theorem kh_zf (C : PairChain) {z : (W → Bool) × (W → Bool)} (hz : 1 ≤ deg z.1 + deg z.2) : kh C z (zf W) = 0 := by
  refine kh_zero C fun h => ?_
  have h1 : ∀ w, z.1 w = false ∧ z.2 w = false := fun w => or_eq_false (congrFun h w)
  have h3 : z.1 = zf W := funext fun w => (h1 w).1
  have h4 : z.2 = zf W := funext fun w => (h1 w).2
  rw [h3, h4, deg_zf] at hz
  omega

/-- The coefficients after a layer: a part that is linear in the coefficients of the halves, and a product. -/
theorem sum_Kp_mul (C : PairChain) {F₀ F₁ : (W → Bool) → ℝ} (h₀ : F₀ (zf W) = 1) (h₁ : F₁ (zf W) = 1)
    {z : (W → Bool) × (W → Bool)} (hz : 1 ≤ deg z.1 + deg z.2) :
    ∑ y : (W → Bool) × (W → Bool), Kp C z y * (F₀ y.1 * F₁ y.2) =
      ∑ a, kh C z a * (cut F₀ a + cut F₁ a) +
        ∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * cut F₁ y.2) := by
  have a1 : ∑ y : (W → Bool) × (W → Bool), Kp C z y * (del y.1 * del y.2) = 0 :=
    (sum_mul_del_right (Kp C z) del).trans ((sum_mul_del fun a => Kp C z (a, zf W)).trans
      ((Kp_right C z (zf W)).trans (kh_zf C hz)))
  have a2 : ∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * del y.2) = ∑ a, kh C z a * cut F₀ a := by
    rw [sum_mul_del_right (Kp C z) (cut F₀)]
    exact Finset.sum_congr rfl fun a _ => by rw [Kp_right]
  have a3 : ∑ y : (W → Bool) × (W → Bool), Kp C z y * (del y.1 * cut F₁ y.2) = ∑ a, kh C z a * cut F₁ a := by
    rw [sum_mul_del_left (Kp C z) (cut F₁)]
    exact Finset.sum_congr rfl fun a _ => by rw [Kp_left]
  have a4 : ∑ a, kh C z a * (cut F₀ a + cut F₁ a) = ∑ a, kh C z a * cut F₀ a + ∑ a, kh C z a * cut F₁ a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => mul_add _ _ _
  have a5 : ∑ y : (W → Bool) × (W → Bool), Kp C z y * (F₀ y.1 * F₁ y.2) =
      ∑ y : (W → Bool) × (W → Bool), Kp C z y * (del y.1 * del y.2) +
        ∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * del y.2) +
        ∑ y : (W → Bool) × (W → Bool), Kp C z y * (del y.1 * cut F₁ y.2) +
        ∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * cut F₁ y.2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have b1 := eq_del_add_cut h₀ y.1
    have b2 := eq_del_add_cut h₁ y.2
    rw [b1, b2]
    ring
  rw [a5, a1, a2, a3, a4, zero_add]

theorem sq_add_le {e : ℝ} (he : 0 < e) (x y : ℝ) : (x + y) ^ 2 ≤ (1 + e) * x ^ 2 + (1 + 1 / e) * y ^ 2 := by
  have h1 : 0 ≤ 1 / e * (e * x - y) ^ 2 := mul_nonneg (div_nonneg zero_le_one he.le) (sq_nonneg _)
  have h3 : 1 / e * e = 1 := one_div_mul_cancel he.ne'
  have h2 : 1 / e * (e * x - y) ^ 2 = (1 + e) * x ^ 2 + (1 + 1 / e) * y ^ 2 - (x + y) ^ 2 := by
    linear_combination (e * x ^ 2 - 2 * x * y) * h3
  linarith only [h1, h2]

/-- **One layer.** The size of the coefficients after a layer, from the sizes in the two halves. -/
theorem merge_bound (C : PairChain) {lam e : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (he : 0 < e)
    {F₀ F₁ : (W → Bool) → ℝ} (h₀ : F₀ (zf W) = 1) (h₁ : F₁ (zf W) = 1) :
    ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) *
        (∑ y : (W → Bool) × (W → Bool), Kp C z y * (F₀ y.1 * F₁ y.2)) ^ 2 ≤
      (1 + e) * ((2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * (2 * (Theta lam F₀ + Theta lam F₁))) +
        (1 + 1 / e) * (Theta lam F₀ / lam * (Theta lam F₁ / lam)) := by
  obtain ⟨X, hX⟩ : ∃ X : (W → Bool) × (W → Bool) → ℝ, ∀ z, X z = ∑ a, kh C z a * (cut F₀ a + cut F₁ a) :=
    ⟨fun z => ∑ a, kh C z a * (cut F₀ a + cut F₁ a), fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (W → Bool) × (W → Bool) → ℝ,
      ∀ z, Y z = ∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * cut F₁ y.2) :=
    ⟨fun z => ∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * cut F₁ y.2), fun _ => rfl⟩
  have he1 : 0 ≤ 1 + 1 / e := add_nonneg zero_le_one (div_nonneg zero_le_one he.le)
  have hr : 0 ≤ 2 * C.ρ ^ 4 + lam * C.ρ ^ 2 :=
    add_nonneg (mul_nonneg zero_le_two (pow_nonneg C.ρ_nonneg 4)) (mul_nonneg h0.le (sq_nonneg _))
  have pt : ∀ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) *
      (∑ y : (W → Bool) × (W → Bool), Kp C z y * (F₀ y.1 * F₁ y.2)) ^ 2 ≤
        (1 + e) * (cw lam (deg z.1 + deg z.2) * X z ^ 2) + (1 + 1 / e) * Y z ^ 2 := by
    intro z
    have hw0 := cw_nonneg h0.le (deg z.1 + deg z.2)
    have hw1 := cw_le_one h1 (deg z.1 + deg z.2)
    rcases Nat.lt_or_ge 0 (deg z.1 + deg z.2) with hz | hz
    · rw [sum_Kp_mul C h₀ h₁ (z := z) hz, ← hX z, ← hY z]
      have b1 := mul_le_mul_of_nonneg_left (sq_add_le he (X z) (Y z)) hw0
      have b2 : cw lam (deg z.1 + deg z.2) * ((1 + 1 / e) * Y z ^ 2) ≤ 1 * ((1 + 1 / e) * Y z ^ 2) :=
        mul_le_mul_of_nonneg_right hw1 (mul_nonneg he1 (sq_nonneg _))
      rw [mul_add] at b1
      have b3 : cw lam (deg z.1 + deg z.2) * ((1 + e) * X z ^ 2) =
          (1 + e) * (cw lam (deg z.1 + deg z.2) * X z ^ 2) := by ring
      rw [one_mul] at b2
      linarith only [b1, b2, b3]
    · have h2 : deg z.1 + deg z.2 = 0 := by omega
      rw [h2, cw_zero, zero_mul, zero_mul, mul_zero, zero_add]
      exact mul_nonneg he1 (sq_nonneg _)
  have s1 : ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * X z ^ 2 ≤
      (2 * C.ρ ^ 4 + lam * C.ρ ^ 2) * (2 * (Theta lam F₀ + Theta lam F₁)) := by
    have b1 := half_bound C h0 (fun a => cut F₀ a + cut F₁ a) (by
      change cut F₀ (zf W) + cut F₁ (zf W) = 0
      rw [cut_zf, cut_zf, add_zero])
    have b2 : ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) * X z ^ 2 =
        ∑ z : (W → Bool) × (W → Bool), cw lam (deg z.1 + deg z.2) *
          (∑ a, kh C z a * (cut F₀ a + cut F₁ a)) ^ 2 := Finset.sum_congr rfl fun z _ => by rw [hX z]
    rw [b2]
    refine b1.trans (mul_le_mul_of_nonneg_left ?_ hr)
    rw [← Theta_cut lam F₀, ← Theta_cut lam F₁, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have b3 : (cut F₀ a + cut F₁ a) ^ 2 ≤ 2 * (cut F₀ a ^ 2 + cut F₁ a ^ 2) := by
      nlinarith only [sq_nonneg (cut F₀ a - cut F₁ a)]
    refine (mul_le_mul_of_nonneg_left b3 (cw_nonneg h0.le (deg a))).trans (le_of_eq ?_)
    ring
  have s2 : ∑ z : (W → Bool) × (W → Bool), Y z ^ 2 ≤ Theta lam F₀ / lam * (Theta lam F₁ / lam) := by
    have b1 := sum_sq_le_of_proj (Kp C) (Kp_symm C) (Kp_idem C)
      fun y : (W → Bool) × (W → Bool) => cut F₀ y.1 * cut F₁ y.2
    have b2 : ∑ z : (W → Bool) × (W → Bool), Y z ^ 2 =
        ∑ z : (W → Bool) × (W → Bool), (∑ y : (W → Bool) × (W → Bool), Kp C z y * (cut F₀ y.1 * cut F₁ y.2)) ^ 2 :=
      Finset.sum_congr rfl fun z _ => by rw [hY z]
    have b3 : ∑ y : (W → Bool) × (W → Bool), (cut F₀ y.1 * cut F₁ y.2) ^ 2 =
        (∑ a, cut F₀ a ^ 2) * ∑ a, cut F₁ a ^ 2 :=
      (Finset.sum_congr rfl fun (y : (W → Bool) × (W → Bool)) _ => mul_pow (cut F₀ y.1) (cut F₁ y.2) 2).trans
        (sum_pair_mul (fun a : W → Bool => cut F₀ a ^ 2) fun a : W → Bool => cut F₁ a ^ 2)
    rw [b2]
    refine (b1.trans_eq b3).trans ?_
    exact mul_le_mul (sum_cut_sq_le h0 h1 F₀) (sum_cut_sq_le h0 h1 F₁)
      (Finset.sum_nonneg fun a _ => sq_nonneg _) (div_nonneg (Theta_nonneg h0.le F₀) h0.le)
  refine (Finset.sum_le_sum fun z _ => pt z).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left s1 (add_nonneg zero_le_one he.le)) (mul_le_mul_of_nonneg_left s2 he1)

end Functions

end Active

end HubCircuit

end StrongDesign

end
