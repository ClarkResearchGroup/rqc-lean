import Misc.Designs.Sharpenings.HubCircuit.Defs

/-!
# The middle part of the circuit: one layer per direction of the cube, on all sites

If the cells start independently, each with a law on its sites outside the hub that is close to the product law, then one
layer per direction of the cube brings the law of all sites outside the hub close to the product law.

The gates act inside lines: a slot and the last coordinate `p` of the cell are fixed. One slot after the other is compared with
equilibrium. The labels of a cell at the earlier slots are fixed, and the last slot is random given these (`SlotMixes`); so the
sites of one slot are independent, with random laws. The distance is bounded through the coefficients of the law in the
orthonormal functions `prodG A` (`abs_sub_le_sqrt_coef`), and these factorize over the lines (`one_add_dev`).

## Main results

* `Mid.abs_sub_le_sqrt_coef`: distance from the product law in terms of the coefficients.
* `Mid.slotMixes_of_lines`: one slot.
* `Mid.hybrid`: one slot after the other.
* `midTheorem`: `LineDecay C → MidTheorem C`.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Mid

/-! ## Sums over functions -/

theorem sum_prod_pi {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (f : ι → κ → ℝ) :
    ∑ x : ι → κ, ∏ i, f i (x i) = ∏ i, ∑ k, f i k := (Fintype.prod_sum f).symm

theorem sum_law {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (f : ι → κ → ℝ) (h : ∀ i, ∑ k, f i k = 1) :
    ∑ x : ι → κ, ∏ i, f i (x i) = 1 := (sum_prod_pi f).trans (Finset.prod_eq_one fun i _ => h i)

theorem sum_uncurry {B W α : Type} [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W] [Fintype α]
    (F : (B × W → α) → ℝ) : ∑ x, F x = ∑ X : B → W → α, F fun v => X v.1 v.2 :=
  Fintype.sum_equiv (Equiv.curry B W α) F (fun X => F fun v => X v.1 v.2) fun _ => rfl

/-- Relabelling the argument of a function. -/
def precomp {V W : Type} (α : Type) (σ : W ≃ V) : (V → α) ≃ (W → α) where
  toFun o := o ∘ σ
  invFun o := o ∘ σ.symm
  left_inv o := funext fun v => congrArg o (σ.apply_symm_apply v)
  right_inv o := funext fun w => congrArg o (σ.symm_apply_apply w)

/-- One more bit in front. -/
def cons1 {N : ℕ} (β : Bool) (ω : Fin N → Bool) : Fin (N + 1) → Bool := Fin.cons (α := fun _ => Bool) β ω

theorem cons1_zero {N : ℕ} (β : Bool) (ω : Fin N → Bool) : cons1 β ω 0 = β :=
  Fin.cons_zero (α := fun _ => Bool) β ω

theorem cons1_succ {N : ℕ} (β : Bool) (ω : Fin N → Bool) (i : Fin N) : cons1 β ω i.succ = ω i :=
  Fin.cons_succ (α := fun _ => Bool) β ω i

/-- `cons1` as an equivalence. -/
def cons1E (N : ℕ) : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) where
  toFun p := cons1 p.1 p.2
  invFun Y := (Y 0, fun i => Y i.succ)
  left_inv p := Prod.ext (cons1_zero p.1 p.2) (funext fun i => cons1_succ p.1 p.2 i)
  right_inv Y := by
    funext i
    induction i using Fin.cases with
    | zero => exact cons1_zero _ _
    | succ j => exact cons1_succ _ _ j

theorem sum_cons1 {N : ℕ} (F : (Fin (N + 1) → Bool) → ℝ) :
    ∑ Y, F Y = ∑ ω : Fin N → Bool, ∑ β : Bool, F (cons1 β ω) := by
  have h1 : ∑ p : Bool × (Fin N → Bool), F (cons1 p.1 p.2) = ∑ Y, F Y :=
    Fintype.sum_equiv (cons1E N) (fun p => F (cons1 p.1 p.2)) F fun _ => rfl
  rw [← h1, Fintype.sum_prod_type]
  exact Finset.sum_comm

section ConsF

variable {V : Type} {N : ℕ}

/-- One more slot in front, for every cell. -/
def consF (y : V → Bool) (Y : V → Fin N → Bool) : V → Fin (N + 1) → Bool := fun c => cons1 (y c) (Y c)

theorem col_zero (y : V → Bool) (Y : V → Fin N → Bool) : (fun c => consF y Y c 0) = y :=
  funext fun c => cons1_zero (y c) (Y c)

theorem col_succ (y : V → Bool) (Y : V → Fin N → Bool) (i : Fin N) :
    (fun c => consF y Y c i.succ) = fun c => Y c i :=
  funext fun c => cons1_succ (y c) (Y c) i

/-- `consF` as an equivalence. -/
def consFE (V : Type) (N : ℕ) : (V → Bool) × (V → Fin N → Bool) ≃ (V → Fin (N + 1) → Bool) where
  toFun p := consF p.1 p.2
  invFun Y := (fun c => Y c 0, fun c i => Y c i.succ)
  left_inv p := Prod.ext (col_zero p.1 p.2) (funext fun c => funext fun i => cons1_succ (p.1 c) (p.2 c) i)
  right_inv Y := funext fun c => (cons1E N).right_inv (Y c)

theorem sum_consF [Fintype V] [DecidableEq V] (F : (V → Fin (N + 1) → Bool) → ℝ) :
    ∑ Y, F Y = ∑ Y' : V → Fin N → Bool, ∑ y : V → Bool, F (consF y Y') := by
  have h1 : ∑ p : (V → Bool) × (V → Fin N → Bool), F (consF p.1 p.2) = ∑ Y, F Y :=
    Fintype.sum_equiv (consFE V N) (fun p => F (consF p.1 p.2)) F fun _ => rfl
  rw [← h1, Fintype.sum_prod_type]
  exact Finset.sum_comm

end ConsF

/-! ## The orthonormal functions -/

theorem one_add_g_mul (C : PairChain) (a b : Bool) : 1 + C.g a * C.g b = if a = b then (C.w b)⁻¹ else 0 := by
  have h1 := C.w_sum
  have h2 := C.g_mean
  have h3 := C.g_sq
  rw [Fintype.sum_bool] at h1 h2 h3
  have p1 := C.w_pos true
  have tt : C.w true * (1 + C.g true * C.g true) = 1 := by
    linear_combination C.w false * h3 - (C.w false * C.g false - C.w true * C.g true) * h2 +
      (1 - C.w true * C.g true ^ 2) * h1
  have ff : C.w false * (1 + C.g false * C.g false) = 1 := by
    linear_combination C.w true * h3 - (C.w true * C.g true - C.w false * C.g false) * h2 +
      (1 - C.w false * C.g false ^ 2) * h1
  have tf : C.w true * (1 + C.g true * C.g false) = 0 := by
    linear_combination (C.g false + C.w true * C.g true - C.w false * C.g false) * h2 - C.w true * h3 +
      C.w false * C.g false ^ 2 * h1
  have tf' : 1 + C.g true * C.g false = 0 := (mul_eq_zero.1 tf).resolve_left p1.ne'
  cases a <;> cases b
  · rw [ite_eq_left rfl]
    exact (inv_eq_of_mul_eq_one_right ff).symm
  · rw [ite_eq_right Bool.false_ne_true, mul_comm]
    exact tf'
  · rw [ite_eq_right (Ne.symm Bool.false_ne_true)]
    exact tf'
  · rw [ite_eq_left rfl]
    exact (inv_eq_of_mul_eq_one_right tt).symm

section Coef

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Completeness** of the functions `prodG A`. -/
theorem prodG_complete (C : PairChain) (x y : V → Bool) :
    ∑ A : V → Bool, prodG C A x * prodG C A y = if x = y then (prodW C y)⁻¹ else 0 := by
  have h1 : ∀ A : V → Bool, prodG C A x * prodG C A y = ∏ v, (if A v then C.g (x v) * C.g (y v) else 1) := by
    intro A
    unfold prodG
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hA : A v = true
    · rw [ite_eq_left hA, ite_eq_left hA, ite_eq_left hA]
    · rw [ite_eq_right hA, ite_eq_right hA, ite_eq_right hA, one_mul]
  have h2 : ∀ v, ∑ b : Bool, (if b then C.g (x v) * C.g (y v) else 1) = if x v = y v then (C.w (y v))⁻¹ else 0 := by
    intro v
    refine Eq.trans ?_ (one_add_g_mul C (x v) (y v))
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, add_comm]
  refine (Finset.sum_congr rfl fun A _ => h1 A).trans
    ((sum_prod_pi fun (v : V) (b : Bool) => if b then C.g (x v) * C.g (y v) else 1).trans
      ((Finset.prod_congr rfl fun v _ => h2 v).trans ?_))
  by_cases h : x = y
  · rw [ite_eq_left h]
    unfold prodW
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v _ => ite_eq_left (congrFun h v)
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

omit [DecidableEq V] in
theorem prodG_zero (C : PairChain) (y : V → Bool) : prodG C (fun _ => false) y = 1 := by
  unfold prodG
  exact Finset.prod_eq_one fun v _ => ite_eq_right Bool.false_ne_true

/-- The mean of `prodG A` after the gates `M`, if the starting state has the law `ν`. -/
def coef (C : PairChain) (M : List (V × V)) (ν : (V → Bool) → ℝ) (A : V → Bool) : ℝ :=
  ∑ x, ν x * run C M (prodG C A) x

theorem coef_zero (C : PairChain) (M : List (V × V)) (ν : (V → Bool) → ℝ) (hν : ∑ x, ν x = 1) :
    coef C M ν (fun _ => false) = 1 := by
  have h : prodG C (fun _ : V => false) = fun _ => (1 : ℝ) := funext (prodG_zero C)
  unfold coef
  rw [h]
  exact (Finset.sum_congr rfl fun x _ => by rw [run_const, mul_one] : _ = ∑ x, ν x).trans hν

/-- The distance of the final law from the product law, tested on a function with values in `[0, 1]`. -/
theorem abs_sub_le_sqrt_coef (C : PairChain) (M : List (V × V)) (ν : (V → Bool) → ℝ) (hν : ∑ x, ν x = 1)
    (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    |∑ x, ν x * run C M f x - ∑ y, prodW C y * f y| ≤
      √(∑ A ∈ Finset.univ.erase (fun _ : V => false), coef C M ν A ^ 2) := by
  obtain ⟨fh, hfh⟩ : ∃ fh : (V → Bool) → ℝ, ∀ A, fh A = ∑ y, prodW C y * f y * prodG C A y := ⟨_, fun _ => rfl⟩
  have e0 : ∀ x, f x = ∑ A, fh A * prodG C A x := by
    intro x
    have h1 : ∑ A, fh A * prodG C A x = ∑ y, prodW C y * f y * ∑ A, prodG C A y * prodG C A x := by
      simp only [hfh, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun A _ => by ring
    have h2 : ∑ y, prodW C y * f y * ∑ A, prodG C A y * prodG C A x =
        prodW C x * f x * ∑ A, prodG C A x * prodG C A x := by
      refine Finset.sum_eq_single x (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ x) h
      rw [prodG_complete, ite_eq_right hy, mul_zero]
    rw [h1, h2, prodG_complete, ite_eq_left rfl]
    rw [mul_comm (prodW C x) (f x), mul_assoc, mul_inv_cancel₀ (prodW_pos C x).ne', mul_one]
  have e1 : ∑ A, fh A ^ 2 ≤ 1 := by
    calc ∑ A, fh A ^ 2 = ∑ A, ∑ y, fh A * (prodW C y * f y * prodG C A y) :=
          Finset.sum_congr rfl fun A _ => by rw [← Finset.mul_sum, ← hfh A, sq]
      _ = ∑ y, ∑ A, fh A * (prodW C y * f y * prodG C A y) := Finset.sum_comm
      _ = ∑ y, prodW C y * f y * f y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have h2 : prodW C y * f y * f y = ∑ A, prodW C y * f y * (fh A * prodG C A y) := by
            rw [← Finset.mul_sum, ← e0 y]
          rw [h2]
          exact Finset.sum_congr rfl fun A _ => by ring
      _ ≤ ∑ y : V → Bool, prodW C y := Finset.sum_le_sum fun y _ => by
          have h3 := (prodW_pos C y).le
          have h4 := hf y
          have h5 : f y * f y ≤ 1 := by nlinarith only [h4.1, h4.2]
          rw [mul_assoc]
          exact mul_le_of_le_one_right h3 h5
      _ = 1 := sum_prodW C
  have e2 : ∑ x, ν x * run C M f x = ∑ A, fh A * coef C M ν A := by
    have h1 : ∀ x, run C M f x = ∑ A, fh A * run C M (prodG C A) x := fun x =>
      (congrArg (fun F => run C M F x) (funext e0)).trans (run_sum_mul C M fh (fun A => prodG C A) x)
    calc ∑ x, ν x * run C M f x = ∑ x, ∑ A, ν x * (fh A * run C M (prodG C A) x) :=
          Finset.sum_congr rfl fun x _ => by rw [h1 x, Finset.mul_sum]
      _ = ∑ A, ∑ x, ν x * (fh A * run C M (prodG C A) x) := Finset.sum_comm
      _ = ∑ A, fh A * coef C M ν A := Finset.sum_congr rfl fun A _ => by
          unfold coef
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : fh (fun _ => false) = ∑ y, prodW C y * f y := by
    rw [hfh]
    exact Finset.sum_congr rfl fun y _ => by rw [prodG_zero, mul_one]
  have e4 : ∑ x, ν x * run C M f x - ∑ y, prodW C y * f y =
      ∑ A ∈ Finset.univ.erase (fun _ : V => false), fh A * coef C M ν A := by
    have h1 : fh (fun _ => false) * coef C M ν (fun _ => false) +
        ∑ A ∈ Finset.univ.erase (fun _ : V => false), fh A * coef C M ν A = ∑ A, fh A * coef C M ν A :=
      Finset.add_sum_erase Finset.univ (fun A => fh A * coef C M ν A) (Finset.mem_univ (fun _ : V => false))
    rw [coef_zero C M ν hν, mul_one, e3] at h1
    rw [e2, ← h1]
    ring
  rw [e4]
  refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  have e5 : ∑ A ∈ Finset.univ.erase (fun _ : V => false), fh A ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _).trans e1
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) e5

/-- The square of the distance from the product law, for independent sites with the laws `b v`. -/
def dev (C : PairChain) (M : List (V × V)) (b : V → Bool → ℝ) : ℝ :=
  ∑ A ∈ Finset.univ.erase (fun _ : V => false), coef C M (fun x => ∏ v, b v (x v)) A ^ 2

theorem dev_nonneg (C : PairChain) (M : List (V × V)) (b : V → Bool → ℝ) : 0 ≤ dev C M b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem one_add_sum_erase (F : (V → Bool) → ℝ) (h : F (fun _ => false) = 1) :
    1 + ∑ A ∈ Finset.univ.erase (fun _ : V => false), F A ^ 2 = ∑ A, F A ^ 2 := by
  have h1 : F (fun _ => false) ^ 2 + ∑ A ∈ Finset.univ.erase (fun _ : V => false), F A ^ 2 = ∑ A, F A ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun A => F A ^ 2) (Finset.mem_univ (fun _ : V => false))
  rw [h, one_pow] at h1
  exact h1

theorem one_add_dev_eq (C : PairChain) (M : List (V × V)) (b : V → Bool → ℝ) (hb : ∀ v, ∑ c, b v c = 1) :
    1 + dev C M b = ∑ A, coef C M (fun x => ∏ v, b v (x v)) A ^ 2 :=
  one_add_sum_erase (coef C M fun x => ∏ v, b v (x v)) (coef_zero C M _ (sum_law b hb))

end Coef

/-! ## Factorization over the lines -/

section Lines

variable {B W : Type} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]

theorem coef_lines (C : PairChain) (M : List ((B × W) × (B × W))) (hM : ∀ e ∈ M, e.1.1 = e.2.1)
    (b : B × W → Bool → ℝ) (A : B → W → Bool) :
    coef C M (fun x => ∏ v, b v (x v)) (fun v => A v.1 v.2) =
      ∏ l, coef C (blockOf l M) (fun x => ∏ i, b (l, i) (x i)) (A l) := by
  have hG : prodG C (fun v : B × W => A v.1 v.2) = fun y => ∏ l, prodG C (A l) fun i => y (l, i) :=
    funext fun y => Fintype.prod_prod_type fun v : B × W => if A v.1 v.2 then C.g (y v) else 1
  unfold coef
  refine Eq.trans (sum_uncurry _) (Eq.trans (Finset.sum_congr rfl fun X _ => ?_)
    (sum_prod_pi fun (l : B) (y : W → Bool) => (∏ i, b (l, i) (y i)) * run C (blockOf l M) (prodG C (A l)) y))
  have h1 : ∏ v : B × W, b v (X v.1 v.2) = ∏ l, ∏ i, b (l, i) (X l i) :=
    Fintype.prod_prod_type fun v : B × W => b v (X v.1 v.2)
  have h2 : run C M (prodG C fun v : B × W => A v.1 v.2) (fun v => X v.1 v.2) =
      ∏ l, run C (blockOf l M) (prodG C (A l)) (X l) :=
    (congrArg (fun F => run C M F fun v => X v.1 v.2) hG).trans
      (run_prod C M hM (fun l => prodG C (A l)) fun v => X v.1 v.2)
  exact (congrArg₂ (· * ·) h1 h2).trans Finset.prod_mul_distrib.symm

/-- **Factorization.** One plus the square of the distance is multiplicative over independent blocks. -/
theorem one_add_dev (C : PairChain) (M : List ((B × W) × (B × W))) (hM : ∀ e ∈ M, e.1.1 = e.2.1)
    (b : B × W → Bool → ℝ) (hb : ∀ v, ∑ c, b v c = 1) :
    1 + dev C M b = ∏ l, (1 + dev C (blockOf l M) fun i => b (l, i)) := by
  refine (one_add_dev_eq C M b hb).trans (Eq.trans (sum_uncurry _) ?_)
  calc ∑ A : B → W → Bool, coef C M (fun x => ∏ v, b v (x v)) (fun v => A v.1 v.2) ^ 2 =
        ∑ A : B → W → Bool, ∏ l, coef C (blockOf l M) (fun x => ∏ i, b (l, i) (x i)) (A l) ^ 2 :=
        Finset.sum_congr rfl fun A _ => by rw [coef_lines C M hM b A, Finset.prod_pow]
    _ = ∏ l, ∑ A : W → Bool, coef C (blockOf l M) (fun x => ∏ i, b (l, i) (x i)) A ^ 2 :=
        sum_prod_pi fun (l : B) (A : W → Bool) => coef C (blockOf l M) (fun x => ∏ i, b (l, i) (x i)) A ^ 2
    _ = ∏ l, (1 + dev C (blockOf l M) fun i => b (l, i)) :=
        Finset.prod_congr rfl fun l _ => (one_add_dev_eq C (blockOf l M) (fun i => b (l, i)) fun i => hb (l, i)).symm

end Lines

/-! ## One slot -/

/-- Independent sites with random laws `b c ω`, `ω` with the law `p c`; the test function may depend on the random parameters.
After the gates `M` the mean is within `B` of the one for the product law. -/
def SlotMixes {V : Type} [Fintype V] [DecidableEq V] (C : PairChain) (M : List (V × V)) (z B : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : V → Ω → ℝ) (b : V → Ω → Bool → ℝ) (ψ : (V → Ω) → (V → Bool) → ℝ),
    (∀ c ω, 0 ≤ p c ω) → (∀ c, ∑ ω, p c ω = 1) → (∀ c ω β, 0 ≤ b c ω β) → (∀ c ω, ∑ β, b c ω β = 1) →
    (∀ c, ∑ ω, p c ω * |b c ω true - C.w true| ≤ z) → (∀ o y, 0 ≤ ψ o y ∧ ψ o y ≤ 1) →
    |∑ o : V → Ω, (∏ c, p c (o c)) *
      (∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C M (ψ o) x - ∑ y, prodW C y * ψ o y)| ≤ B

theorem SlotMixes.map_equiv {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {C : PairChain}
    {S : List (W × W)} {z B : ℝ} (h : SlotMixes C S z B) (σ : W ≃ V) : SlotMixes C (S.map (Prod.map σ σ)) z B := by
  intro Ω _ p b ψ hp hp1 hb hb1 hz hψ
  have h1 := h Ω (fun w => p (σ w)) (fun w => b (σ w)) (fun o y => ψ (o ∘ σ.symm) (y ∘ σ.symm))
    (fun w => hp (σ w)) (fun w => hp1 (σ w)) (fun w => hb (σ w)) (fun w => hb1 (σ w)) (fun w => hz (σ w))
    (fun o y => hψ _ _)
  have h2 : ∀ (α : Type) (o : V → α), (o ∘ σ) ∘ σ.symm = o := fun α o =>
    funext fun v => congrArg o (σ.apply_symm_apply v)
  have e : ∑ o : V → Ω, (∏ c, p c (o c)) *
        (∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C (S.map (Prod.map σ σ)) (ψ o) x - ∑ y, prodW C y * ψ o y) =
      ∑ o : W → Ω, (∏ w, p (σ w) (o w)) *
        (∑ x : W → Bool, (∏ w, b (σ w) (o w) (x w)) * run C S (fun y => ψ (o ∘ σ.symm) (y ∘ σ.symm)) x -
          ∑ y : W → Bool, prodW C y * ψ (o ∘ σ.symm) (y ∘ σ.symm)) := by
    refine Fintype.sum_equiv (precomp Ω σ) _ _ fun o => ?_
    have a1 : ∏ c, p c (o c) = ∏ w, p (σ w) (o (σ w)) := (Equiv.prod_comp σ fun v => p v (o v)).symm
    have a2 : ∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C (S.map (Prod.map σ σ)) (ψ o) x =
        ∑ x : W → Bool, (∏ w, b (σ w) (o (σ w)) (x w)) * run C S (fun y => ψ o (y ∘ σ.symm)) x := by
      refine Fintype.sum_equiv (precomp Bool σ) _ _ fun x => ?_
      have a3 : ∏ c, b c (o c) (x c) = ∏ w, b (σ w) (o (σ w)) (x (σ w)) :=
        (Equiv.prod_comp σ fun v => b v (o v) (x v)).symm
      exact congrArg₂ (· * ·) a3 (run_equiv C σ S (ψ o) x)
    have a4 : ∑ y, prodW C y * ψ o y = ∑ y : W → Bool, prodW C y * ψ o (y ∘ σ.symm) := by
      refine Fintype.sum_equiv (precomp Bool σ) _ _ fun y => ?_
      have a5 : prodW C y = prodW C (y ∘ σ) := (Equiv.prod_comp σ fun v => C.w (y v)).symm
      exact congrArg₂ (· * ·) a5 (congrArg (ψ o) (h2 Bool y).symm)
    refine (congrArg₂ (· * ·) a1 (congrArg₂ (· - ·) a2 a4)).trans ?_
    exact congrArg (fun o' : V → Ω => (∏ w, p (σ w) (o (σ w))) *
      (∑ x : W → Bool, (∏ w, b (σ w) (o (σ w)) (x w)) * run C S (fun y => ψ o' (y ∘ σ.symm)) x -
        ∑ y : W → Bool, prodW C y * ψ o' (y ∘ σ.symm))) (h2 Ω o).symm
  rw [e]
  exact h1

/-- Bound for one line: independent sites whose laws have a mean of `g` with mean square at most `z`. -/
def LineMixes {T : ℕ} (C : PairChain) (s : List (Cube T × Cube T)) (z η : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Cube T → Ω → ℝ) (b : Cube T → Ω → Bool → ℝ),
    (∀ i ω, 0 ≤ p i ω) → (∀ i, ∑ ω, p i ω = 1) → (∀ i ω, ∑ c, b i ω c = 1) →
    (∀ i, ∑ ω, p i ω * (∑ c, b i ω c * C.g c) ^ 2 ≤ z) →
    ∑ o : Cube T → Ω, (∏ i, p i (o i)) * dev C s (fun i => b i (o i)) ≤ η

theorem sum_mul_g (C : PairChain) (β : Bool → ℝ) (h : ∑ c, β c = 1) :
    ∑ c, β c * C.g c = (β true - C.w true) * (C.g true - C.g false) := by
  have h1 := C.w_sum
  have h2 := C.g_mean
  rw [Fintype.sum_bool] at h h1 h2
  rw [Fintype.sum_bool]
  linear_combination C.g false * h + h2 - C.g false * h1

theorem sq_sum_mul_g_le (C : PairChain) (β : Bool → ℝ) (h0 : ∀ c, 0 ≤ β c) (h : ∑ c, β c = 1) :
    (∑ c, β c * C.g c) ^ 2 ≤ (C.g true - C.g false) ^ 2 * |β true - C.w true| := by
  have h1 : |β true - C.w true| ≤ 1 := by
    have h2 := C.w_sum
    have h3 := h
    rw [Fintype.sum_bool] at h2 h3
    have p1 := C.w_pos true
    have p2 := C.w_pos false
    have q1 := h0 true
    have q2 := h0 false
    exact abs_le.2 ⟨by linarith only [h2, h3, p1, p2, q1, q2], by linarith only [h2, h3, p1, p2, q1, q2]⟩
  have h4 : (β true - C.w true) ^ 2 ≤ |β true - C.w true| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have h5 : (∑ c, β c * C.g c) ^ 2 = (C.g true - C.g false) ^ 2 * (β true - C.w true) ^ 2 := by
    rw [sum_mul_g C β h]
    ring
  rw [h5]
  exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

theorem sum_mul_sqrt_le {ι : Type} [Fintype ι] (P D : ι → ℝ) (hP : ∀ i, 0 ≤ P i) (hP1 : ∑ i, P i = 1)
    (hD : ∀ i, 0 ≤ D i) : ∑ i, P i * √(D i) ≤ √(∑ i, P i * D i) := by
  have h1 : ∑ i, P i * √(D i) = ∑ i, √(P i) * (√(P i) * √(D i)) :=
    Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP i)]
  have h2 : ∑ i, (√(P i)) ^ 2 = 1 := (Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hP i)).trans hP1
  have h3 : ∑ i, (√(P i) * √(D i)) ^ 2 = ∑ i, P i * D i :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hP i), Real.sq_sqrt (hD i)]
  have h4 : (∑ i, √(P i) * (√(P i) * √(D i))) ^ 2 ≤ (∑ i, (√(P i)) ^ 2) * ∑ i, (√(P i) * √(D i)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(P i)) (fun i => √(P i) * √(D i))
  rw [h2, h3, one_mul] at h4
  rw [h1]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h4)

/-- **One slot.** The lines are independent, and each is close to equilibrium. -/
theorem slotMixes_of_lines {B : Type} [Fintype B] [DecidableEq B] {T : ℕ} (C : PairChain)
    (M : List ((B × Cube T) × (B × Cube T))) (hM : ∀ e ∈ M, e.1.1 = e.2.1) {z z' η : ℝ}
    (hl : ∀ l, LineMixes C (blockOf l M) z' η) (hz : (C.g true - C.g false) ^ 2 * z ≤ z') :
    SlotMixes C M z (√((1 + η) ^ Fintype.card B - 1)) := by
  intro Ω _ p b ψ hp hp1 hb hb1 hbz hψ
  have hP0 : ∀ o : B × Cube T → Ω, 0 ≤ ∏ c, p c (o c) := fun o => Finset.prod_nonneg fun c _ => hp c (o c)
  have hP1 : ∑ o : B × Cube T → Ω, ∏ c, p c (o c) = 1 := sum_law p hp1
  -- the mean over one line
  have hline : ∀ l, 0 ≤ ∑ w : Cube T → Ω, (∏ i, p (l, i) (w i)) * (1 + dev C (blockOf l M) fun i => b (l, i) (w i)) ∧
      ∑ w : Cube T → Ω, (∏ i, p (l, i) (w i)) * (1 + dev C (blockOf l M) fun i => b (l, i) (w i)) ≤ 1 + η := by
    intro l
    refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (Finset.prod_nonneg fun i _ => hp (l, i) (w i))
      (add_nonneg zero_le_one (dev_nonneg C _ _)), ?_⟩
    have h1 : ∑ w : Cube T → Ω, (∏ i, p (l, i) (w i)) * (1 + dev C (blockOf l M) fun i => b (l, i) (w i)) =
        ∑ w : Cube T → Ω, ∏ i, p (l, i) (w i) +
          ∑ w : Cube T → Ω, (∏ i, p (l, i) (w i)) * dev C (blockOf l M) fun i => b (l, i) (w i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have h2 : ∑ w : Cube T → Ω, ∏ i, p (l, i) (w i) = 1 := sum_law (fun i => p (l, i)) fun i => hp1 (l, i)
    have h3 := hl l Ω (fun i => p (l, i)) (fun i => b (l, i)) (fun i => hp (l, i)) (fun i => hp1 (l, i))
      (fun i => hb1 (l, i)) fun i => by
        have h4 : ∑ ω, p (l, i) ω * (∑ c, b (l, i) ω c * C.g c) ^ 2 ≤
            ∑ ω, (C.g true - C.g false) ^ 2 * (p (l, i) ω * |b (l, i) ω true - C.w true|) :=
          Finset.sum_le_sum fun ω _ =>
            (mul_le_mul_of_nonneg_left (sq_sum_mul_g_le C (b (l, i) ω) (hb (l, i) ω) (hb1 (l, i) ω))
              (hp (l, i) ω)).trans_eq (by ring)
        rw [← Finset.mul_sum] at h4
        exact (h4.trans (mul_le_mul_of_nonneg_left (hbz (l, i)) (sq_nonneg _))).trans hz
    rw [h1, h2]
    exact add_le_add le_rfl h3
  -- the mean over all lines
  have hE : ∑ o : B × Cube T → Ω, (∏ c, p c (o c)) * dev C M (fun c => b c (o c)) ≤ (1 + η) ^ Fintype.card B - 1 := by
    have h1 : ∑ o : B × Cube T → Ω, (∏ c, p c (o c)) * (1 + dev C M fun c => b c (o c)) =
        ∏ l, ∑ w : Cube T → Ω, (∏ i, p (l, i) (w i)) * (1 + dev C (blockOf l M) fun i => b (l, i) (w i)) := by
      refine Eq.trans (sum_uncurry _) (Eq.trans (Finset.sum_congr rfl fun O _ => ?_)
        (sum_prod_pi fun (l : B) (w : Cube T → Ω) =>
          (∏ i, p (l, i) (w i)) * (1 + dev C (blockOf l M) fun i => b (l, i) (w i))))
      have k1 : ∏ c : B × Cube T, p c (O c.1 c.2) = ∏ l, ∏ i, p (l, i) (O l i) :=
        Fintype.prod_prod_type fun c : B × Cube T => p c (O c.1 c.2)
      have k2 : 1 + dev C M (fun c => b c (O c.1 c.2)) =
          ∏ l, (1 + dev C (blockOf l M) fun i => b (l, i) (O l i)) :=
        one_add_dev C M hM (fun c => b c (O c.1 c.2)) fun c => hb1 c (O c.1 c.2)
      exact (congrArg₂ (· * ·) k1 k2).trans Finset.prod_mul_distrib.symm
    have h2 : ∑ o : B × Cube T → Ω, (∏ c, p c (o c)) * (1 + dev C M fun c => b c (o c)) =
        ∑ o : B × Cube T → Ω, ∏ c, p c (o c) +
          ∑ o : B × Cube T → Ω, (∏ c, p c (o c)) * dev C M fun c => b c (o c) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have h3 : ∏ l, ∑ w : Cube T → Ω, (∏ i, p (l, i) (w i)) * (1 + dev C (blockOf l M) fun i => b (l, i) (w i)) ≤
        ∏ _l : B, (1 + η) := Finset.prod_le_prod₀ (fun l _ => (hline l).1) fun l _ => (hline l).2
    rw [Finset.prod_const, Finset.card_univ, ← h1, h2, hP1] at h3
    linarith only [h3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun o _ => ?_)
    ((sum_mul_sqrt_le (fun o : B × Cube T → Ω => ∏ c, p c (o c)) (fun o => dev C M fun c => b c (o c)) hP0 hP1
      fun o => dev_nonneg C M _).trans (Real.sqrt_le_sqrt hE))
  rw [abs_mul, abs_of_nonneg (hP0 o)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_sqrt_coef C M (fun x => ∏ c, b c (o c) (x c))
    (sum_law (fun c => b c (o c)) fun c => hb1 c (o c)) (ψ o) (hψ o)) (hP0 o)

/-! ## One slot after the other -/

section Hybrid

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The gates `Ms i` on the slot `i`, for all slots, as an operator on functions. -/
def slotOp (C : PairChain) {N : ℕ} (Ms : Fin N → List (V × V)) (H : (V → Fin N → Bool) → ℝ) (Y : V → Fin N → Bool) :
    ℝ := ∑ Y' : V → Fin N → Bool, (∏ i, ker C (Ms i) (fun c => Y c i) (fun c => Y' c i)) * H Y'

/-- The gates on all slots but the first, for given final labels `y` at the first slot. -/
def tailOp (C : PairChain) {N : ℕ} (Ms : Fin (N + 1) → List (V × V)) (H : (V → Fin (N + 1) → Bool) → ℝ)
    (o : V → Fin N → Bool) (y : V → Bool) : ℝ := slotOp C (fun i => Ms i.succ) (fun Y' => H (consF y Y')) o

theorem slotOp_zero (C : PairChain) (Ms : Fin 0 → List (V × V)) (H : (V → Fin 0 → Bool) → ℝ) (Y : V → Fin 0 → Bool) :
    slotOp C Ms H Y = H Y := by
  unfold slotOp
  refine Eq.trans (Finset.sum_eq_single Y (fun Y' _ h => ?_) fun h => absurd (Finset.mem_univ Y) h) ?_
  · exact (h (funext fun c => funext fun i => i.elim0)).elim
  · rw [Fin.prod_univ_zero, one_mul]

theorem slotOp_consF (C : PairChain) {N : ℕ} (Ms : Fin (N + 1) → List (V × V)) (H : (V → Fin (N + 1) → Bool) → ℝ)
    (y : V → Bool) (Y : V → Fin N → Bool) : slotOp C Ms H (consF y Y) = run C (Ms 0) (tailOp C Ms H Y) y := by
  have h1 : slotOp C Ms H (consF y Y) = ∑ Y' : V → Fin N → Bool, ∑ y' : V → Bool,
      ker C (Ms 0) y y' * ((∏ i : Fin N, ker C (Ms i.succ) (fun c => Y c i) (fun c => Y' c i)) * H (consF y' Y')) := by
    unfold slotOp
    refine Eq.trans (sum_consF _) (Finset.sum_congr rfl fun Y' _ => Finset.sum_congr rfl fun y' _ => ?_)
    have k1 : ∏ i, ker C (Ms i) (fun c => consF y Y c i) (fun c => consF y' Y' c i) =
        ker C (Ms 0) y y' * ∏ i : Fin N, ker C (Ms i.succ) (fun c => Y c i) (fun c => Y' c i) := by
      rw [Fin.prod_univ_succ, col_zero y Y, col_zero y' Y']
      refine congrArg (fun r => ker C (Ms 0) y y' * r) (Finset.prod_congr rfl fun i _ => ?_)
      rw [col_succ y Y i, col_succ y' Y' i]
    exact (congrArg (fun r => r * H (consF y' Y')) k1).trans (mul_assoc _ _ _)
  rw [h1, run_eq_sum_ker, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y' _ => (Finset.mul_sum _ _ _).symm

theorem slotOp_mem (C : PairChain) : ∀ (N : ℕ) (Ms : Fin N → List (V × V)) (H : (V → Fin N → Bool) → ℝ),
    (∀ Y, 0 ≤ H Y ∧ H Y ≤ 1) → ∀ Y, 0 ≤ slotOp C Ms H Y ∧ slotOp C Ms H Y ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro Ms H hH Y
    rw [slotOp_zero]
    exact hH Y
  | succ N ih =>
    intro Ms H hH Y
    have hY : consF (fun c => Y c 0) (fun c i => Y c i.succ) = Y := (consFE V N).right_inv Y
    rw [← hY, slotOp_consF]
    exact run_mem C (Ms 0) (fun y => ih (fun i => Ms i.succ) (fun Y' => H (consF y Y')) (fun Y' => hH _) _) _

theorem slotOp_sum_mul (C : PairChain) {N : ℕ} (Ms : Fin N → List (V × V)) {ι : Type} [Fintype ι] (u : ι → ℝ)
    (H : ι → (V → Fin N → Bool) → ℝ) (Y : V → Fin N → Bool) :
    slotOp C Ms (fun Y' => ∑ j, u j * H j Y') Y = ∑ j, u j * slotOp C Ms (H j) Y := by
  unfold slotOp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun Y' _ => by ring

theorem prodW_cons1 (C : PairChain) {N : ℕ} (β : Bool) (ω : Fin N → Bool) :
    prodW C (cons1 β ω) = C.w β * prodW C ω :=
  (Fin.prod_univ_succ fun i => C.w (cons1 β ω i)).trans (congrArg₂ (· * ·) (congrArg C.w (cons1_zero β ω))
    (Finset.prod_congr rfl fun i _ => congrArg C.w (cons1_succ β ω i)))

/-- Marginal and conditional law of the first label. -/
theorem exists_conditional (C : PairChain) {N : ℕ} {z : ℝ} (lam : (Fin (N + 1) → Bool) → ℝ) (h0 : ∀ Y, 0 ≤ lam Y)
    (h1 : ∑ Y, lam Y = 1) (hz : ∑ Y, |lam Y - prodW C Y| ≤ z) :
    ∃ (mu : (Fin N → Bool) → ℝ) (b : (Fin N → Bool) → Bool → ℝ), (∀ ω, 0 ≤ mu ω) ∧ ∑ ω, mu ω = 1 ∧
      (∀ ω β, 0 ≤ b ω β) ∧ (∀ ω, ∑ β, b ω β = 1) ∧ (∀ ω β, lam (cons1 β ω) = mu ω * b ω β) ∧
      ∑ ω, mu ω * |b ω true - C.w true| ≤ z ∧ ∑ ω, |mu ω - prodW C ω| ≤ z := by
  obtain ⟨mu, hmu⟩ : ∃ mu : (Fin N → Bool) → ℝ, ∀ ω, mu ω = ∑ β : Bool, lam (cons1 β ω) := ⟨_, fun _ => rfl⟩
  have mu0 : ∀ ω, 0 ≤ mu ω := fun ω => by
    rw [hmu]
    exact Finset.sum_nonneg fun β _ => h0 _
  have hle : ∀ ω β, lam (cons1 β ω) ≤ mu ω := fun ω β => by
    rw [hmu]
    exact Finset.single_le_sum (f := fun β : Bool => lam (cons1 β ω)) (fun β _ => h0 _) (Finset.mem_univ β)
  obtain ⟨b, hbdef⟩ : ∃ b : (Fin N → Bool) → Bool → ℝ,
      ∀ ω β, b ω β = if mu ω = 0 then C.w β else lam (cons1 β ω) / mu ω := ⟨_, fun _ _ => rfl⟩
  have hb : ∀ ω β, lam (cons1 β ω) = mu ω * b ω β := by
    intro ω β
    rw [hbdef]
    by_cases h : mu ω = 0
    · rw [ite_eq_left h, h, zero_mul]
      exact le_antisymm ((hle ω β).trans_eq h) (h0 _)
    · rw [ite_eq_right h]
      exact (mul_div_cancel₀ _ h).symm
  have hzz : ∑ ω : Fin N → Bool, ∑ β : Bool, |lam (cons1 β ω) - prodW C (cons1 β ω)| ≤ z :=
    (sum_cons1 fun Y => |lam Y - prodW C Y|).symm.trans_le hz
  have w1 := C.w_sum
  rw [Fintype.sum_bool] at w1
  have p1 := C.w_pos true
  have p2 := C.w_pos false
  refine ⟨mu, b, mu0, ?_, ?_, ?_, hb, ?_, ?_⟩
  · exact (Finset.sum_congr rfl fun ω _ => hmu ω).trans ((sum_cons1 lam).symm.trans h1)
  · intro ω β
    rw [hbdef]
    split_ifs
    · exact (C.w_pos β).le
    · exact div_nonneg (h0 _) (mu0 ω)
  · intro ω
    by_cases h : mu ω = 0
    · refine (Finset.sum_congr rfl fun β _ => ?_).trans C.w_sum
      rw [hbdef, ite_eq_left h]
    · refine (Finset.sum_congr rfl fun β _ => ?_ : ∑ β, b ω β = ∑ β, lam (cons1 β ω) / mu ω).trans ?_
      · rw [hbdef, ite_eq_right h]
      · rw [← Finset.sum_div, ← hmu, div_self h]
  · refine le_trans (Finset.sum_le_sum fun ω _ => ?_) hzz
    have m1 := hmu ω
    rw [Fintype.sum_bool] at m1
    rw [Fintype.sum_bool, prodW_cons1, prodW_cons1]
    have e1 : mu ω * |b ω true - C.w true| = |mu ω * (b ω true - C.w true)| := by
      rw [abs_mul, abs_of_nonneg (mu0 ω)]
    have e2 : mu ω * (b ω true - C.w true) = C.w false * (lam (cons1 true ω) - C.w true * prodW C ω) -
        C.w true * (lam (cons1 false ω) - C.w false * prodW C ω) := by
      have e3 := hb ω true
      linear_combination (-1 : ℝ) * e3 - C.w true * m1 - lam (cons1 true ω) * w1
    rw [e1, e2]
    have a1 : |C.w false * (lam (cons1 true ω) - C.w true * prodW C ω)| ≤
        |lam (cons1 true ω) - C.w true * prodW C ω| := by
      rw [abs_mul, abs_of_pos p2]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [w1, p1])
    have a2 : |C.w true * (lam (cons1 false ω) - C.w false * prodW C ω)| ≤
        |lam (cons1 false ω) - C.w false * prodW C ω| := by
      rw [abs_mul, abs_of_pos p1]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [w1, p2])
    have a3 := abs_le.1 a1
    have a4 := abs_le.1 a2
    exact abs_le.2 ⟨by linarith only [a3.1, a4.2], by linarith only [a3.2, a4.1]⟩
  · refine le_trans (Finset.sum_le_sum fun ω _ => ?_) hzz
    have e1 : mu ω - prodW C ω = ∑ β : Bool, (lam (cons1 β ω) - prodW C (cons1 β ω)) := by
      rw [Finset.sum_sub_distrib, ← hmu, Fintype.sum_bool, prodW_cons1, prodW_cons1]
      linear_combination prodW C ω * w1
    rw [e1]
    exact Finset.abs_sum_le_sum_abs _ _

/-- **One slot after the other.** The laws `lam c` of the cells are close to the product law. -/
theorem hybrid (C : PairChain) {z B : ℝ} : ∀ (N : ℕ) (Ms : Fin N → List (V × V)), (∀ i, SlotMixes C (Ms i) z B) →
    ∀ lam : V → (Fin N → Bool) → ℝ, (∀ c Y, 0 ≤ lam c Y) → (∀ c, ∑ Y, lam c Y = 1) →
      (∀ c, ∑ Y, |lam c Y - prodW C Y| ≤ z) → ∀ H : (V → Fin N → Bool) → ℝ, (∀ Y, 0 ≤ H Y ∧ H Y ≤ 1) →
        |∑ Y : V → Fin N → Bool, (∏ c, lam c (Y c)) * slotOp C Ms H Y -
          ∑ Y : V → Fin N → Bool, (∏ c, prodW C (Y c)) * H Y| ≤ N * B := by
  intro N
  induction N with
  | zero =>
    intro Ms _ lam _ h1 _ H _
    have h2 : ∑ Y : V → Fin 0 → Bool, (∏ c, lam c (Y c)) * slotOp C Ms H Y =
        ∑ Y : V → Fin 0 → Bool, (∏ c, prodW C (Y c)) * H Y := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      have l1 : ∀ c, lam c (Y c) = 1 := by
        intro c
        have l0 : ∑ Y', lam c Y' = lam c (Y c) :=
          Finset.sum_eq_single (Y c) (fun Y' _ h => (h (funext fun i => i.elim0)).elim)
            fun h => absurd (Finset.mem_univ (Y c)) h
        exact l0.symm.trans (h1 c)
      have l2 : ∀ c, prodW C (Y c) = 1 := fun c => by simp [prodW]
      have l3 : ∏ c, lam c (Y c) = ∏ c, prodW C (Y c) :=
        Finset.prod_congr rfl fun c _ => (l1 c).trans (l2 c).symm
      rw [slotOp_zero, l3]
    rw [h2]
    simp
  | succ N ih =>
    intro Ms hM lam h0 h1 hz H hH
    choose mu b mu0 mu1 b0 b1 hb hbz hmz using fun c => exists_conditional C (lam c) (h0 c) (h1 c) (hz c)
    -- the function that is left when the first slot is in equilibrium
    obtain ⟨H', hH'⟩ : ∃ H' : (V → Fin N → Bool) → ℝ, ∀ Y', H' Y' = ∑ y, prodW C y * H (consF y Y') :=
      ⟨_, fun _ => rfl⟩
    have hH'1 : ∀ Y', 0 ≤ H' Y' ∧ H' Y' ≤ 1 := by
      intro Y'
      rw [hH']
      refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (prodW_pos C y).le (hH (consF y Y')).1, ?_⟩
      refine (Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_right (prodW_pos C y).le (hH (consF y Y')).2).trans_eq ?_
      exact sum_prodW C
    have s1 : ∑ Y : V → Fin (N + 1) → Bool, (∏ c, lam c (Y c)) * slotOp C Ms H Y =
        ∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) *
          ∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C (Ms 0) (tailOp C Ms H o) x := by
      refine Eq.trans (sum_consF _) (Finset.sum_congr rfl fun o _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have k1 : ∏ c, lam c (consF y o c) = (∏ c, mu c (o c)) * ∏ c, b c (o c) (y c) :=
        (Finset.prod_congr rfl fun c _ => hb c (o c) (y c)).trans Finset.prod_mul_distrib
      exact (congrArg₂ (· * ·) k1 (slotOp_consF C Ms H y o)).trans (mul_assoc _ _ _)
    have s2 : ∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) * ∑ y, prodW C y * tailOp C Ms H o y =
        ∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) * slotOp C (fun i => Ms i.succ) H' o := by
      refine Finset.sum_congr rfl fun o _ => congrArg (fun r => (∏ c, mu c (o c)) * r) ?_
      have k1 : H' = fun Y' => ∑ y, prodW C y * H (consF y Y') := funext hH'
      rw [k1]
      exact (slotOp_sum_mul C (fun i => Ms i.succ) (fun y : V → Bool => prodW C y) (fun y Y' => H (consF y Y')) o).symm
    have s3 : ∑ Y : V → Fin (N + 1) → Bool, (∏ c, prodW C (Y c)) * H Y =
        ∑ Y' : V → Fin N → Bool, (∏ c, prodW C (Y' c)) * H' Y' := by
      refine Eq.trans (sum_consF _) (Finset.sum_congr rfl fun Y' _ => ?_)
      rw [hH', Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have k1 : ∏ c, prodW C (consF y Y' c) = prodW C y * ∏ c, prodW C (Y' c) :=
        (Finset.prod_congr rfl fun c _ => prodW_cons1 C (y c) (Y' c)).trans Finset.prod_mul_distrib
      rw [k1]
      ring
    have d1 : |∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) *
        (∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C (Ms 0) (tailOp C Ms H o) x -
          ∑ y, prodW C y * tailOp C Ms H o y)| ≤ B :=
      hM 0 (Fin N → Bool) mu b (tailOp C Ms H) mu0 mu1 b0 b1 hbz fun o y =>
        slotOp_mem C N (fun i => Ms i.succ) (fun Y' => H (consF y Y')) (fun Y' => hH _) o
    have d2 := ih (fun i => Ms i.succ) (fun i => hM i.succ) mu mu0 mu1 hmz H' hH'1
    have d3 : ∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) *
        (∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C (Ms 0) (tailOp C Ms H o) x -
          ∑ y, prodW C y * tailOp C Ms H o y) =
        ∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) *
          ∑ x : V → Bool, (∏ c, b c (o c) (x c)) * run C (Ms 0) (tailOp C Ms H o) x -
        ∑ o : V → Fin N → Bool, (∏ c, mu c (o c)) * ∑ y, prodW C y * tailOp C Ms H o y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun o _ => mul_sub _ _ _
    rw [d3, ← s1, s2] at d1
    rw [s3]
    have d4 := abs_le.1 d1
    have d5 := abs_le.1 d2
    have hN : ((N + 1 : ℕ) : ℝ) * B = N * B + B := by
      push_cast
      ring
    rw [hN]
    exact abs_le.2 ⟨by linarith only [d4.1, d5.1], by linarith only [d4.2, d5.2]⟩

end Hybrid

/-! ## Layers and sweeps in blocks -/

section Sweeps

variable {V W ι : Type}

theorem isLayer_map (σ : V ≃ W) {low : V → Prop} {up : V → V} {L : List (V × V)} (h : IsLayer low up L) :
    IsLayer (fun w => low (σ.symm w)) (fun w => σ (up (σ.symm w))) (L.map (Prod.map σ σ)) := by
  have hinj : Function.Injective (Prod.map σ σ) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    exact Prod.ext (σ.injective (congrArg Prod.fst hab)) (σ.injective (congrArg Prod.snd hab))
  refine ⟨List.Nodup.map hinj h.1, fun e => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨e', he', rfl⟩
    obtain ⟨h1, h2⟩ := (h.2 e').1 he'
    have h3 : σ.symm (σ e'.1) = e'.1 := σ.symm_apply_apply _
    refine ⟨?_, ?_⟩
    · change low (σ.symm (σ e'.1))
      rw [h3]
      exact h1
    · change σ e'.2 = σ (up (σ.symm (σ e'.1)))
      rw [h3, h2]
  · rintro ⟨h1, h2⟩
    have h3 : e.2 = σ (up (σ.symm e.1)) := h2
    refine ⟨(σ.symm e.1, σ.symm e.2), (h.2 _).2 ⟨h1, ?_⟩,
      Prod.ext (σ.apply_symm_apply e.1) (σ.apply_symm_apply e.2)⟩
    change σ.symm e.2 = up (σ.symm e.1)
    rw [h3, σ.symm_apply_apply]

theorem isSweepOf_map (σ : V ≃ W) {low : ι → V → Prop} {up : ι → V → V} (ds : List ι) (M : List (V × V))
    (h : IsSweepOf low up ds M) :
    IsSweepOf (fun j w => low j (σ.symm w)) (fun j w => σ (up j (σ.symm w))) ds (M.map (Prod.map σ σ)) := by
  induction ds generalizing M with
  | nil =>
    have h1 : M = [] := h
    subst h1
    exact rfl
  | cons j ds ih =>
    obtain ⟨L, M', hL, hM', h1⟩ := h
    exact ⟨L.map (Prod.map σ σ), M'.map (Prod.map σ σ), isLayer_map σ hL, ih M' hM', by rw [h1, List.map_append]⟩

theorem mem_isSweepOf {low : ι → V → Prop} {up : ι → V → V} (ds : List ι) (M : List (V × V))
    (h : IsSweepOf low up ds M) (e : V × V) (he : e ∈ M) : ∃ j, e.2 = up j e.1 := by
  induction ds generalizing M with
  | nil =>
    have h1 : M = [] := h
    rw [h1] at he
    exact absurd he List.not_mem_nil
  | cons j ds ih =>
    obtain ⟨L, M', hL, hM', h1⟩ := h
    rw [h1] at he
    rcases List.mem_append.1 he with h2 | h2
    · exact ⟨j, ((hL.2 e).1 h2).2⟩
    · exact ih M' hM' h2

variable {B : Type} [DecidableEq B]

theorem pick_eq {l : B} {e : (B × W) × (B × W)} {b : W × W}
    (h : (if e.1.1 = l then some (e.1.2, e.2.2) else none) = some b) : e.1.1 = l ∧ (e.1.2, e.2.2) = b := by
  by_cases hl : e.1.1 = l
  · rw [ite_eq_left hl] at h
    exact ⟨hl, Option.some.inj h⟩
  · rw [ite_eq_right hl] at h
    exact (Option.some_ne_none b h.symm).elim

theorem isLayer_block (l : B) {low : B × W → Prop} {up : B × W → B × W} {low' : W → Prop} {up' : W → W}
    {L : List ((B × W) × (B × W))} (h : IsLayer low up L) (hlow : ∀ w, low (l, w) ↔ low' w)
    (hup : ∀ w, up (l, w) = (l, up' w)) : IsLayer low' up' (blockOf l L) := by
  refine ⟨?_, fun e => ?_⟩
  · unfold blockOf
    refine List.pairwise_filterMap.2 (List.Pairwise.imp_of_mem ?_ h.1)
    intro e e' he he' hne b hb b' hb' hbb'
    obtain ⟨h1, h2⟩ := pick_eq (l := l) (e := e) hb
    obtain ⟨h1', h2'⟩ := pick_eq (l := l) (e := e') hb'
    have h3 : (e.1.2, e.2.2) = (e'.1.2, e'.2.2) := h2.trans (hbb'.trans h2'.symm)
    have h4 : e.1 = e'.1 := Prod.ext (h1.trans h1'.symm) (congrArg Prod.fst h3)
    have h5 : e.2 = e'.2 := by rw [((h.2 e).1 he).2, ((h.2 e').1 he').2, h4]
    exact hne (Prod.ext h4 h5)
  · constructor
    · intro he
      obtain ⟨e', he', hb⟩ := List.mem_filterMap.1 he
      obtain ⟨h1, h2⟩ := pick_eq (l := l) (e := e') hb
      obtain ⟨h3, h4⟩ := (h.2 e').1 he'
      have h5 : e'.1 = (l, e.1) := Prod.ext h1 (congrArg Prod.fst h2)
      have h6 : e'.2.2 = e.2 := congrArg Prod.snd h2
      rw [h5] at h3 h4
      rw [hup] at h4
      exact ⟨(hlow _).1 h3, h6.symm.trans (congrArg Prod.snd h4)⟩
    · rintro ⟨h1, h2⟩
      refine List.mem_filterMap.2 ⟨((l, e.1), (l, up' e.1)), (h.2 _).2 ⟨(hlow _).2 h1, (hup _).symm⟩, ?_⟩
      refine Eq.trans (ite_eq_left rfl) ?_
      exact congrArg some (Prod.ext rfl h2.symm)

theorem isSweepOf_block (l : B) {low : ι → B × W → Prop} {up : ι → B × W → B × W} {low' : ι → W → Prop}
    {up' : ι → W → W} (ds : List ι) (M : List ((B × W) × (B × W))) (h : IsSweepOf low up ds M)
    (hlow : ∀ j w, low j (l, w) ↔ low' j w) (hup : ∀ j w, up j (l, w) = (l, up' j w)) :
    IsSweepOf low' up' ds (blockOf l M) := by
  induction ds generalizing M with
  | nil =>
    have h1 : M = [] := h
    subst h1
    exact rfl
  | cons j ds ih =>
    obtain ⟨L, M', hL, hM', h1⟩ := h
    exact ⟨blockOf l L, blockOf l M', isLayer_block l hL (hlow j) (hup j), ih M' hM', by rw [h1, blockOf_append]⟩

end Sweeps

/-! ## The sites of the circuit -/

section Sites

variable {T m N a : ℕ}

theorem map_eq_self {α : Type} (f : α → α) (h : ∀ x, f x = x) (l : List α) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, h, ih]

/-- The gates in the slot `u`. -/
def slotGates (M : List (Site T m N a × Site T m N a)) (u : Slot N a) : List (Cell T m × Cell T m) :=
  blockOf u (M.map (Prod.map (Equiv.prodComm (Cell T m) (Slot N a)) (Equiv.prodComm (Cell T m) (Slot N a))))

/-- The same gates, with the last coordinate of the cell first. -/
def slotGates' (M : List (Site T m N a × Site T m N a)) (u : Slot N a) :
    List ((Fin (2 ^ m) × Cube T) × (Fin (2 ^ m) × Cube T)) :=
  (slotGates M u).map (Prod.map (Equiv.prodComm (Cube T) (Fin (2 ^ m))) (Equiv.prodComm (Cube T) (Fin (2 ^ m))))

theorem isSweepOf_slotGates {ds : List (Fin T)} {M : List (Site T m N a × Site T m N a)} (h : SiteSweep ds M)
    (u : Slot N a) : IsSweepOf (fun (j : Fin T) (c : Cell T m) => c.1 j = false)
      (fun j c => (Function.update c.1 j true, c.2)) ds (slotGates M u) := by
  have h1 := isSweepOf_map (Equiv.prodComm (Cell T m) (Slot N a)) ds M h
  exact isSweepOf_block u ds _ h1 (fun _ _ => Iff.rfl) fun _ _ => rfl

theorem isSweepOf_slotGates' {ds : List (Fin T)} {M : List (Site T m N a × Site T m N a)} (h : SiteSweep ds M)
    (u : Slot N a) : IsSweepOf (fun (j : Fin T) (c : Fin (2 ^ m) × Cube T) => c.2 j = false)
      (fun j c => (c.1, Function.update c.2 j true)) ds (slotGates' M u) := by
  have h1 := isSweepOf_map (Equiv.prodComm (Cube T) (Fin (2 ^ m))) ds (slotGates M u) (isSweepOf_slotGates h u)
  exact h1

theorem cubeSweep_line {ds : List (Fin T)} {M : List (Site T m N a × Site T m N a)} (h : SiteSweep ds M)
    (u : Slot N a) (p : Fin (2 ^ m)) : CubeSweep ds (blockOf p (slotGates' M u)) := by
  unfold CubeSweep
  exact isSweepOf_block p ds _ (isSweepOf_slotGates' h u) (fun _ _ => Iff.rfl) fun _ _ => rfl

theorem slotGates'_block {ds : List (Fin T)} {M : List (Site T m N a × Site T m N a)} (h : SiteSweep ds M)
    (u : Slot N a) : ∀ e ∈ slotGates' M u, e.1.1 = e.2.1 := by
  intro e he
  obtain ⟨j, hj⟩ := mem_isSweepOf ds _ (isSweepOf_slotGates' h u) e he
  exact (congrArg Prod.fst hj).symm

theorem siteSweep_slot {ds : List (Fin T)} {M : List (Site T m N a × Site T m N a)} (h : SiteSweep ds M) :
    ∀ e ∈ M, e.1.2 = e.2.2 := by
  intro e he
  obtain ⟨j, hj⟩ := mem_isSweepOf ds M h e he
  exact (congrArg Prod.snd hj).symm

/-- Gates inside slots act on functions of the sites outside the hub through the slots outside the hub only. -/
theorem run_rest (C : PairChain) (M : List (Site T m N a × Site T m N a)) (hM : ∀ e ∈ M, e.1.2 = e.2.2)
    (H : (Cell T m → Fin N → Bool) → ℝ) (x : Site T m N a → Bool) :
    run C M (fun y => H (rest y)) x = slotOp C (fun i => slotGates M (Sum.inl i)) H (rest x) := by
  set σ := Equiv.prodComm (Cell T m) (Slot N a)
  set M' := M.map (Prod.map σ σ)
  have hMb : ∀ e ∈ M', e.1.1 = e.2.1 := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact hM e' he'
  have h1 : run C M (fun y => H (rest y)) x =
      run C M' (fun y : Slot N a × Cell T m → Bool => H fun c i => y (Sum.inl i, c)) (fun v => x (v.2, v.1)) :=
    (run_equiv C σ M (fun y : Slot N a × Cell T m → Bool => H fun c i => y (Sum.inl i, c)) fun v => x (v.2, v.1)).symm
  -- a function of the slots outside the hub as a combination of products over all slots
  obtain ⟨φ, hφl, hφr⟩ : ∃ φ : (Cell T m → Fin N → Bool) → Slot N a → (Cell T m → Bool) → ℝ,
      (∀ Y' i y, φ Y' (Sum.inl i) y = if y = (fun c => Y' c i) then 1 else 0) ∧ ∀ Y' j y, φ Y' (Sum.inr j) y = 1 :=
    ⟨fun Y' u => Sum.elim (fun i y => if y = (fun c => Y' c i) then 1 else 0) (fun _ _ => 1) u,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have h2 : (fun y : Slot N a × Cell T m → Bool => H fun c i => y (Sum.inl i, c)) =
      fun y => ∑ Y' : Cell T m → Fin N → Bool, H Y' * ∏ u, φ Y' u fun c => y (u, c) := by
    funext y
    refine Eq.symm (Eq.trans (Finset.sum_eq_single (fun c i => y (Sum.inl i, c)) (fun Y' _ hY => ?_)
      fun h => absurd (Finset.mem_univ _) h) ?_)
    · have h3 : ∃ i, (fun c => y (Sum.inl i, c)) ≠ fun c => Y' c i := by
        by_contra hno
        push Not at hno
        exact hY (funext fun c => funext fun i => (congrFun (hno i) c).symm)
      obtain ⟨i, hi⟩ := h3
      have h4 : φ Y' (Sum.inl i) (fun c => y (Sum.inl i, c)) = 0 := by rw [hφl, ite_eq_right hi]
      have h5 : ∏ u, φ Y' u (fun c => y (u, c)) = 0 := Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) h4
      rw [h5, mul_zero]
    · have h5 : ∏ u, φ (fun c i => y (Sum.inl i, c)) u (fun c => y (u, c)) = 1 := by
        refine Finset.prod_eq_one fun u _ => ?_
        rcases u with i | j
        · exact (hφl _ i _).trans (ite_eq_left rfl)
        · exact hφr _ _ _
      rw [h5, mul_one]
  rw [h1, h2]
  refine (run_sum_mul C M' H (fun Y' y => ∏ u, φ Y' u fun c => y (u, c)) _).trans ?_
  unfold slotOp
  refine Finset.sum_congr rfl fun Y' _ => ?_
  have h6 : run C M' (fun y => ∏ u, φ Y' u fun c => y (u, c)) (fun v => x (v.2, v.1)) =
      ∏ u, run C (blockOf u M') (φ Y' u) fun c => x (c, u) := run_prod C M' hMb (φ Y') fun v => x (v.2, v.1)
  have h7 : ∏ u, run C (blockOf u M') (φ Y' u) (fun c => x (c, u)) =
      (∏ i : Fin N, run C (blockOf (Sum.inl i) M') (φ Y' (Sum.inl i)) fun c => x (c, Sum.inl i)) *
        ∏ j : Fin a, run C (blockOf (Sum.inr j) M') (φ Y' (Sum.inr j)) fun c => x (c, Sum.inr j) :=
    Fintype.prod_sum_type fun u : Slot N a => run C (blockOf u M') (φ Y' u) fun c => x (c, u)
  have h8 : ∏ j : Fin a, run C (blockOf (Sum.inr j) M') (φ Y' (Sum.inr j)) (fun c => x (c, Sum.inr j)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    have h9 : φ Y' (Sum.inr j) = fun _ => (1 : ℝ) := funext (hφr Y' j)
    rw [h9, run_const]
  have h10 : ∀ i : Fin N, run C (blockOf (Sum.inl i) M') (φ Y' (Sum.inl i)) (fun c => x (c, Sum.inl i)) =
      ker C (slotGates M (Sum.inl i)) (fun c => rest x c i) fun c => Y' c i := by
    intro i
    have h11 : φ Y' (Sum.inl i) = fun y => if y = (fun c => Y' c i) then (1 : ℝ) else 0 := funext (hφl Y' i)
    exact congrArg (fun F => run C (blockOf (Sum.inl i) M') F fun c => x (c, Sum.inl i)) h11
  have h12 := h6.trans (h7.trans ((congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => h10 i) h8).trans (mul_one _)))
  exact (congrArg (fun r => H Y' * r) h12).trans (mul_comm _ _)

/-- One slot of the circuit. -/
theorem slotMixes_slotGates (C : PairChain) {z z' η : ℝ} {ds : List (Fin T)} {M : List (Site T m N a × Site T m N a)}
    (h : SiteSweep ds M) (hl : ∀ s : List (Cube T × Cube T), CubeSweep ds s → LineMixes C s z' η)
    (hz : (C.g true - C.g false) ^ 2 * z ≤ z') (u : Slot N a) :
    SlotMixes C (slotGates M u) z (√((1 + η) ^ 2 ^ m - 1)) := by
  have h1 := slotMixes_of_lines C (slotGates' M u) (slotGates'_block h u) (fun p => hl _ (cubeSweep_line h u p)) hz
  rw [Fintype.card_fin] at h1
  have h2 := h1.map_equiv (Equiv.prodComm (Cube T) (Fin (2 ^ m))).symm
  have h3 : (slotGates' M u).map (Prod.map (Equiv.prodComm (Cube T) (Fin (2 ^ m))).symm
      (Equiv.prodComm (Cube T) (Fin (2 ^ m))).symm) = slotGates M u := by
    unfold slotGates'
    rw [List.map_map]
    exact map_eq_self _ (fun _ => rfl) _
  rw [h3] at h2
  exact h2

end Sites

end Mid

open Mid

/-- **The middle part.** One layer in each direction of the cube, in any order, brings the law outside the hub close to the
product law. -/
theorem midTheorem (C : PairChain) (h : LineDecay C) : MidTheorem C := by
  intro κ hκ1 hκ2
  obtain ⟨Λ, z₀, hΛ, hz₀, hL⟩ := h κ hκ1 hκ2
  have hκ0 : 0 < κ := (sq_nonneg _).trans_lt hκ1
  have hζ : 0 < min z₀ 1 := lt_min hz₀ one_pos
  have hΓ : 0 ≤ (C.g true - C.g false) ^ 2 := sq_nonneg _
  have hΓ1 : 0 < 1 + (C.g true - C.g false) ^ 2 := add_pos_of_pos_of_nonneg one_pos hΓ
  refine ⟨Λ, min z₀ 1 / (1 + (C.g true - C.g false) ^ 2), hΛ, div_pos hζ hΓ1, ?_⟩
  intro T m N a ds M hds hM lam l0 l1 lz H hH
  have hη : 0 ≤ Λ * (2 * κ) ^ T := mul_nonneg hΛ.le (pow_nonneg (mul_nonneg zero_le_two hκ0.le) T)
  have hline : ∀ s : List (Cube T × Cube T), CubeSweep ds s → LineMixes C s (min z₀ 1) (Λ * (2 * κ) ^ T) := by
    intro s hs Ω _ p b h1 h2 h3 h4
    have h5 := hL T ds s hds hs Ω p b (min z₀ 1) h1 h2 h3 h4 (min_le_left _ _)
    exact le_trans h5 (mul_le_of_le_one_right hη (min_le_right _ _))
  have hz : (C.g true - C.g false) ^ 2 * (min z₀ 1 / (1 + (C.g true - C.g false) ^ 2)) ≤ min z₀ 1 := by
    rw [mul_div_assoc', div_le_iff₀ hΓ1]
    nlinarith only [hζ.le]
  exact ⟨slotOp C (fun i => slotGates M (Sum.inl i)) H, fun x => run_rest C M (siteSweep_slot hM) H x,
    hybrid C N (fun i => slotGates M (Sum.inl i)) (fun i => slotMixes_slotGates C hM hline hz (Sum.inl i))
      lam l0 l1 lz H hH⟩

end HubCircuit

end StrongDesign

end
