import Designs.Model.TwoQueries.Statement
import Designs.Strong.Additive.SecondMoments.Sweeps.HypercubeStatement
import Designs.TwoCopies.ConnectedBlocks.EquilibrationStatement
import Misc.Designs.Sharpenings.HubCircuit.Statement

/-!
# A strong 2-design with few gates: the circuit, the two chains and the intermediate statements

Proof plan: `Misc/Designs/Sharpenings/HubCircuit/BLUEPRINT.md`.

The sites are pairs `(c, u)` of a cell `c = (t, p)`, `t ∈ {0,1}^T`, `p < 2^m`, and a slot `u ∈ Fin N ⊕ Fin a`. The hub is the
set of the sites with a slot in `Fin a`. The circuit first scrambles every cell, the hub, every cell and the hub; then it
applies one layer of gates for each of the `T` coordinates of `t`, on all sites; then it applies the first part in reverse.

Two queries in opposite directions follow the chain of active sets, two in the same direction the chain of labels. Both are
Markov chains on `{0,1}^sites` in which a gate acts on the values at its two sites (`PairChain`), and both act in the same way
on the orthonormal functions `1, g` of one site (`K_left`, `K_right`, `K_both`).

## Main definitions

* `PairChain`, `act`, `run`: a chain given by a kernel on pairs of bits; one gate and a list of gates, as operators on functions.
* `activeChain`, `labelChain`: the two chains.
* `MixesActive`, `MixesParity`: the mean of a test function at the end depends little on the nonempty start, or on the start of
  given parity.
* `hubCircuit`: the circuit.

## Main statements, proved in the other files of this folder

* `LineDecay`, `MidTheorem`: the layers in the middle.
* `ActiveScrambler`, `LabelScrambler`; `ActiveReduction`, `LabelReduction`; `ActiveHub`, `LabelHub`.

## Main results of this file

* `run_append`, `run_embed`, `run_equiv`, `run_prod`, `run_blocks`, `sum_prodW_run`: calculus of gate lists.
* `length_hubCircuit`: the number of gates.
-/

open Finset

noncomputable section

namespace StrongDesign

namespace HubCircuit

/-! ## Chains given by a kernel on pairs of bits -/

/-- A Markov kernel `K` on pairs of bits with the stationary law `w ⊗ w`. The functions `1, g` are orthonormal in `L²(w)`, and
`K` is the projection to the span of `1` and `ρ (g ⊗ 1 + 1 ⊗ g) + τ g ⊗ g`. -/
structure PairChain where
  K : Bool → Bool → Bool → Bool → ℝ
  K_nonneg : ∀ a b a' b', 0 ≤ K a b a' b'
  K_sum : ∀ a b, ∑ a', ∑ b', K a b a' b' = 1
  w : Bool → ℝ
  w_pos : ∀ a, 0 < w a
  w_sum : ∑ a, w a = 1
  stat : ∀ a' b', ∑ a, ∑ b, w a * w b * K a b a' b' = w a' * w b'
  g : Bool → ℝ
  g_mean : ∑ a, w a * g a = 0
  g_sq : ∑ a, w a * g a ^ 2 = 1
  ρ : ℝ
  τ : ℝ
  ρ_nonneg : 0 ≤ ρ
  τ_nonneg : 0 ≤ τ
  norm_eq : 2 * ρ ^ 2 + τ ^ 2 = 1
  K_left : ∀ a b, ∑ a', ∑ b', K a b a' b' * g a' = ρ * (ρ * (g a + g b) + τ * (g a * g b))
  K_right : ∀ a b, ∑ a', ∑ b', K a b a' b' * g b' = ρ * (ρ * (g a + g b) + τ * (g a * g b))
  K_both : ∀ a b, ∑ a', ∑ b', K a b a' b' * (g a' * g b') = τ * (ρ * (g a + g b) + τ * (g a * g b))

section Run

variable {V : Type} [DecidableEq V]

/-- One gate at the sites `e.1`, `e.2`: the mean of `f` after the gate, as a function of the state before it. -/
def act (C : PairChain) (e : V × V) (f : (V → Bool) → ℝ) (x : V → Bool) : ℝ :=
  ∑ a, ∑ b, C.K (x e.1) (x e.2) a b * f (Function.update (Function.update x e.1 a) e.2 b)

/-- The mean of `f` after the gates of the list, as a function of the starting state. The head of the list acts first. -/
def run (C : PairChain) : List (V × V) → ((V → Bool) → ℝ) → (V → Bool) → ℝ
  | [], f => f
  | e :: S, f => act C e (run C S f)

theorem run_nil (C : PairChain) (f : (V → Bool) → ℝ) : run C [] f = f := rfl

theorem run_cons (C : PairChain) (e : V × V) (S : List (V × V)) (f : (V → Bool) → ℝ) :
    run C (e :: S) f = act C e (run C S f) := rfl

theorem run_append (C : PairChain) (S S' : List (V × V)) (f : (V → Bool) → ℝ) :
    run C (S ++ S') f = run C S (run C S' f) := by
  induction S with
  | nil => rfl
  | cons e S ih => rw [List.cons_append, run_cons, run_cons, ih]

theorem act_const (C : PairChain) (e : V × V) (c : ℝ) (x : V → Bool) : act C e (fun _ => c) x = c := by
  simp only [act, ← Finset.sum_mul, C.K_sum, one_mul]

theorem run_const (C : PairChain) (S : List (V × V)) (c : ℝ) (x : V → Bool) : run C S (fun _ => c) x = c := by
  induction S generalizing x with
  | nil => rfl
  | cons e S ih => rw [run_cons, show run C S (fun _ => c) = fun _ => c from funext ih, act_const]

theorem act_add (C : PairChain) (e : V × V) (f f' : (V → Bool) → ℝ) (x : V → Bool) :
    act C e (fun y => f y + f' y) x = act C e f x + act C e f' x := by
  simp only [act, mul_add, Finset.sum_add_distrib]

theorem run_add (C : PairChain) (S : List (V × V)) (f f' : (V → Bool) → ℝ) (x : V → Bool) :
    run C S (fun y => f y + f' y) x = run C S f x + run C S f' x := by
  induction S generalizing x with
  | nil => rfl
  | cons e S ih =>
    rw [run_cons, show run C S (fun y => f y + f' y) = fun y => run C S f y + run C S f' y from funext ih, act_add]
    rfl

theorem act_const_mul (C : PairChain) (e : V × V) (c : ℝ) (f : (V → Bool) → ℝ) (x : V → Bool) :
    act C e (fun y => c * f y) x = c * act C e f x := by
  unfold act
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem run_const_mul (C : PairChain) (S : List (V × V)) (c : ℝ) (f : (V → Bool) → ℝ) (x : V → Bool) :
    run C S (fun y => c * f y) x = c * run C S f x := by
  induction S generalizing x with
  | nil => rfl
  | cons e S ih =>
    rw [run_cons, show run C S (fun y => c * f y) = fun y => c * run C S f y from funext ih, act_const_mul]
    rfl

theorem run_sub (C : PairChain) (S : List (V × V)) (f f' : (V → Bool) → ℝ) (x : V → Bool) :
    run C S (fun y => f y - f' y) x = run C S f x - run C S f' x := by
  have h : (fun y => f y - f' y) = fun y => f y + (-1) * f' y := funext fun y => by ring
  rw [h, run_add, run_const_mul]
  ring

theorem act_sum_mul (C : PairChain) (e : V × V) {ι : Type*} [Fintype ι] (c : ι → ℝ) (h : ι → (V → Bool) → ℝ)
    (x : V → Bool) : act C e (fun y => ∑ i, c i * h i y) x = ∑ i, c i * act C e (h i) x := by
  simp only [act, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Finite linear combinations. -/
theorem run_sum_mul (C : PairChain) (S : List (V × V)) {ι : Type*} [Fintype ι] (c : ι → ℝ) (h : ι → (V → Bool) → ℝ)
    (x : V → Bool) : run C S (fun y => ∑ i, c i * h i y) x = ∑ i, c i * run C S (h i) x := by
  induction S generalizing x with
  | nil => rfl
  | cons e S ih =>
    rw [run_cons, show run C S (fun y => ∑ i, c i * h i y) = fun y => ∑ i, c i * run C S (h i) y from funext ih,
      act_sum_mul]
    rfl

/-- Monotonicity on a set `I` of states that the gates do not leave. -/
theorem run_le_on (C : PairChain) (S : List (V × V)) (I : (V → Bool) → Prop)
    (hI : ∀ e ∈ S, ∀ x, I x → ∀ a b, C.K (x e.1) (x e.2) a b ≠ 0 →
      I (Function.update (Function.update x e.1 a) e.2 b))
    {f f' : (V → Bool) → ℝ} (h : ∀ x, I x → f x ≤ f' x) (x : V → Bool) (hx : I x) : run C S f x ≤ run C S f' x := by
  induction S generalizing x with
  | nil => exact h x hx
  | cons e S ih =>
    rw [run_cons, run_cons]
    unfold act
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    by_cases h0 : C.K (x e.1) (x e.2) a b = 0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (ih (fun e' he' => hI e' (List.mem_cons_of_mem _ he')) _ (hI e List.mem_cons_self x hx a b h0))
        (C.K_nonneg _ _ _ _)

theorem run_mono (C : PairChain) (S : List (V × V)) {f f' : (V → Bool) → ℝ} (h : ∀ x, f x ≤ f' x) (x : V → Bool) :
    run C S f x ≤ run C S f' x :=
  run_le_on C S (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun x _ => h x) x trivial

/-- Test functions stay test functions. -/
theorem run_mem (C : PairChain) (S : List (V × V)) {f : (V → Bool) → ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : V → Bool) :
    0 ≤ run C S f x ∧ run C S f x ≤ 1 := by
  constructor
  · rw [← run_const C S 0 x]
    exact run_mono C S (fun y => (h y).1) x
  · rw [← run_const C S 1 x]
    exact run_mono C S (fun y => (h y).2) x

/-- If `|f - f'| ≤ u` at all states of a set that the gates do not leave, then the means differ by at most that of `u`. -/
theorem run_abs_sub_le_on (C : PairChain) (S : List (V × V)) (I : (V → Bool) → Prop)
    (hI : ∀ e ∈ S, ∀ x, I x → ∀ a b, C.K (x e.1) (x e.2) a b ≠ 0 →
      I (Function.update (Function.update x e.1 a) e.2 b))
    {f f' u : (V → Bool) → ℝ} (h : ∀ x, I x → |f x - f' x| ≤ u x) (x : V → Bool) (hx : I x) :
    |run C S f x - run C S f' x| ≤ run C S u x := by
  have h1 := run_le_on C S I hI (f := f) (f' := fun y => f' y + u y)
    (fun y hy => show f y ≤ f' y + u y by linarith only [(abs_le.1 (h y hy)).2]) x hx
  have h2 := run_le_on C S I hI (f := f') (f' := fun y => f y + u y)
    (fun y hy => show f' y ≤ f y + u y by linarith only [(abs_le.1 (h y hy)).1]) x hx
  rw [run_add] at h1 h2
  exact abs_le.2 ⟨by linarith only [h2], by linarith only [h1]⟩

theorem run_abs_sub_le (C : PairChain) (S : List (V × V)) {f f' u : (V → Bool) → ℝ} (h : ∀ x, |f x - f' x| ≤ u x)
    (x : V → Bool) : |run C S f x - run C S f' x| ≤ run C S u x :=
  run_abs_sub_le_on C S (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) (fun x _ => h x) x trivial

/-- Gates that do not change `f`. -/
theorem run_of_indep (C : PairChain) (S : List (V × V)) {f : (V → Bool) → ℝ}
    (h : ∀ e ∈ S, ∀ (x : V → Bool) (a b : Bool), f (Function.update (Function.update x e.1 a) e.2 b) = f x) :
    run C S f = f := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    rw [run_cons, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    funext x
    have h1 : act C e f x = act C e (fun _ => f x) x := by
      unfold act
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h e List.mem_cons_self x a b]
    rw [h1, act_const]

/-! ### Changing the set of sites -/

variable {W : Type} [DecidableEq W]

/-- Gates on the image of an injective map `ι`: the other sites are spectators. -/
theorem run_embed (C : PairChain) {ι : W → V} (hι : Function.Injective ι) (S : List (W × W)) (f : (V → Bool) → ℝ)
    (x : V → Bool) :
    run C (S.map (Prod.map ι ι)) f x = run C S (fun y => f (Function.extend ι y x)) (x ∘ ι) := by
  induction S generalizing x with
  | nil =>
    change f x = f (Function.extend ι (x ∘ ι) x)
    congr 1
    funext v
    by_cases h : ∃ i, ι i = v
    · obtain ⟨i, rfl⟩ := h
      exact (hι.extend_apply (x ∘ ι) x i).symm
    · rw [Function.extend_apply' _ _ _ h]
  | cons e S ih =>
    rw [List.map_cons, run_cons, run_cons]
    unfold act
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 : Function.update (Function.update x (ι e.1) a) (ι e.2) b ∘ ι =
        Function.update (Function.update (x ∘ ι) e.1 a) e.2 b := by
      funext i
      simp only [Function.comp_apply, Function.update_apply, hι.eq_iff]
    have h2 : ∀ y : W → Bool, Function.extend ι y (Function.update (Function.update x (ι e.1) a) (ι e.2) b) =
        Function.extend ι y x := by
      intro y
      funext v
      by_cases h : ∃ i, ι i = v
      · obtain ⟨i, rfl⟩ := h
        rw [hι.extend_apply, hι.extend_apply]
      · have n1 : v ≠ ι e.1 := fun h' => h ⟨e.1, h'.symm⟩
        have n2 : v ≠ ι e.2 := fun h' => h ⟨e.2, h'.symm⟩
        rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Function.update_of_ne n2,
          Function.update_of_ne n1]
    change C.K (x (ι e.1)) (x (ι e.2)) a b *
        run C (S.map (Prod.map ι ι)) f (Function.update (Function.update x (ι e.1) a) (ι e.2) b) =
      C.K (x (ι e.1)) (x (ι e.2)) a b *
        run C S (fun y => f (Function.extend ι y x)) (Function.update (Function.update (x ∘ ι) e.1 a) e.2 b)
    rw [ih, h1]
    simp only [h2]

/-- Relabelling the sites. -/
theorem run_equiv (C : PairChain) (σ : W ≃ V) (S : List (W × W)) (f : (V → Bool) → ℝ) (x : V → Bool) :
    run C (S.map (Prod.map σ σ)) f x = run C S (fun y => f (y ∘ σ.symm)) (x ∘ σ) := by
  rw [run_embed C σ.injective]
  have h : ∀ y : W → Bool, Function.extend σ y x = y ∘ σ.symm := by
    intro y
    funext v
    obtain ⟨i, rfl⟩ := σ.surjective v
    rw [σ.injective.extend_apply, Function.comp_apply, Equiv.symm_apply_apply]
  simp only [h]

/-! ### Exchanging two values with a pair of bits -/

/-- The map that exchanges the values at the sites `i`, `j` with a pair of bits. -/
def swapPair (i j : V) (p : (V → Bool) × Bool × Bool) : (V → Bool) × Bool × Bool :=
  (Function.update (Function.update p.1 i p.2.1) j p.2.2, p.1 i, p.1 j)

theorem swapPair_involutive {i j : V} (h : i ≠ j) : Function.Involutive (swapPair i j) := by
  rintro ⟨x, a, b⟩
  have h1 : Function.update (Function.update x i a) j b i = a := by
    rw [Function.update_of_ne h, Function.update_self]
  have h2 : Function.update (Function.update x i a) j b j = b := Function.update_self _ _ _
  refine Prod.ext ?_ (Prod.ext h1 h2)
  funext v
  change Function.update (Function.update (Function.update (Function.update x i a) j b) i (x i)) j (x j) v = x v
  by_cases hj : v = j
  · rw [hj, Function.update_self]
  by_cases hi : v = i
  · rw [hi, Function.update_of_ne h, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne hi]

end Run

/-! ## Product laws -/

section Product

variable {V W : Type} [Fintype V] [Fintype W]

/-- The product law `∏ w(x v)`. -/
def prodW (C : PairChain) (x : V → Bool) : ℝ := ∏ v, C.w (x v)

/-- The product function `∏_{v ∈ A} g(x v)`. -/
def prodG (C : PairChain) (A x : V → Bool) : ℝ := ∏ v, if A v then C.g (x v) else 1

theorem prodW_pos (C : PairChain) (x : V → Bool) : 0 < prodW C x := Finset.prod_pos fun v _ => C.w_pos (x v)

/-- The parity of a string of labels. -/
def sgn (x : V → Bool) : ℝ := ∏ v, BlockEquilibration.spin (x v)

theorem sgn_comp_equiv (σ : W ≃ V) (x : V → Bool) : sgn (x ∘ σ) = sgn x :=
  Equiv.prod_comp σ fun v => BlockEquilibration.spin (x v)

end Product

/-! ## Kernels -/

section Kernel

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The probability that the gates of `S` lead from `x` to `y`. -/
def ker (C : PairChain) (S : List (V × V)) (x y : V → Bool) : ℝ := run C S (fun z => if z = y then 1 else 0) x

theorem ker_nonneg (C : PairChain) (S : List (V × V)) (x y : V → Bool) : 0 ≤ ker C S x y :=
  (run_mem C S (fun z => by split_ifs <;> norm_num) x).1

theorem run_eq_sum_ker (C : PairChain) (S : List (V × V)) (f : (V → Bool) → ℝ) (x : V → Bool) :
    run C S f x = ∑ y, ker C S x y * f y := by
  have hf : f = fun z => ∑ y, f y * (if z = y then (1 : ℝ) else 0) := by
    funext z
    rw [Finset.sum_eq_single z]
    · rw [ite_eq_left rfl, mul_one]
    · intro y _ hy
      rw [ite_eq_right (Ne.symm hy), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ z) h
  have h1 : run C S f x = ∑ y, f y * ker C S x y :=
    (congrArg (fun F => run C S F x) hf).trans (run_sum_mul C S f (fun y z => if z = y then (1 : ℝ) else 0) x)
  rw [h1]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem sum_ker (C : PairChain) (S : List (V × V)) (x : V → Bool) : ∑ y, ker C S x y = 1 := by
  have h := run_eq_sum_ker C S (fun _ => (1 : ℝ)) x
  rw [run_const] at h
  simp only [mul_one] at h
  exact h.symm

theorem sum_prodW (C : PairChain) : ∑ x : V → Bool, prodW C x = 1 := by
  have h := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool)) (fun _ b => C.w b)
  rw [Fintype.piFinset_univ] at h
  unfold prodW
  rw [← h]
  simp only [C.w_sum, Finset.prod_const_one]

theorem prodW_split (C : PairChain) {i j : V} (h : i ≠ j) (x : V → Bool) :
    prodW C x = C.w (x i) * (C.w (x j) * ∏ v ∈ (Finset.univ.erase i).erase j, C.w (x v)) := by
  have h1 := Finset.mul_prod_erase Finset.univ (fun v => C.w (x v)) (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase (Finset.univ.erase i) (fun v => C.w (x v))
    (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ j⟩)
  exact h1.symm.trans (congrArg (fun r => C.w (x i) * r) h2.symm)

theorem prodW_update (C : PairChain) {i j : V} (h : i ≠ j) (x : V → Bool) (c d : Bool) :
    prodW C (Function.update (Function.update x i c) j d) =
      C.w c * (C.w d * ∏ v ∈ (Finset.univ.erase i).erase j, C.w (x v)) := by
  have h1 : Function.update (Function.update x i c) j d i = c := by
    rw [Function.update_of_ne h, Function.update_self]
  have h2 : Function.update (Function.update x i c) j d j = d := Function.update_self _ _ _
  have h3 : ∏ v ∈ (Finset.univ.erase i).erase j, C.w (Function.update (Function.update x i c) j d v) =
      ∏ v ∈ (Finset.univ.erase i).erase j, C.w (x v) := by
    refine Finset.prod_congr rfl fun v hv => ?_
    have hj : v ≠ j := Finset.ne_of_mem_erase hv
    have hi : v ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    rw [Function.update_of_ne hj, Function.update_of_ne hi]
  rw [prodW_split C h, h1, h2, h3]

/-- One gate preserves the product law. -/
theorem sum_prodW_act (C : PairChain) {i j : V} (h : i ≠ j) (f : (V → Bool) → ℝ) :
    ∑ x, prodW C x * act C (i, j) f x = ∑ x, prodW C x * f x := by
  have e1 : ∑ x, prodW C x * act C (i, j) f x = ∑ p : (V → Bool) × Bool × Bool,
      prodW C p.1 * (C.K (p.1 i) (p.1 j) p.2.1 p.2.2 * f (swapPair i j p).1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    unfold act
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    rfl
  have e2 : ∑ p : (V → Bool) × Bool × Bool,
      prodW C p.1 * (C.K (p.1 i) (p.1 j) p.2.1 p.2.2 * f (swapPair i j p).1) = ∑ p : (V → Bool) × Bool × Bool,
      prodW C (swapPair i j p).1 * (C.K p.2.1 p.2.2 (p.1 i) (p.1 j) * f p.1) := by
    refine (Equiv.sum_comp ((swapPair_involutive h).toPerm (swapPair i j))
      (fun p : (V → Bool) × Bool × Bool =>
        prodW C p.1 * (C.K (p.1 i) (p.1 j) p.2.1 p.2.2 * f (swapPair i j p).1))).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    have h0 : swapPair i j (swapPair i j p) = p := swapPair_involutive h p
    have h1 : (swapPair i j p).1 i = p.2.1 := congrArg (fun r : (V → Bool) × Bool × Bool => r.2.1) h0
    have h2 : (swapPair i j p).1 j = p.2.2 := congrArg (fun r : (V → Bool) × Bool × Bool => r.2.2) h0
    change prodW C (swapPair i j p).1 * (C.K ((swapPair i j p).1 i) ((swapPair i j p).1 j) (p.1 i) (p.1 j) *
      f (swapPair i j (swapPair i j p)).1) = _
    rw [h0, h1, h2]
  rw [e1, e2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  set R := ∏ v ∈ (Finset.univ.erase i).erase j, C.w (x v) with hR
  have e3 : ∑ c, ∑ d, prodW C (swapPair i j (x, c, d)).1 * (C.K c d (x i) (x j) * f x) =
      (∑ c, ∑ d, C.w c * C.w d * C.K c d (x i) (x j)) * (R * f x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h4 : prodW C (swapPair i j (x, c, d)).1 = C.w c * (C.w d * R) := prodW_update C h x c d
    rw [h4]
    ring
  refine e3.trans ?_
  rw [C.stat, prodW_split C h x, ← hR]
  ring

/-- Gates at pairs of different sites preserve the product law. -/
theorem sum_prodW_run (C : PairChain) (S : List (V × V)) (hS : ∀ e ∈ S, e.1 ≠ e.2) (f : (V → Bool) → ℝ) :
    ∑ x, prodW C x * run C S f x = ∑ x, prodW C x * f x := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    rw [run_cons, ← ih fun e' he' => hS e' (List.mem_cons_of_mem _ he')]
    exact sum_prodW_act C (hS e List.mem_cons_self) _

/-- Two functions whose integrals of test functions differ by at most `s` have `ℓ¹` distance at most `2 s`. -/
theorem sum_abs_sub_le_of_test {β : Type*} [Fintype β] (μ ν : β → ℝ) {s : ℝ}
    (h : ∀ f : β → ℝ, (∀ y, 0 ≤ f y ∧ f y ≤ 1) → |∑ y, μ y * f y - ∑ y, ν y * f y| ≤ s) :
    ∑ y, |μ y - ν y| ≤ 2 * s := by
  classical
  have t1 : ∀ y, 0 ≤ (if ν y ≤ μ y then (1 : ℝ) else 0) ∧ (if ν y ≤ μ y then (1 : ℝ) else 0) ≤ 1 := fun y => by
    split_ifs <;> norm_num
  have t2 : ∀ y, 0 ≤ (if ν y ≤ μ y then (0 : ℝ) else 1) ∧ (if ν y ≤ μ y then (0 : ℝ) else 1) ≤ 1 := fun y => by
    split_ifs <;> norm_num
  have h1 : |∑ y, μ y * (if ν y ≤ μ y then (1 : ℝ) else 0) - ∑ y, ν y * (if ν y ≤ μ y then (1 : ℝ) else 0)| ≤ s :=
    h (fun y => if ν y ≤ μ y then (1 : ℝ) else 0) t1
  have h2 : |∑ y, μ y * (if ν y ≤ μ y then (0 : ℝ) else 1) - ∑ y, ν y * (if ν y ≤ μ y then (0 : ℝ) else 1)| ≤ s :=
    h (fun y => if ν y ≤ μ y then (0 : ℝ) else 1) t2
  have e : ∑ y, |μ y - ν y| =
      (∑ y, μ y * (if ν y ≤ μ y then (1 : ℝ) else 0) - ∑ y, ν y * (if ν y ≤ μ y then (1 : ℝ) else 0)) -
        (∑ y, μ y * (if ν y ≤ μ y then (0 : ℝ) else 1) - ∑ y, ν y * (if ν y ≤ μ y then (0 : ℝ) else 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : ν y ≤ μ y
    · rw [ite_eq_left hy, ite_eq_left hy, abs_of_nonneg (sub_nonneg.2 hy)]
      ring
    · rw [ite_eq_right hy, ite_eq_right hy, abs_of_neg (sub_neg.2 (not_le.1 hy))]
      ring
  rw [e]
  linarith only [(abs_le.1 h1).2, (abs_le.1 h2).1]

end Kernel

/-! ## Gates that act inside blocks -/

section Blocks

variable {B W : Type} [DecidableEq B]

/-- The gates of `S` in the block `l`, for sites `(block, position)`. -/
def blockOf (l : B) (S : List ((B × W) × (B × W))) : List (W × W) :=
  S.filterMap fun e => if e.1.1 = l then some (e.1.2, e.2.2) else none

theorem blockOf_append (l : B) (S S' : List ((B × W) × (B × W))) :
    blockOf l (S ++ S') = blockOf l S ++ blockOf l S' := List.filterMap_append

theorem blockOf_map_mk (l l' : B) (s : List (W × W)) :
    blockOf l (s.map (Prod.map (Prod.mk l') (Prod.mk l'))) = if l' = l then s else [] := by
  induction s with
  | nil => simp [blockOf]
  | cons e s ih =>
    unfold blockOf at ih ⊢
    rw [List.map_cons, List.filterMap_cons, ih]
    by_cases hc : l' = l <;> simp [hc]

/-- The same gates in every block of a list of blocks. -/
theorem blockOf_flatMap (l : B) (s : List (W × W)) (L : List B) (hL : L.Nodup) :
    blockOf l (L.flatMap fun l' => s.map (Prod.map (Prod.mk l') (Prod.mk l'))) = if l ∈ L then s else [] := by
  induction L with
  | nil => simp [blockOf]
  | cons l' L ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hL
    rw [List.flatMap_cons, blockOf_append, ih h2, blockOf_map_mk]
    by_cases hc : l' = l
    · have h3 : l ∉ L := hc ▸ h1
      have h4 : l ∈ l' :: L := hc ▸ List.mem_cons_self
      rw [ite_eq_left hc, ite_eq_right h3, List.append_nil, ite_eq_left h4]
    · rw [ite_eq_right hc, List.nil_append]
      by_cases hl : l ∈ L
      · rw [ite_eq_left hl, ite_eq_left (List.mem_cons_of_mem _ hl)]
      · have h4 : l ∉ l' :: L := fun h => (List.mem_cons.1 h).elim (fun h5 => hc h5.symm) hl
        rw [ite_eq_right hl, ite_eq_right h4]

variable [DecidableEq W]

private theorem update_block (x : B × W → Bool) (l₀ : B) (i j : W) (a b : Bool) (l : B)
    (v : W) : Function.update (Function.update x (l₀, i) a) (l₀, j) b (l, v) =
      if l = l₀ then Function.update (Function.update (fun v => x (l, v)) i a) j b v else x (l, v) := by
  simp only [Function.update_apply, Prod.mk.injEq]
  by_cases hl : l = l₀ <;> simp [hl]

variable [Fintype B]

theorem act_prod (C : PairChain) (l₀ : B) (i j : W) (ψ : B → (W → Bool) → ℝ) (x : B × W → Bool) :
    act C ((l₀, i), (l₀, j)) (fun y => ∏ l, ψ l fun v => y (l, v)) x =
      ∏ l, if l = l₀ then act C (i, j) (ψ l) (fun v => x (l, v)) else ψ l fun v => x (l, v) := by
  set R := ∏ l ∈ Finset.univ.erase l₀, ψ l fun v => x (l, v) with hR
  have h1 : (∏ l, if l = l₀ then act C (i, j) (ψ l) (fun v => x (l, v)) else ψ l fun v => x (l, v)) =
      act C (i, j) (ψ l₀) (fun v => x (l₀, v)) * R := by
    refine (Finset.mul_prod_erase Finset.univ
      (fun l => if l = l₀ then act C (i, j) (ψ l) (fun v => x (l, v)) else ψ l fun v => x (l, v))
      (Finset.mem_univ l₀)).symm.trans ?_
    beta_reduce
    rw [ite_eq_left rfl, hR]
    congr 1
    exact Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.ne_of_mem_erase hl)
  have h2 : ∀ a b : Bool,
      (∏ l, ψ l fun v => Function.update (Function.update x (l₀, i) a) (l₀, j) b (l, v)) =
        ψ l₀ (Function.update (Function.update (fun v => x (l₀, v)) i a) j b) * R := by
    intro a b
    refine (Finset.mul_prod_erase Finset.univ
      (fun l => ψ l fun v => Function.update (Function.update x (l₀, i) a) (l₀, j) b (l, v))
      (Finset.mem_univ l₀)).symm.trans ?_
    beta_reduce
    have h3 : (fun v => Function.update (Function.update x (l₀, i) a) (l₀, j) b (l₀, v)) =
        Function.update (Function.update (fun v => x (l₀, v)) i a) j b := by
      funext v
      rw [update_block, ite_eq_left rfl]
    rw [h3, hR]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have h4 : (fun v => Function.update (Function.update x (l₀, i) a) (l₀, j) b (l, v)) = fun v => x (l, v) := by
      funext v
      rw [update_block, ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [h4]
  rw [h1]
  unfold act
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change C.K (x (l₀, i)) (x (l₀, j)) a b *
      (∏ l, ψ l fun v => Function.update (Function.update x (l₀, i) a) (l₀, j) b (l, v)) =
    C.K (x (l₀, i)) (x (l₀, j)) a b * ψ l₀ (Function.update (Function.update (fun v => x (l₀, v)) i a) j b) * R
  rw [h2 a b, mul_assoc]

/-- **Independence.** If every gate acts inside a block, a product of functions of the blocks stays a product. The gates of
different blocks may alternate in the list. -/
theorem run_prod (C : PairChain) (S : List ((B × W) × (B × W))) (hS : ∀ e ∈ S, e.1.1 = e.2.1)
    (φ : B → (W → Bool) → ℝ) (x : B × W → Bool) :
    run C S (fun y => ∏ l, φ l fun v => y (l, v)) x = ∏ l, run C (blockOf l S) (φ l) fun v => x (l, v) := by
  induction S generalizing x with
  | nil => rfl
  | cons e S ih =>
    obtain ⟨⟨l₀, i⟩, ⟨l₁, j⟩⟩ := e
    have hl : l₀ = l₁ := hS _ List.mem_cons_self
    subst hl
    have h1 : run C S (fun y => ∏ l, φ l fun v => y (l, v)) =
        fun y => ∏ l, run C (blockOf l S) (φ l) fun v => y (l, v) :=
      funext fun y => ih (fun e' he' => hS e' (List.mem_cons_of_mem _ he')) y
    rw [run_cons, h1]
    refine (act_prod C l₀ i j (fun l => run C (blockOf l S) (φ l)) x).trans (Finset.prod_congr rfl fun l _ => ?_)
    change (if l = l₀ then act C (i, j) (run C (blockOf l S) (φ l)) (fun v => x (l, v)) else
      run C (blockOf l S) (φ l) fun v => x (l, v)) = run C (blockOf l (((l₀, i), (l₀, j)) :: S)) (φ l) fun v => x (l, v)
    by_cases h : l = l₀
    · have h2 : blockOf l₀ (((l₀, i), (l₀, j)) :: S) = (i, j) :: blockOf l₀ S := by
        unfold blockOf
        exact List.filterMap_cons_some (ite_eq_left rfl)
      rw [h, ite_eq_left rfl, h2, run_cons]
    · have h2 : blockOf l (((l₀, i), (l₀, j)) :: S) = blockOf l S := by
        unfold blockOf
        exact List.filterMap_cons_none (ite_eq_right (Ne.symm h))
      rw [ite_eq_right h, h2]

variable [Fintype W]

/-- The kernel of gates that act inside blocks is the product of the kernels of the blocks. -/
theorem run_blocks (C : PairChain) (S : List ((B × W) × (B × W))) (hS : ∀ e ∈ S, e.1.1 = e.2.1)
    (f : (B × W → Bool) → ℝ) (x : B × W → Bool) :
    run C S f x = ∑ Y : B → W → Bool, (∏ l, ker C (blockOf l S) (fun v => x (l, v)) (Y l)) * f fun v => Y v.1 v.2 := by
  have hf : f = fun z => ∑ Y : B → W → Bool, f (fun v => Y v.1 v.2) *
      ∏ l, (if (fun v => z (l, v)) = Y l then (1 : ℝ) else 0) := by
    funext z
    rw [Finset.sum_eq_single (fun l v => z (l, v) : B → W → Bool)]
    · simp
    · intro Y _ hY
      have h1 : ∃ l, (fun v => z (l, v)) ≠ Y l := by
        by_contra h
        push Not at h
        exact hY (funext fun l => (h l).symm)
      obtain ⟨l, hl⟩ := h1
      have h0 : ∏ l, (if (fun v => z (l, v)) = Y l then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)
      rw [h0, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ((congrArg (fun F => run C S F x) hf).trans (run_sum_mul C S (fun Y : B → W → Bool => f fun v => Y v.1 v.2)
    (fun Y z => ∏ l, (if (fun v => z (l, v)) = Y l then (1 : ℝ) else 0)) x)).trans ?_
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h2 := run_prod C S hS (fun l u => if u = Y l then (1 : ℝ) else 0) x
  exact (congrArg (fun r => f (fun v => Y v.1 v.2) * r) h2).trans (mul_comm _ _)

end Blocks

/-! ## The two chains -/

section Chains

/-- Active sets: the law of a pair with at least one active site after a gate. -/
def activeOut (A B : ℝ) (a' b' : Bool) : ℝ := if a' then (if b' then A else B) else (if b' then B else 0)

/-- Active sets: a pair of inactive sites stays inactive. -/
def activeStay (a' b' : Bool) : ℝ := if a' then 0 else (if b' then 0 else 1)

/-- The kernel of a gate on active sets; `true` is active. -/
def activeK (A B : ℝ) (a b a' b' : Bool) : ℝ :=
  if a then activeOut A B a' b' else (if b then activeOut A B a' b' else activeStay a' b')

/-- The chain of active sets, for numbers with the stated relations. -/
def activeChainOf (t j k r : ℝ) (ht : 0 < t) (hk : 0 < k) (hr : 0 ≤ r) (h1 : r ^ 2 * (t ^ 2 + 2) = 1) (h2 : t * j = 1)
    (h3 : k ^ 2 * (t ^ 2 + 1) = 1) : PairChain where
  K := activeK (r ^ 2 * t ^ 2) (r ^ 2)
  K_nonneg a b a' b' := by
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp only [activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false] <;>
      first | positivity | norm_num
  K_sum a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false]
    · ring
    · linear_combination h1
    · linear_combination h1
    · linear_combination h1
  w b := if b then t ^ 2 * k ^ 2 else k ^ 2
  w_pos a := by cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> positivity
  w_sum := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    linear_combination h3
  stat a' b' := by
    cases a' <;> cases b' <;>
      simp only [Fintype.sum_bool, activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false]
    · ring
    · linear_combination (t ^ 2 * k ^ 4) * h1
    · linear_combination (t ^ 2 * k ^ 4) * h1
    · linear_combination (t ^ 4 * k ^ 4) * h1
  g b := if b then -j else t
  g_mean := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    linear_combination (-(k ^ 2 * t)) * h2
  g_sq := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    linear_combination (k ^ 2 * (t * j + 1)) * h2 + h3
  ρ := r
  τ := r * t
  ρ_nonneg := hr
  τ_nonneg := mul_nonneg hr ht.le
  norm_eq := by linear_combination h1
  K_left a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (-t) * h1
    · ring
    · ring
    · linear_combination (-(r ^ 2 * (t + j))) * h2
  K_right a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (-t) * h1
    · ring
    · ring
    · linear_combination (-(r ^ 2 * (t + j))) * h2
  K_both a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, activeK, activeOut, activeStay, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (-t ^ 2) * h1
    · linear_combination (r ^ 2 * (t * j + t ^ 2)) * h2
    · linear_combination (r ^ 2 * (t * j + t ^ 2)) * h2
    · ring

/-- Labels: a pair with equal labels stays a pair with equal labels. -/
def labelEven (A B : ℝ) (a' b' : Bool) : ℝ := if a' then (if b' then A else 0) else (if b' then 0 else B)

/-- Labels: a pair with different labels is exchanged with probability `1/2`. -/
def labelOdd (a' b' : Bool) : ℝ := if a' then (if b' then 0 else 1 / 2) else (if b' then 1 / 2 else 0)

/-- The kernel of a gate on labels; `true` is the label `+1`. -/
def labelK (A B : ℝ) (a b a' b' : Bool) : ℝ :=
  if a then (if b then labelEven A B a' b' else labelOdd a' b') else (if b then labelOdd a' b' else labelEven A B a' b')

/-- The chain of labels, for numbers with the stated relations; `y` is the local dimension. -/
def labelChainOf (y t j k r : ℝ) (ht : 0 < t) (hk0 : 0 < k) (hk1 : k < 1) (hr : 0 ≤ r) (h1 : r ^ 2 * (t ^ 2 + 2) = 1)
    (h2 : t * j = 1) (h4 : t ^ 2 = y ^ 2 - 1) (hk : y * k = 1) : PairChain where
  K := labelK ((y + 1) ^ 2 * r ^ 2 / 2) ((y - 1) ^ 2 * r ^ 2 / 2)
  K_nonneg a b a' b' := by
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      simp only [labelK, labelEven, labelOdd, Bool.false_eq_true, ite_true, ite_false] <;>
      first | positivity | norm_num
  K_sum a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, labelK, labelEven, labelOdd, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination h1 - r ^ 2 * h4
    · ring
    · ring
    · linear_combination h1 - r ^ 2 * h4
  w b := if b then (1 + k) / 2 else (1 - k) / 2
  w_pos a := by cases a <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> linarith only [hk0, hk1]
  w_sum := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    ring
  stat a' b' := by
    cases a' <;> cases b' <;>
      simp only [Fintype.sum_bool, labelK, labelEven, labelOdd, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (((y - 1) * k + 1 - k - r ^ 2 * (y - 1) ^ 2 * (y * k + 1)) / 4) * hk +
        (k ^ 2 * (y - 1) ^ 2 / 4) * h1 - (r ^ 2 * k ^ 2 * (y - 1) ^ 2 / 4) * h4
    · ring
    · ring
    · linear_combination (((y + 1) * k + 1 + k - r ^ 2 * (y + 1) ^ 2 * (y * k + 1)) / 4) * hk +
        (k ^ 2 * (y + 1) ^ 2 / 4) * h1 - (r ^ 2 * k ^ 2 * (y + 1) ^ 2 / 4) * h4
  g b := if b then (y - 1) * j else -((y + 1) * j)
  g_mean := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    linear_combination j * hk
  g_sq := by
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    linear_combination (-(2 * j ^ 2)) * hk - j ^ 2 * h4 + (t * j + 1) * h2
  ρ := r
  τ := r * t
  ρ_nonneg := hr
  τ_nonneg := mul_nonneg hr ht.le
  norm_eq := by linear_combination h1
  K_left a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, labelK, labelEven, labelOdd, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (-(r ^ 2 * (y + 1) ^ 2 * j)) * h2
    · linear_combination j * h1 + (r ^ 2 * t ^ 2 * j) * h2 - (r ^ 2 * t * j ^ 2) * h4
    · linear_combination j * h1 + (r ^ 2 * t ^ 2 * j) * h2 - (r ^ 2 * t * j ^ 2) * h4
    · linear_combination (-(r ^ 2 * (y - 1) ^ 2 * j)) * h2
  K_right a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, labelK, labelEven, labelOdd, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (-(r ^ 2 * (y + 1) ^ 2 * j)) * h2
    · linear_combination j * h1 + (r ^ 2 * t ^ 2 * j) * h2 - (r ^ 2 * t * j ^ 2) * h4
    · linear_combination j * h1 + (r ^ 2 * t ^ 2 * j) * h2 - (r ^ 2 * t * j ^ 2) * h4
    · linear_combination (-(r ^ 2 * (y - 1) ^ 2 * j)) * h2
  K_both a b := by
    cases a <;> cases b <;>
      simp only [Fintype.sum_bool, labelK, labelEven, labelOdd, Bool.false_eq_true, ite_true, ite_false]
    · linear_combination (-(2 * r ^ 2 * (y + 1) * (t * j))) * h2 - (r ^ 2 * (y + 1) * (y - 1) * j ^ 2) * h4
    · linear_combination (t ^ 2 * j ^ 2) * h1 - (2 * r ^ 2 * (t * j)) * h2 - (j ^ 2 * (r ^ 2 * t ^ 2 - 1)) * h4
    · linear_combination (t ^ 2 * j ^ 2) * h1 - (2 * r ^ 2 * (t * j)) * h2 - (j ^ 2 * (r ^ 2 * t ^ 2 - 1)) * h4
    · linear_combination (2 * r ^ 2 * (y - 1) * (t * j)) * h2 - (r ^ 2 * (y - 1) * (y + 1) * j ^ 2) * h4

/-- `√(q² - 1)`. -/
def rt (q : ℕ) : ℝ := √((q : ℝ) ^ 2 - 1)

/-- `1/√(q² + 1)`. -/
def rh (q : ℕ) : ℝ := (√((q : ℝ) ^ 2 + 1))⁻¹

variable {q : ℕ}

theorem two_le_cast (hq : 2 ≤ q) : (2 : ℝ) ≤ q := by exact_mod_cast hq

theorem sq_sub_one_pos' (hq : 2 ≤ q) : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith only [two_le_cast hq]

theorem rt_pos (hq : 2 ≤ q) : 0 < rt q := Real.sqrt_pos.2 (sq_sub_one_pos' hq)

theorem rt_sq (hq : 2 ≤ q) : rt q ^ 2 = (q : ℝ) ^ 2 - 1 := Real.sq_sqrt (sq_sub_one_pos' hq).le

theorem rh_nonneg (q : ℕ) : 0 ≤ rh q := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem rh_sq (q : ℕ) : rh q ^ 2 = 1 / ((q : ℝ) ^ 2 + 1) := by
  unfold rh
  rw [inv_pow, Real.sq_sqrt (by positivity), one_div]

theorem rh_sq_mul (hq : 2 ≤ q) : rh q ^ 2 * (rt q ^ 2 + 2) = 1 := by
  have h : (q : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  rw [rh_sq, rt_sq hq, show (q : ℝ) ^ 2 - 1 + 2 = (q : ℝ) ^ 2 + 1 by ring]
  exact one_div_mul_cancel h

theorem cast_mul_inv (hq : 2 ≤ q) : (q : ℝ) * (q : ℝ)⁻¹ = 1 :=
  mul_inv_cancel₀ (by linarith only [two_le_cast hq] : (0 : ℝ) < q).ne'

theorem inv_sq_mul (hq : 2 ≤ q) : (q : ℝ)⁻¹ ^ 2 * (rt q ^ 2 + 1) = 1 := by
  rw [rt_sq hq]
  linear_combination ((q : ℝ) * (q : ℝ)⁻¹ + 1) * cast_mul_inv hq

theorem inv_cast_pos (hq : 2 ≤ q) : 0 < (q : ℝ)⁻¹ := inv_pos.2 (by linarith only [two_le_cast hq])

theorem inv_cast_lt_one (hq : 2 ≤ q) : (q : ℝ)⁻¹ < 1 := by
  have h := mul_le_mul_of_nonneg_right (two_le_cast hq) (inv_cast_pos hq).le
  rw [cast_mul_inv hq] at h
  linarith only [h, inv_cast_pos hq]

/-- **The chain of active sets** (two queries in opposite directions). -/
def activeChain (q : ℕ) (hq : 2 ≤ q) : PairChain :=
  activeChainOf (rt q) (rt q)⁻¹ (q : ℝ)⁻¹ (rh q) (rt_pos hq) (inv_cast_pos hq) (rh_nonneg q) (rh_sq_mul hq)
    (mul_inv_cancel₀ (rt_pos hq).ne') (inv_sq_mul hq)

/-- **The chain of labels** (two queries in the same direction). -/
def labelChain (q : ℕ) (hq : 2 ≤ q) : PairChain :=
  labelChainOf (q : ℝ) (rt q) (rt q)⁻¹ (q : ℝ)⁻¹ (rh q) (rt_pos hq) (inv_cast_pos hq) (inv_cast_lt_one hq) (rh_nonneg q)
    (rh_sq_mul hq) (mul_inv_cancel₀ (rt_pos hq).ne') (rt_sq hq) (cast_mul_inv hq)

theorem activeChain_rho_sq (hq : 2 ≤ q) : (activeChain q hq).ρ ^ 2 = 1 / ((q : ℝ) ^ 2 + 1) := rh_sq q

theorem labelChain_rho_sq (hq : 2 ≤ q) : (labelChain q hq).ρ ^ 2 = 1 / ((q : ℝ) ^ 2 + 1) := rh_sq q

end Chains

/-! ## Mixing -/

section Mixing

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- From any two nonempty active sets, the means of a test function at the end differ by at most `z`. -/
def MixesActive (C : PairChain) (S : List (V × V)) (z : ℝ) : Prop :=
  ∀ f : (V → Bool) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x y : V → Bool, (∃ v, x v = true) → (∃ v, y v = true) →
    |run C S f x - run C S f y| ≤ z

theorem MixesActive.map_equiv {C : PairChain} {S : List (W × W)} {z : ℝ} (h : MixesActive C S z) (σ : W ≃ V) :
    MixesActive C (S.map (Prod.map σ σ)) z := by
  rintro f hf x y ⟨v, hv⟩ ⟨v', hv'⟩
  rw [run_equiv, run_equiv]
  exact h (fun u => f (u ∘ σ.symm)) (fun u => hf (u ∘ σ.symm)) (x ∘ σ) (y ∘ σ) ⟨σ.symm v, by simpa using hv⟩
    ⟨σ.symm v', by simpa using hv'⟩

variable [Fintype V] [Fintype W]

/-- From any two strings of labels with the same parity, the means of a test function at the end differ by at most `z`. -/
def MixesParity (C : PairChain) (S : List (V × V)) (z : ℝ) : Prop :=
  ∀ f : (V → Bool) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x y : V → Bool, sgn x = sgn y → |run C S f x - run C S f y| ≤ z

theorem MixesParity.map_equiv {C : PairChain} {S : List (W × W)} {z : ℝ} (h : MixesParity C S z) (σ : W ≃ V) :
    MixesParity C (S.map (Prod.map σ σ)) z := by
  intro f hf x y hxy
  rw [run_equiv, run_equiv]
  exact h (fun u => f (u ∘ σ.symm)) (fun u => hf (u ∘ σ.symm)) (x ∘ σ) (y ∘ σ)
    (by rw [sgn_comp_equiv, sgn_comp_equiv, hxy])

end Mixing

/-! ## Layers and sweeps -/

/-- The list has exactly one gate `(v, up v)` for each site `v` with `low v`, in some order. -/
def IsLayer {V : Type} (low : V → Prop) (up : V → V) (L : List (V × V)) : Prop :=
  L.Nodup ∧ ∀ e, e ∈ L ↔ low e.1 ∧ e.2 = up e.1

/-- The list consists of one layer for each entry of the list of indices, in this order. -/
def IsSweepOf {V ι : Type} (low : ι → V → Prop) (up : ι → V → V) : List ι → List (V × V) → Prop
  | [], M => M = []
  | j :: js, M => ∃ L M', IsLayer (low j) (up j) L ∧ IsSweepOf low up js M' ∧ M = L ++ M'

theorem isSweepOf_append {V ι : Type} {low : ι → V → Prop} {up : ι → V → V} (ds ds' : List ι) (M : List (V × V)) :
    IsSweepOf low up (ds ++ ds') M ↔ ∃ M₁ M₂, IsSweepOf low up ds M₁ ∧ IsSweepOf low up ds' M₂ ∧ M = M₁ ++ M₂ := by
  induction ds generalizing M with
  | nil =>
    constructor
    · intro h
      exact ⟨[], M, rfl, h, rfl⟩
    · rintro ⟨M₁, M₂, h1, h2, h3⟩
      have h1' : M₁ = [] := h1
      rw [h3, h1']
      exact h2
  | cons j ds ih =>
    constructor
    · rintro ⟨L, M', hL, hM', h⟩
      obtain ⟨M₁, M₂, h1, h2, h3⟩ := (ih M').1 hM'
      exact ⟨L ++ M₁, M₂, ⟨L, M₁, hL, h1, rfl⟩, h2, by rw [h, h3, List.append_assoc]⟩
    · rintro ⟨M₁, M₂, ⟨L, M', hL, hM', h1⟩, h2, h3⟩
      exact ⟨L, M' ++ M₂, hL, (ih _).2 ⟨M', M₂, hM', h2, rfl⟩, by rw [h3, h1, List.append_assoc]⟩

/-! ## The sites and the circuit -/

/-- The cube `{0,1}^T`. -/
abbrev Cube (T : ℕ) := Fin T → Bool

/-- The cells. -/
abbrev Cell (T m : ℕ) := Cube T × Fin (2 ^ m)

/-- The positions in a cell; those in `Fin a` belong to the hub. -/
abbrev Slot (N a : ℕ) := Fin N ⊕ Fin a

/-- The sites. -/
abbrev Site (T m N a : ℕ) := Cell T m × Slot N a

/-- The sites of the hub. -/
abbrev Hub (T m a : ℕ) := Cell T m × Fin a

/-- Layers of the cube `{0,1}^T` in the directions `ds`. -/
def CubeSweep {T : ℕ} : List (Fin T) → List (Cube T × Cube T) → Prop :=
  IsSweepOf (fun j x => x j = false) fun j x => Function.update x j true

section Circuit

variable {T m N a : ℕ}

/-- The site with coordinate `j` of the cube set to `1`. -/
def siteUp (j : Fin T) (v : Site T m N a) : Site T m N a := ((Function.update v.1.1 j true, v.1.2), v.2)

/-- Layers in the directions `ds` of the cube, on all sites. -/
def SiteSweep : List (Fin T) → List (Site T m N a × Site T m N a) → Prop :=
  IsSweepOf (fun j v => v.1.1 j = false) siteUp

/-- A hub site as a site. -/
def hubSite (h : Hub T m a) : Site T m N a := (h.1, Sum.inr h.2)

theorem hubSite_injective : Function.Injective (hubSite : Hub T m a → Site T m N a) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  have h1 : c = c' := congrArg Prod.fst h
  have h2 : i = i' := Sum.inr_injective (congrArg Prod.snd h)
  rw [h1, h2]

/-- The gates `s` in every cell. -/
def cellPart (s : List (Slot N a × Slot N a)) : List (Site T m N a × Site T m N a) :=
  (Finset.univ : Finset (Cell T m)).toList.flatMap fun c => s.map (Prod.map (Prod.mk c) (Prod.mk c))

/-- The gates `r` on the hub. -/
def hubPart (r : List (Hub T m a × Hub T m a)) : List (Site T m N a × Site T m N a) := r.map (Prod.map hubSite hubSite)

/-- The layer in direction `j`. -/
def siteLayer (j : Fin T) : List (Site T m N a × Site T m N a) :=
  ((Finset.univ : Finset (Site T m N a)).filter fun v => v.1.1 j = false).toList.map fun v => (v, siteUp j v)

/-- One layer for each direction in the list. -/
def midPart (ds : List (Fin T)) : List (Site T m N a × Site T m N a) := ds.flatMap siteLayer

/-- The first part of the circuit: cells, hub, cells, hub. -/
def scramble (s : List (Slot N a × Slot N a)) (r : List (Hub T m a × Hub T m a)) : List (Site T m N a × Site T m N a) :=
  cellPart s ++ hubPart r ++ cellPart s ++ hubPart r

/-- **The circuit.** -/
def hubCircuit (s : List (Slot N a × Slot N a)) (r : List (Hub T m a × Hub T m a)) (ds : List (Fin T)) :
    List (Site T m N a × Site T m N a) := scramble s r ++ midPart ds ++ (scramble s r).reverse

theorem blockOf_cellPart (c : Cell T m) (s : List (Slot N a × Slot N a)) :
    blockOf c (cellPart s : List (Site T m N a × Site T m N a)) = s := by
  unfold cellPart
  rw [blockOf_flatMap c s _ (Finset.nodup_toList _), ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ c))]

theorem cellPart_block (s : List (Slot N a × Slot N a)) (e : Site T m N a × Site T m N a) (he : e ∈ cellPart s) :
    e.1.1 = e.2.1 := by
  unfold cellPart at he
  obtain ⟨c, _, h⟩ := List.mem_flatMap.1 he
  obtain ⟨e', _, rfl⟩ := List.mem_map.1 h
  rfl

/-- The circuit in the form that the two hub theorems use. -/
theorem hubCircuit_eq (s : List (Slot N a × Slot N a)) (r : List (Hub T m a × Hub T m a)) (ds : List (Fin T)) :
    hubCircuit s r ds = cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ midPart ds ++ hubPart r.reverse ++
      (cellPart s ++ hubPart r ++ cellPart s).reverse := by
  simp only [hubCircuit, scramble, hubPart, List.reverse_append, List.map_reverse, List.append_assoc]

/-- The reversed circuit has the same form, with the layers in the middle in the reverse order. -/
theorem hubCircuit_reverse (s : List (Slot N a × Slot N a)) (r : List (Hub T m a × Hub T m a)) (ds : List (Fin T)) :
    (hubCircuit s r ds).reverse = cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ (midPart ds).reverse ++
      hubPart r.reverse ++ (cellPart s ++ hubPart r ++ cellPart s).reverse := by
  simp only [hubCircuit, scramble, hubPart, List.reverse_append, List.reverse_reverse, List.map_reverse,
    List.append_assoc]

/-! ### The number of gates -/

theorem length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (k : ℕ) (h : ∀ x, (f x).length = k) :
    (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]
    ring

theorem card_cell (T m : ℕ) : Fintype.card (Cell T m) = 2 ^ (T + m) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, pow_add]

theorem length_cellPart (s : List (Slot N a × Slot N a)) :
    (cellPart s : List (Site T m N a × Site T m N a)).length = 2 ^ (T + m) * s.length := by
  have h : ∀ c : Cell T m, (s.map (Prod.map (Prod.mk c) (Prod.mk c))).length = s.length := fun c => List.length_map _
  unfold cellPart
  rw [length_flatMap_const _ _ s.length h, Finset.length_toList, Finset.card_univ, card_cell]

/-- The site with coordinate `j` of the cube flipped. -/
def siteFlip (j : Fin T) (v : Site T m N a) : Site T m N a := ((Function.update v.1.1 j (!v.1.1 j), v.1.2), v.2)

theorem siteFlip_involutive (j : Fin T) : Function.Involutive (siteFlip j : Site T m N a → Site T m N a) := by
  rintro ⟨⟨t, p⟩, u⟩
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  funext k
  by_cases hk : k = j
  · rw [hk]
    simp [siteFlip]
  · simp [siteFlip, Function.update_of_ne hk]

theorem two_mul_length_siteLayer (j : Fin T) :
    2 * (siteLayer j : List (Site T m N a × Site T m N a)).length = Fintype.card (Site T m N a) := by
  have h0 : (siteLayer j : List (Site T m N a × Site T m N a)).length =
      ∑ v : Site T m N a, if v.1.1 j = false then 1 else 0 := by
    unfold siteLayer
    rw [List.length_map, Finset.length_toList, Finset.card_filter]
  have h1 : (∑ v : Site T m N a, if v.1.1 j = false then 1 else 0) =
      ∑ v : Site T m N a, if v.1.1 j = false then 0 else 1 := by
    refine (Equiv.sum_comp ((siteFlip_involutive j).toPerm (siteFlip j))
      (fun v : Site T m N a => if v.1.1 j = false then (1 : ℕ) else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun v _ => ?_
    have h2 : (siteFlip j v).1.1 j = !v.1.1 j := by
      change Function.update v.1.1 j (!v.1.1 j) j = _
      exact Function.update_self _ _ _
    change (if (siteFlip j v).1.1 j = false then (1 : ℕ) else 0) = _
    rw [h2]
    cases v.1.1 j <;> rfl
  have h2 : (∑ v : Site T m N a, if v.1.1 j = false then 1 else 0) +
      (∑ v : Site T m N a, if v.1.1 j = false then 0 else 1) = Fintype.card (Site T m N a) := by
    rw [← Finset.sum_add_distrib, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
  omega

theorem two_mul_length_midPart (ds : List (Fin T)) :
    2 * (midPart ds : List (Site T m N a × Site T m N a)).length = ds.length * Fintype.card (Site T m N a) := by
  induction ds with
  | nil => simp [midPart]
  | cons j ds ih =>
    have h : (midPart (j :: ds) : List (Site T m N a × Site T m N a)) = siteLayer j ++ midPart ds := List.flatMap_cons
    rw [h, List.length_append, Nat.mul_add, ih, two_mul_length_siteLayer, List.length_cons]
    ring

/-- **The number of gates.** -/
theorem length_hubCircuit (s : List (Slot N a × Slot N a)) (r : List (Hub T m a × Hub T m a)) (ds : List (Fin T)) :
    2 * (hubCircuit s r ds).length =
      8 * (2 ^ (T + m) * s.length) + 8 * r.length + ds.length * Fintype.card (Site T m N a) := by
  have h := two_mul_length_midPart (m := m) (N := N) (a := a) ds
  have h1 : (hubPart r : List (Site T m N a × Site T m N a)).length = r.length := List.length_map _
  simp only [hubCircuit, scramble, List.length_append, List.length_reverse, length_cellPart, h1]
  linarith only [h]

end Circuit

/-! ## Statement 1: one line of the middle part (part ACTIVE) -/

/-- The mean of `∏_{i ∈ A} g(x i)` after the gates `M`, from independent sites with the laws `b i`. -/
def lineCoef {T : ℕ} (C : PairChain) (M : List (Cube T × Cube T)) (b : Cube T → Bool → ℝ) (A : Cube T → Bool) : ℝ :=
  ∑ x : Cube T → Bool, (∏ i, b i (x i)) * run C M (prodG C A) x

/-- `T` layers of the cube `{0,1}^T`, one in each direction, from independent sites. The law of each site depends on an
independent random parameter in `Ω`, and its mean of `g` has mean square at most `z`. Then the mean square distance from
equilibrium is at most `Λ (2 κ)^T z`, for every `κ > (2 ρ²)²`. -/
def LineDecay (C : PairChain) : Prop :=
  ∀ κ : ℝ, (2 * C.ρ ^ 2) ^ 2 < κ → κ ≤ 1 / 2 → ∃ Λ z₀ : ℝ, 0 < Λ ∧ 0 < z₀ ∧
    ∀ (T : ℕ) (ds : List (Fin T)) (M : List (Cube T × Cube T)), ds.Perm (List.finRange T) → CubeSweep ds M →
      ∀ (Ω : Type) [Fintype Ω] (p : Cube T → Ω → ℝ) (b : Cube T → Ω → Bool → ℝ) (z : ℝ),
        (∀ i ω, 0 ≤ p i ω) → (∀ i, ∑ ω, p i ω = 1) → (∀ i ω, ∑ c, b i ω c = 1) →
        (∀ i, ∑ ω, p i ω * (∑ c, b i ω c * C.g c) ^ 2 ≤ z) → z ≤ z₀ →
        ∑ o : Cube T → Ω, (∏ i, p i (o i)) *
          ∑ A ∈ Finset.univ.erase (fun _ : Cube T => false), lineCoef C M (fun i => b i (o i)) A ^ 2 ≤
            Λ * (2 * κ) ^ T * z

/-! ## Statement 2: the middle part (part LABEL) -/

section Middle

variable {T m N a : ℕ}

/-- The values at the sites outside the hub. -/
def rest (x : Site T m N a → Bool) (c : Cell T m) (i : Fin N) : Bool := x (c, Sum.inl i)

/-- If the cells start independently, each with a law on the sites outside the hub at `ℓ¹` distance at most `z` from the product
law, then after the gates `M` the law outside the hub is within `δ` of the product law. -/
def MidMixes (C : PairChain) (M : List (Site T m N a × Site T m N a)) (z δ : ℝ) : Prop :=
  ∀ lam : Cell T m → (Fin N → Bool) → ℝ, (∀ c Y, 0 ≤ lam c Y) → (∀ c, ∑ Y, lam c Y = 1) →
    (∀ c, ∑ Y, |lam c Y - prodW C Y| ≤ z) →
    ∀ H : (Cell T m → Fin N → Bool) → ℝ, (∀ Y, 0 ≤ H Y ∧ H Y ≤ 1) →
      ∃ G : (Cell T m → Fin N → Bool) → ℝ, (∀ x, run C M (fun y => H (rest y)) x = G (rest x)) ∧
        |∑ Y : Cell T m → Fin N → Bool, (∏ c, lam c (Y c)) * G Y -
          ∑ Y : Cell T m → Fin N → Bool, (∏ c, prodW C (Y c)) * H Y| ≤ δ

end Middle

/-- One layer in each direction of the cube, in any order. -/
def MidTheorem (C : PairChain) : Prop :=
  ∀ κ : ℝ, (2 * C.ρ ^ 2) ^ 2 < κ → κ ≤ 1 / 2 → ∃ Λ z₀ : ℝ, 0 < Λ ∧ 0 < z₀ ∧
    ∀ (T m N a : ℕ) (ds : List (Fin T)) (M : List (Site T m N a × Site T m N a)), ds.Perm (List.finRange T) →
      SiteSweep ds M → MidMixes C M z₀ (N * √((1 + Λ * (2 * κ) ^ T) ^ 2 ^ m - 1))

/-! ## Statement 3: the scrambler -/

/-- `R` repetitions of one layer per direction of the hypercube with `2^d` sites. -/
def cubeSched (d R : ℕ) : List (Edge (2 ^ d)) := (List.replicate R (hcBlock d 1)).flatten

/-- The pairs of sites of a list of gates. -/
def pairs {n : ℕ} (S : List (Edge n)) : List (Fin n × Fin n) := S.map Subtype.val

/-- Part ACTIVE. -/
def ActiveScrambler (q : ℕ) (hq : 2 ≤ q) : Prop :=
  ∀ z : ℝ, 0 < z → ∃ c : ℝ, 0 < c ∧ ∀ d R : ℕ, 1 ≤ d → c * d ≤ R →
    MixesActive (activeChain q hq) (pairs (cubeSched d R)) z ∧
      MixesActive (activeChain q hq) (pairs (cubeSched d R).reverse) z

/-- Part LABEL. -/
def LabelScrambler (q : ℕ) (hq : 2 ≤ q) : Prop :=
  ∀ z : ℝ, 0 < z → ∃ c : ℝ, 0 < c ∧ ∀ d R : ℕ, 1 ≤ d → c * d ≤ R →
    MixesParity (labelChain q hq) (pairs (cubeSched d R)) z ∧
      MixesParity (labelChain q hq) (pairs (cubeSched d R).reverse) z

/-! ## Statement 4: from the chains to the advantage -/

/-- Part ACTIVE: two queries in opposite directions. -/
def ActiveReduction (q : ℕ) (hq : 2 ≤ q) : Prop :=
  ∀ [NeZero q] (n : ℕ) (S : List (Edge n)) (δ : ℝ), 2 ≤ n → EveryTouched S.get →
    MixesActive (activeChain q hq) (pairs S) δ → MixesActive (activeChain q hq) (pairs S.reverse) δ →
    ∀ Q₁ Q₂ : Query, Q₁.forward ≠ Q₂.forward → ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      advantage S.get Q₁ Q₂ x ≤ δ

/-- Part LABEL: two queries in the same direction. -/
def LabelReduction (q : ℕ) (hq : 2 ≤ q) : Prop :=
  ∀ [NeZero q] (n : ℕ) (S : List (Edge n)) (δ : ℝ), 2 ≤ n → EveryTouched S.get →
    MixesParity (labelChain q hq) (pairs S) δ → MixesParity (labelChain q hq) (pairs S.reverse) δ →
    ∀ Q₁ Q₂ : Query, Q₁.forward = Q₂.forward → ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      advantage S.get Q₁ Q₂ x ≤ δ

/-! ## Statement 5: the circuit mixes if its pieces do -/

/-- The error of the circuit, from the errors `z₁` of the cell scrambler, `z₂` of the hub scrambler and `δ` of the middle. -/
def hubErr (T m a : ℕ) (z₁ z₂ δ : ℝ) : ℝ := 2 * (2 * z₁ + 2 * z₂ + δ + 7 * 2 ^ (T + m) * (1 / 2) ^ a)

/-- Part ACTIVE. The gates `Rest` are arbitrary. -/
def ActiveHub (q : ℕ) (hq : 2 ≤ q) : Prop :=
  ∀ (T m N a : ℕ) (s : List (Slot N a × Slot N a)) (r r' : List (Hub T m a × Hub T m a))
    (M Rest : List (Site T m N a × Site T m N a)) (z₁ z₂ z₃ δ : ℝ), 1 ≤ a →
    (∀ e ∈ s, e.1 ≠ e.2) → (∀ e ∈ r, e.1 ≠ e.2) → (∀ e ∈ r', e.1 ≠ e.2) →
    (∀ e ∈ M, e.1 ≠ e.2 ∧ e.1.2 = e.2.2) →
    MixesActive (activeChain q hq) s z₁ → MixesActive (activeChain q hq) r z₂ → MixesActive (activeChain q hq) r' z₂ →
    2 * (z₁ + 4 * (1 / 2) ^ a) ≤ z₃ → MidMixes (activeChain q hq) M z₃ δ →
    MixesActive (activeChain q hq)
      (cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ M ++ hubPart r' ++ Rest) (hubErr T m a z₁ z₂ δ)

/-- Part LABEL. The gates `Rest` are arbitrary. -/
def LabelHub (q : ℕ) (hq : 2 ≤ q) : Prop :=
  ∀ (T m N a : ℕ) (s : List (Slot N a × Slot N a)) (r r' : List (Hub T m a × Hub T m a))
    (M Rest : List (Site T m N a × Site T m N a)) (z₁ z₂ z₃ δ : ℝ), 1 ≤ a →
    (∀ e ∈ s, e.1 ≠ e.2) → (∀ e ∈ r, e.1 ≠ e.2) → (∀ e ∈ r', e.1 ≠ e.2) →
    (∀ e ∈ M, e.1 ≠ e.2 ∧ e.1.2 = e.2.2) →
    MixesParity (labelChain q hq) s z₁ → MixesParity (labelChain q hq) r z₂ → MixesParity (labelChain q hq) r' z₂ →
    2 * (z₁ + 4 * (1 / 2) ^ a) ≤ z₃ → MidMixes (labelChain q hq) M z₃ δ →
    MixesParity (labelChain q hq)
      (cellPart s ++ hubPart r ++ cellPart s ++ hubPart r ++ M ++ hubPart r' ++ Rest) (hubErr T m a z₁ z₂ δ)

end HubCircuit

end StrongDesign

end
