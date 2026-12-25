import Misc.Designs.StrongKDesign.RandomEdge.Annealed.Engine
import Misc.Designs.StrongKDesign.Witness.PosDrel

/-!
# Averaging pairs of positions over all virtual orders, and the reversed order

For a virtual order `v : Fin n ≃ Fin n` and two positions `i`, `j`, `posDrel v ρ i j` (positions in `Fin n`) and
`posDrelN v ρ i j` (positions in `ℕ`, `Witness/PosDrel.lean`) are `D(ρ‖E_{(v i, v j)} ρ)`. For two distinct
positions the map `v ↦ (v i, v j)` from orders onto ordered pairs of distinct sites has fibres of equal size
(`eng_sum_equiv`), so the sum of this quantity over all orders is `n! · g(ρ)`, `g = gAvg`. Hence a non-negative
combination of such terms ("a template of position pairs") is at most `(total weight) · g(ρ)` for some order.

The reversed order `vRev v` is `i ↦ v (n − 1 − i)`. The map `v ↦ vRev v` is an involution of the orders, so
sums over all orders are invariant under it, and the positions `[a, b)` of `vRev v` are the positions
`[n − b, n − a)` of `v`.

## Main results

* `posDrel`, `posDrel_of_ne`, `posDrel_self`, `posDrel_nonneg`; `posDrelN_eq_posDrel`, `vEdgeDrel_eq_posDrel`.
* **`sum_equiv_posDrel`**, `sum_equiv_posDrelN`, `sum_equiv_vEdgeDrel`: `Σ_v D(ρ‖E_{(v i, v j)} ρ) = n! · g(ρ)`
  for two distinct positions.
* `sum_equiv_sum_posDrel`, `sum_equiv_sum_posDrelN`: the same for a template `Σ_t c_t D(ρ‖E_{(v i_t, v j_t)} ρ)`.
* `exists_order_le_of_sum_le`: a function of the order whose sum is `≤ n! · C` is `≤ C` at some order.
* **`exists_order_le_gAvg`** (positions in `ℕ`), `exists_order_le_gAvg_fin` (positions in `Fin n`): some order
  has `Σ_t c_t D(ρ‖E_{(v i_t, v j_t)} ρ) ≤ (Σ_t c_t) g(ρ)`.
* `vRev`, `vRev_apply`, `vRev_symm_apply`, `vRev_vRev`, `sum_vRev`, `exists_order_add_vRev_le`: the reversed
  order; `Σ_v T (vRev v) = Σ_v T v`; some order has `T v + T (vRev v) ≤ 2 C` when `Σ_v T v ≤ n! · C`.
* **`pathSitesV_vRev`**: `pathSitesV (vRev v) a b = pathSitesV v (n − b) (n − a)`.
* `posDrel_vRev`, `posDrelN_vRev`: the pair quantities of the reversed order.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Choosing an order below the average -/

/-- A function of the order whose sum over all orders is at most `n! · C` is at most `C` at some order. -/
theorem exists_order_le_of_sum_le {T : (Fin n ≃ Fin n) → ℝ} {C : ℝ}
    (h : ∑ v : Fin n ≃ Fin n, T v ≤ (Fintype.card (Fin n ≃ Fin n) : ℝ) * C) :
    ∃ v : Fin n ≃ Fin n, T v ≤ C := by
  have h' : ∑ v : Fin n ≃ Fin n, T v ≤ ∑ _v : Fin n ≃ Fin n, C := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact h
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le ⟨Equiv.refl _, Finset.mem_univ _⟩ h'
  exact ⟨v, hv⟩

/-! ## The reversed order -/

/-- The reversed order: position `i ↦ v (n − 1 − i)`. -/
def vRev (v : Fin n ≃ Fin n) : Fin n ≃ Fin n := Fin.revPerm.trans v

theorem vRev_apply (v : Fin n ≃ Fin n) (i : Fin n) : vRev v i = v (Fin.rev i) := rfl

theorem vRev_symm_apply (v : Fin n ≃ Fin n) (s : Fin n) : (vRev v).symm s = Fin.rev (v.symm s) := rfl

/-- Reversing twice gives the order back. -/
theorem vRev_vRev (v : Fin n ≃ Fin n) : vRev (vRev v) = v :=
  Equiv.ext fun i => by rw [vRev_apply, vRev_apply, Fin.rev_rev]

/-- A sum over all orders is invariant under `v ↦ vRev v`. -/
theorem sum_vRev {M : Type*} [AddCommMonoid M] (T : (Fin n ≃ Fin n) → M) :
    ∑ v : Fin n ≃ Fin n, T (vRev v) = ∑ v : Fin n ≃ Fin n, T v :=
  Fintype.sum_equiv (Function.Involutive.toPerm (vRev (n := n)) vRev_vRev) (fun v => T (vRev v)) T fun _ => rfl

/-- A function of the order whose sum over all orders is at most `n! · C` has `T v + T (vRev v) ≤ 2 C` at some
order. -/
theorem exists_order_add_vRev_le {T : (Fin n ≃ Fin n) → ℝ} {C : ℝ}
    (h : ∑ v : Fin n ≃ Fin n, T v ≤ (Fintype.card (Fin n ≃ Fin n) : ℝ) * C) :
    ∃ v : Fin n ≃ Fin n, T v + T (vRev v) ≤ 2 * C := by
  refine exists_order_le_of_sum_le ?_
  rw [Finset.sum_add_distrib, sum_vRev T, mul_left_comm]
  linarith

/-- The positions `[a, b)` of the reversed order are the positions `[n − b, n − a)` of the order. -/
theorem pathSitesV_vRev (v : Fin n ≃ Fin n) (a b : ℕ) :
    pathSitesV (vRev v) a b = pathSitesV v (n - b) (n - a) := by
  ext s
  rw [mem_pathSitesV_iff, mem_pathSitesV_iff, vRev_symm_apply]
  have h1 : (v.symm s).1 < n := (v.symm s).2
  have h2 : (Fin.rev (v.symm s)).1 = n - ((v.symm s).1 + 1) := rfl
  omega

/-! ## The pair of two positions in `Fin n` -/

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- `D(ρ‖E_{(v i, v j)} ρ)` for two positions (zero if equal). -/
def posDrel (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) (i j : Fin n) : ℝ :=
  if h : i ≠ j then Rqc.Drel ρ (gateCE p p' α (eng_posEdge v h) ρ) else 0

/-- The value at two distinct positions. -/
theorem posDrel_of_ne (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : Fin n} (h : i ≠ j) :
    posDrel p p' α v ρ i j = Rqc.Drel ρ (gateCE p p' α (eng_posEdge v h) ρ) := by
  rw [posDrel, dite_eq_left h]

theorem posDrel_self (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i : Fin n) : posDrel p p' α v ρ i i = 0 := by
  have h : ¬(i ≠ i) := fun h => h rfl
  rw [posDrel, dite_eq_right h]

theorem posDrel_nonneg (v : Fin n ≃ Fin n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (i j : Fin n) : 0 ≤ posDrel p p' α v ρ i j := by
  by_cases h : i = j
  · rw [h, posDrel_self]
  · rw [posDrel_of_ne p p' α v ρ h]
    have hE := isCondExp_gateCE (q := q) p p' α (eng_posEdge v h)
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

/-- For positions `< n`, `posDrelN` is `posDrel`. -/
theorem posDrelN_eq_posDrel (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    posDrelN p p' α v ρ i j = posDrel p p' α v ρ ⟨i, hi⟩ ⟨j, hj⟩ := by
  by_cases h : i = j
  · subst h
    rw [posDrelN_self, posDrel_self]
  · have h' : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun e => h (congrArg Fin.val e)
    have he : posEdgeN v hi hj h = eng_posEdge v h' := Subtype.ext rfl
    rw [posDrelN_of_lt p p' α v ρ hi hj h, posDrel_of_ne p p' α v ρ h', he]

/-- The relative entropy of the virtual pair `j` is that of the positions `j`, `j + 1`. -/
theorem vEdgeDrel_eq_posDrel (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {j : ℕ} (hj : j + 1 < n) :
    vEdgeDrel p p' α v ρ j = posDrel p p' α v ρ ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ := by
  rw [vEdgeDrel_eq_posDrelN, posDrelN_eq_posDrel p p' α v ρ (Nat.lt_of_succ_lt hj) hj]

/-! ## Sums over all orders -/

/-- **Averaging the pair of two distinct positions over all orders**:
`Σ_v D(ρ‖E_{(v i, v j)} ρ) = n! · g(ρ)`. -/
theorem sum_equiv_posDrel (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : Fin n} (h : i ≠ j) :
    ∑ v : Fin n ≃ Fin n, posDrel p p' α v ρ i j =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ := by
  rw [gAvg, ← eng_sum_equiv hn h (fun e => Rqc.Drel ρ (gateCE p p' α e ρ))]
  exact Fintype.sum_congr _ _ fun v => posDrel_of_ne p p' α v ρ h

/-- `sum_equiv_posDrel` for positions given as natural numbers. -/
theorem sum_equiv_posDrelN (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ∑ v : Fin n ≃ Fin n, posDrelN p p' α v ρ i j =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ := by
  have h : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun e => hij (congrArg Fin.val e)
  refine (Fintype.sum_congr _ _ fun v => posDrelN_eq_posDrel p p' α v ρ hi hj).trans ?_
  exact sum_equiv_posDrel p p' α hn ρ h

/-- `sum_equiv_posDrel` for the virtual pair `j`. -/
theorem sum_equiv_vEdgeDrel (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {j : ℕ} (hj : j + 1 < n) :
    ∑ v : Fin n ≃ Fin n, vEdgeDrel p p' α v ρ j =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) * gAvg p p' α ρ := by
  refine (Fintype.sum_congr _ _ fun v => vEdgeDrel_eq_posDrelN p p' α v ρ j).trans ?_
  exact sum_equiv_posDrelN p p' α hn ρ (Nat.lt_of_succ_lt hj) hj (Nat.ne_of_lt (Nat.lt_succ_self j))

/-- The sum over all orders of a template of pairs of distinct positions in `Fin n`. -/
theorem sum_equiv_sum_posDrel (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (i j : κ → Fin n) (hij : ∀ t, i t ≠ j t) :
    ∑ v : Fin n ≃ Fin n, ∑ t, c t * posDrel p p' α v ρ (i t) (j t) =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) * ((∑ t, c t) * gAvg p p' α ρ) := by
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, sum_equiv_posDrel p p' α hn ρ (hij t)]
  ring

/-- The sum over all orders of a template of pairs of distinct positions `< n`. -/
theorem sum_equiv_sum_posDrelN (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (i j : κ → ℕ) (hi : ∀ t, i t < n) (hj : ∀ t, j t < n)
    (hij : ∀ t, i t ≠ j t) :
    ∑ v : Fin n ≃ Fin n, ∑ t, c t * posDrelN p p' α v ρ (i t) (j t) =
      (Fintype.card (Fin n ≃ Fin n) : ℝ) * ((∑ t, c t) * gAvg p p' α ρ) := by
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, sum_equiv_posDrelN p p' α hn ρ (hi t) (hj t) (hij t)]
  ring

/-- **Averaging a template of position pairs over all orders** (positions in `Fin n`). -/
theorem exists_order_le_gAvg_fin (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (i j : κ → Fin n) (hij : ∀ t, i t ≠ j t) :
    ∃ v : Fin n ≃ Fin n,
      ∑ t, c t * posDrel p p' α v ρ (i t) (j t) ≤ (∑ t, c t) * gAvg p p' α ρ :=
  exists_order_le_of_sum_le (sum_equiv_sum_posDrel p p' α hn ρ c i j hij).le

/-- **Averaging a template of position pairs over all orders**: for pairs of distinct positions `< n`, some
order `v` has `Σ_t c_t D(ρ‖E_{(v i_t, v j_t)} ρ) ≤ (Σ_t c_t) g(ρ)`. -/
theorem exists_order_le_gAvg (hn : 2 ≤ n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {κ : Type*} [Fintype κ] (c : κ → ℝ) (i j : κ → ℕ) (hi : ∀ t, i t < n) (hj : ∀ t, j t < n)
    (hij : ∀ t, i t ≠ j t) :
    ∃ v : Fin n ≃ Fin n,
      ∑ t, c t * posDrelN p p' α v ρ (i t) (j t) ≤ (∑ t, c t) * gAvg p p' α ρ :=
  exists_order_le_of_sum_le (sum_equiv_sum_posDrelN p p' α hn ρ c i j hi hj hij).le

/-! ## The pair quantities of the reversed order -/

theorem posDrel_vRev (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (i j : Fin n) :
    posDrel p p' α (vRev v) ρ i j = posDrel p p' α v ρ (Fin.rev i) (Fin.rev j) := by
  by_cases h : i = j
  · subst h
    rw [posDrel_self, posDrel_self]
  · have h' : Fin.rev i ≠ Fin.rev j := fun e => h (Fin.rev_injective e)
    have he : eng_posEdge (vRev v) h = eng_posEdge v h' := Subtype.ext rfl
    rw [posDrel_of_ne p p' α (vRev v) ρ h, posDrel_of_ne p p' α v ρ h', he]

theorem posDrelN_vRev (v : Fin n ≃ Fin n) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    posDrelN p p' α (vRev v) ρ i j = posDrelN p p' α v ρ (n - 1 - i) (n - 1 - j) := by
  have hi' : n - 1 - i < n := by omega
  have hj' : n - 1 - j < n := by omega
  have ei : Fin.rev (⟨i, hi⟩ : Fin n) = ⟨n - 1 - i, hi'⟩ :=
    Fin.ext (show n - (i + 1) = n - 1 - i by omega)
  have ej : Fin.rev (⟨j, hj⟩ : Fin n) = ⟨n - 1 - j, hj'⟩ :=
    Fin.ext (show n - (j + 1) = n - 1 - j by omega)
  rw [posDrelN_eq_posDrel p p' α (vRev v) ρ hi hj, posDrel_vRev p p' α v ρ, ei, ej,
    posDrelN_eq_posDrel p p' α v ρ hi' hj']

end StrongKDesign
