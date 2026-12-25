import Misc.Designs.StrongKDesign.Graph.Cells.Transport
import Misc.Designs.StrongKDesign.Graph.Cells.Witness
import Misc.RqcLean.Graph.ClusterCongestion
import Misc.Designs.StrongKDesign.Graph.Cells.Defs

/-!
# The route inequality for the cells

For the single-log strong `k`-design theorem on bounded-degree expanders. Fix an order `v`, a cell size `m ≥ 2` with
`n % m ≤ n / m`, a sector `(r + 1, r' + 1)` with `2(r + r' + 2) ≤ q^m` and a state `ρ ≻ 0`. Write `ρ̃ = famPinch cellQ ρ`,
`P_s = patProj cellQ s`, `ρ^s = P_s ρ̃ P_s` (`cellBlk`), `Φ_i = cellTransport v m i`, `x = 2 P_r / q^{2m}` and
`κ = x / (1 − x)`. The routed quantity is `j(s, i) = qjs(ρ^s, Φ_i ρ^{s[i ↦ true]})` (`jq`) and the witness quantity
`Y(s, u) = D(σ ‖ F_u σ)`, `σ = ρ^s + ρ^{s[u ↦ true]}` (`Yq`).

## Main results

* **`jq_le_routeSum`** (M12, Proposition S step 2): for a route `π = [v₁, …, v_ρ]` of the cell graph (`v₁ = c` the
  source, all `v_i` paired in `s`, `v_ρ` next to a free exit),
  `j(s, c) ≤ (3/2) · routeSum κ Y s π`, i.e.
  `j(s, c) ≤ (3/2) [Σ_{L<ρ} (2κ)^L Y(s ∪ {v_{ρ−L+1..ρ}}, v_{ρ−L}) + Σ_{1≤i<ρ} (2κ)^i Y(s ∪ {v_{1..i}}, v_{i+1})]`.

The proof runs the triangle inequality of `√qjs` along two chains of blocks, all positive definite on `P_s`:
phase 1 (`routeX`) starts at `ρ^s` and frees `v_ρ, …, v_1` one at a time, transporting back with the transports of
the freed cells; phase 2 (`routeY`) does the same from `Φ_c ρ^{s[c ↦ true]}`, freeing `v_1, …, v_ρ` in order. Both
end at the same block (the transports of distinct cells commute, `transChain_reverse`). Each step is a routed
quantity contracted by `κ` per transport (`transChain_spec`), then weighted Cauchy–Schwarz with the weights `2^{−L}`
(`Σ_L 2^{−L} ≤ 2`, `Σ_{i ≥ 1} 2^{−i} ≤ 1`) and `j ≤ Y / 2` (`jq_le_half_Yq`).

Auxiliary: `transChain` (a composite of cell transports), `routeX`, `routeY`, `sqrt_qjs_le_sum_Ico_on` (the chain
triangle inequality for blocks), `sq_sum_sqrt_pow_mul_le` (weighted Cauchy–Schwarz).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Generic tools -/

section Generic

/-- **Weighted Cauchy–Schwarz** with the weights `2^{−L}`:
`(Σ_L √(κ^L a_L))² ≤ (Σ_L 2^{−L}) · Σ_L (2κ)^L a_L`. -/
theorem sq_sum_sqrt_pow_mul_le (S : Finset ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (a : ℕ → ℝ) (ha : ∀ L ∈ S, 0 ≤ a L) :
    (∑ L ∈ S, √(κ ^ L * a L)) ^ 2 ≤ (∑ L ∈ S, (1 / 2 : ℝ) ^ L) * ∑ L ∈ S, (2 * κ) ^ L * a L := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun L _ => by positivity)
    (fun L hL => mul_nonneg (pow_nonneg (by linarith) L) (ha L hL)) (fun L hL => ?_)
  rw [Real.sq_sqrt (mul_nonneg (pow_nonneg hκ L) (ha L hL))]
  refine le_of_eq ?_
  rw [← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * (2 * κ) = κ by ring]

/-- `Σ_{1 ≤ i < ℓ} 2^{−i} ≤ 1`. -/
theorem sum_Ico_one_half_pow_le (ℓ : ℕ) : ∑ i ∈ Finset.Ico 1 ℓ, (1 / 2 : ℝ) ^ i ≤ 1 := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · rw [h, Finset.Ico_eq_empty_of_le (Nat.zero_le 1)]
    simp
  · have h2 := sum_geometric_two_le ℓ
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot h, pow_zero, zero_add] at h2
    linarith

/-- `J ≤ 3 (A₁ + A₂)` from `√J ≤ S₁ + S₂`, `S₁² ≤ 2 A₁` and `S₂² ≤ A₂`. -/
theorem le_three_mul_of_sqrt_le {J S₁ S₂ A₁ A₂ : ℝ} (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (h : √J ≤ S₁ + S₂) (h₁ : S₁ ^ 2 ≤ 2 * A₁) (h₂ : S₂ ^ 2 ≤ A₂) : J ≤ 3 * (A₁ + A₂) := by
  have hJ' : J ≤ (S₁ + S₂) ^ 2 := (Real.sqrt_le_left (by linarith)).1 h
  nlinarith [hJ', sq_nonneg (S₁ - 2 * S₂), h₁, h₂]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The triangle inequality of `√JS` along a chain of blocks** positive definite on a projection `P`:
`√JS(x_a, x_b) ≤ Σ_{a ≤ k < b} √JS(x_k, x_{k+1})`. -/
theorem sqrt_qjs_le_sum_Ico_on {P : Matrix ι ι ℂ} (hPh : Pᴴ = P) (hPP : P * P = P) (x : ℕ → Matrix ι ι ℂ)
    {a b : ℕ} (hab : a ≤ b) (hx : ∀ k, a ≤ k → k ≤ b → PosDefOn P (x k)) :
    √(qjs (x a) (x b)) ≤ ∑ k ∈ Finset.Ico a b, √(qjs (x k) (x (k + 1))) := by
  induction b, hab using Nat.le_induction with
  | base => simp [qjs_self_eq_zero]
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    have ih' := ih fun k h1 h2 => hx k h1 (by omega)
    exact (sqrt_qjs_triangle_on hPh hPP (hx a le_rfl (by omega)) (hx b hab (by omega))
      (hx (b + 1) (by omega) le_rfl)).trans (add_le_add ih' le_rfl)

end Generic

/-! ## Patterns with freed cells -/

section FreeSet

variable {N : ℕ}

theorem freeSet_empty (s : Fin N → Bool) : freeSet s ∅ = s := by
  funext u
  simp [freeSet]

theorem freeSet_insert_eq_update (s : Fin N → Bool) (a : Fin N) (Z : Finset (Fin N)) :
    freeSet s (insert a Z) = Function.update (freeSet s Z) a true := by
  funext u
  by_cases hu : u = a
  · subst hu
    simp [freeSet]
  · rw [Function.update_of_ne hu]
    simp [freeSet, hu]

theorem freeSet_update_true (s : Fin N → Bool) (a : Fin N) (Z : Finset (Fin N)) :
    freeSet (Function.update s a true) Z = freeSet s (insert a Z) := by
  funext u
  by_cases hu : u = a
  · subst hu
    simp [freeSet]
  · simp [freeSet, hu]

theorem freeSet_apply_of_not_mem {s : Fin N → Bool} {Z : Finset (Fin N)} {a : Fin N} (hs : s a = false)
    (ha : a ∉ Z) : freeSet s Z a = false := by
  simp [freeSet, hs, ha]

end FreeSet

/-! ## Composite transports -/

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **One transport step.** For `t i = false`, `Φ_i` maps blocks positive definite on `P_{t[i ↦ true]}` to blocks
positive definite on `P_t` and contracts `qjs` by `κ`. -/
theorem cellTransport_step (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {t : Fin (n / m) → Bool} {i : Fin (n / m)} (ht : t i = false)
    {A B : LatW}
    (hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update t i true)) A)
    (hB : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update t i true)) B) :
    PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) t) (cellTransport v m i A) ∧
      qjs (cellTransport v m i A) (cellTransport v m i B) ≤
        2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
          (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) * qjs A B := by
  have TD := transportData_cell (α := α) hq v hm hr i hα
  obtain ⟨R, hRh, hRR, hER, hRQ, hRQi, hRzi⟩ :=
    exists_cellRest_proj (q := q) (r := r) (r' := r') (α := α) v m ht
  rw [← hRQi] at hA hB
  refine ⟨?_, ?_⟩
  · rw [← hRzi, cellTransport_apply]
    exact TD.posDefOn_transport hRh hRR hER hRQ hA
  · rw [cellTransport_apply, cellTransport_apply]
    exact TD.qjs_transport_le hRh hRR hER hRQ hA hB

/-- The composite transport `Φ_{l₀} ∘ ⋯ ∘ Φ_{l_{k−1}}` of a list of cells (the last cell acts first). -/
def transChain (v : Fin n ≃ Fin n) (m : ℕ) (l : List (Fin (n / m))) (Y : LatW) : LatW :=
  l.foldr (fun i Z => cellTransport v m i Z) Y

theorem transChain_nil (v : Fin n ≃ Fin n) (m : ℕ) (Y : LatW) : transChain v m [] Y = Y := rfl

theorem transChain_cons (v : Fin n ≃ Fin n) (m : ℕ) (a : Fin (n / m)) (l : List (Fin (n / m))) (Y : LatW) :
    transChain v m (a :: l) Y = cellTransport v m a (transChain v m l Y) := rfl

theorem transChain_append_singleton (v : Fin n ≃ Fin n) (m : ℕ) (l : List (Fin (n / m))) (a : Fin (n / m))
    (Y : LatW) : transChain v m (l ++ [a]) Y = transChain v m l (cellTransport v m a Y) := by
  unfold transChain
  rw [List.foldr_append]
  rfl

/-- A transport commutes with the composite transport of a list of other cells. -/
theorem transChain_cellTransport (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {a : Fin (n / m)} :
    ∀ (l : List (Fin (n / m))), a ∉ l → ∀ Y : LatW,
      transChain v m l (cellTransport v m a Y) = cellTransport v m a (transChain v m l Y)
  | [], _, _ => rfl
  | b :: l, ha, Y => by
    rw [List.mem_cons, not_or] at ha
    rw [transChain_cons, transChain_cons, transChain_cellTransport hq v hm hr hα l ha.2 Y,
      cellTransport_comm (α := α) hq v hm hr hα (Ne.symm ha.1)]

/-- The composite transport of a list of distinct cells does not depend on the order. -/
theorem transChain_reverse (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) :
    ∀ (l : List (Fin (n / m))), l.Nodup → ∀ Y : LatW, transChain v m l.reverse Y = transChain v m l Y
  | [], _, _ => rfl
  | a :: l, hl, Y => by
    rw [List.reverse_cons, transChain_append_singleton, transChain_reverse hq v hm hr hα l hl.of_cons,
      transChain_cellTransport hq v hm hr hα l hl.notMem, transChain_cons]

/-- **The composite transport of freed cells.** For a list `l` of distinct cells paired in `s`, the composite
transport maps blocks positive definite on `P_{s ∪ l}` to blocks positive definite on `P_s` and contracts `qjs` by
`κ^{|l|}`. -/
theorem transChain_spec (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) :
    ∀ (l : List (Fin (n / m))) (s : Fin (n / m) → Bool), l.Nodup → (∀ i ∈ l, s i = false) →
      ∀ {A B : LatW}, PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (freeSet s l.toFinset)) A →
        PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (freeSet s l.toFinset)) B →
        PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) (transChain v m l A) ∧
          qjs (transChain v m l A) (transChain v m l B) ≤
            (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
              (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) ^ l.length * qjs A B
  | [], s, _, _, A, B, hA, _ => by
    rw [List.toFinset_nil, freeSet_empty] at hA
    refine ⟨hA, le_of_eq ?_⟩
    rw [transChain_nil, transChain_nil, List.length_nil, pow_zero, one_mul]
  | a :: l, s, hl, hs, A, B, hA, hB => by
    have hκ0 := (kappa_mem (r := r) (r' := r') hq hα).1
    have hsa : s a = false := hs a List.mem_cons_self
    have hal : a ∉ l := hl.notMem
    rw [List.toFinset_cons, ← freeSet_update_true] at hA hB
    have hs' : ∀ i ∈ l, Function.update s a true i = false := fun i hi => by
      rw [Function.update_of_ne (fun h => hal (by rw [← h]; exact hi))]
      exact hs i (List.mem_cons_of_mem a hi)
    obtain ⟨hA', hqA⟩ := transChain_spec hq v hm hr hα l _ hl.of_cons hs' hA hB
    obtain ⟨hB', -⟩ := transChain_spec hq v hm hr hα l _ hl.of_cons hs' hB hA
    have st := cellTransport_step hq v hm hr hα hsa hA' hB'
    refine ⟨st.1, ?_⟩
    rw [transChain_cons, transChain_cons, List.length_cons, pow_succ]
    refine st.2.trans ?_
    calc _ ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) *
          ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
            (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) ^ l.length * qjs A B) :=
          mul_le_mul_of_nonneg_left hqA hκ0
      _ = _ := by ring

/-- **One routed step after a composite transport.** For distinct cells `l`, `a` paired in `s` and `t = s ∪ l`:
`qjs(Φ_l ρ^t, Φ_l Φ_a ρ^{t[a ↦ true]}) ≤ κ^{|l|} j(t, a)`, with `0 ≤ j(t, a) ≤ Y(t, a) / 2`. The set `Z` is any
finset equal to `l.toFinset`. -/
theorem transChain_jq_le (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (l : List (Fin (n / m)))
    (s : Fin (n / m) → Bool) (hl : l.Nodup) (hs : ∀ i ∈ l, s i = false) {a : Fin (n / m)} (ha : a ∉ l)
    (hsa : s a = false) {Z : Finset (Fin (n / m))} (hZ : l.toFinset = Z) :
    qjs (transChain v m l (cellBlk v m (freeSet s Z) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))
        (transChain v m l (cellTransport v m a (cellBlk v m (Function.update (freeSet s Z) a true)
          (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)))) ≤
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) ^ l.length * jq v m ρ (freeSet s Z) a ∧
      0 ≤ jq v m ρ (freeSet s Z) a ∧ jq v m ρ (freeSet s Z) a ≤ Yq v m ρ (freeSet s Z) a / 2 := by
  subst hZ
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have ht : freeSet s l.toFinset a = false := freeSet_apply_of_not_mem hsa (by rwa [List.mem_toFinset])
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (freeSet s l.toFinset))
      (cellBlk v m (freeSet s l.toFinset) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  have hB0 : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m)
        (Function.update (freeSet s l.toFinset) a true))
      (cellBlk v m (Function.update (freeSet s l.toFinset) a true)
        (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  have hB := (cellTransport_step hq v hm hr hα ht hB0 hB0).1
  refine ⟨(transChain_spec hq v hm hr hα l s hl hs hA hB).2,
    qjs_nonneg_of_posDefOn (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hA hB,
    jq_le_half_Yq hq v hm hr hα hρ _ ht⟩

/-! ## The two chains of a route -/

/-- Phase 1 of a route: `x_L = Φ_{v_{ρ−L+1}} ⋯ Φ_{v_ρ}`-transport of the block of `s ∪ {v_{ρ−L+1}, …, v_ρ}` (the last
`L` cells of `π` freed). -/
def routeX (v : Fin n ≃ Fin n) (m : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) (π : List (Fin (n / m))) (L : ℕ) :
    LatW :=
  transChain v m (π.drop (π.length - L)).reverse
    (cellBlk v m (freeSet s (π.drop (π.length - L)).toFinset) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))

/-- Phase 2 of a route: `y_i = Φ_{v_1} ⋯ Φ_{v_i}`-transport of the block of `s ∪ {v_1, …, v_i}` (the first `i` cells
of `π` freed). -/
def routeY (v : Fin n ≃ Fin n) (m : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) (π : List (Fin (n / m))) (i : ℕ) :
    LatW :=
  transChain v m (π.take i)
    (cellBlk v m (freeSet s (π.take i).toFinset) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ))

theorem routeX_posDefOn (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {π : List (Fin (n / m))} (hnd : π.Nodup) (hfree : ∀ x ∈ π, s x = false) (L : ℕ) :
    PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) (routeX v m ρ s π L) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have hnd' : (π.drop (π.length - L)).reverse.Nodup :=
    List.nodup_reverse.2 (hnd.sublist (List.drop_sublist _ _))
  have hs' : ∀ i ∈ (π.drop (π.length - L)).reverse, s i = false := fun i hi =>
    hfree i (List.mem_of_mem_drop (List.mem_reverse.1 hi))
  have hA : PosDefOn
      (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (freeSet s (π.drop (π.length - L)).reverse.toFinset))
      (cellBlk v m (freeSet s (π.drop (π.length - L)).reverse.toFinset)
        (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  have h := (transChain_spec hq v hm hr hα _ s hnd' hs' hA hA).1
  rw [List.toFinset_reverse] at h
  exact h

theorem routeY_posDefOn (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {π : List (Fin (n / m))} (hnd : π.Nodup) (hfree : ∀ x ∈ π, s x = false) (i : ℕ) :
    PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s) (routeY v m ρ s π i) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hρt : (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ).PosDef := hQ.isCondExp_famPinch.posDef hρ
  have hA : PosDefOn (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (freeSet s (π.take i).toFinset))
      (cellBlk v m (freeSet s (π.take i).toFinset) (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) :=
    posDefOn_one_sub_of_posDef (hQ.conjTranspose_patProj _) (hQ.patProj_mul_self _) hρt
  exact (transChain_spec hq v hm hr hα _ s (hnd.sublist (List.take_sublist _ _))
    (fun j hj => hfree j (List.mem_of_mem_take hj)) hA hA).1

theorem routeX_zero (v : Fin n ≃ Fin n) (m : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) (π : List (Fin (n / m))) :
    routeX v m ρ s π 0 = cellBlk v m s (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ) := by
  unfold routeX
  rw [Nat.sub_zero, List.drop_length, List.reverse_nil, List.toFinset_nil, freeSet_empty, transChain_nil]

theorem routeY_one (v : Fin n ≃ Fin n) (m : ℕ) (ρ : LatW) (s : Fin (n / m) → Bool) {π : List (Fin (n / m))}
    {c : Fin (n / m)} (hhead : π.head? = some c) :
    routeY v m ρ s π 1 = cellTransport v m c (cellBlk v m (Function.update s c true)
      (famPinch (cellQ (q := q) (r + 1) (r' + 1) α v m) ρ)) := by
  unfold routeY
  rw [List.take_one, hhead, Option.toList_some, List.toFinset_cons, List.toFinset_nil,
    freeSet_insert_eq_update, freeSet_empty, transChain_cons, transChain_nil]

theorem routeX_length (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (ρ : LatW) (s : Fin (n / m) → Bool) {π : List (Fin (n / m))}
    (hnd : π.Nodup) : routeX v m ρ s π π.length = routeY v m ρ s π π.length := by
  unfold routeX routeY
  rw [Nat.sub_self, List.drop_zero, List.take_length, transChain_reverse hq v hm hr hα π hnd]

/-- **A phase-1 step**: `qjs(x_L, x_{L+1}) ≤ κ^L j(s ∪ {v_{ρ−L+1..ρ}}, v_{ρ−L})`, with `0 ≤ j ≤ Y / 2`. -/
theorem routeX_step (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {π : List (Fin (n / m))} (hnd : π.Nodup) (hfree : ∀ x ∈ π, s x = false) {L : ℕ} (hL : L < π.length)
    (d : Fin (n / m)) :
    qjs (routeX v m ρ s π L) (routeX v m ρ s π (L + 1)) ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
          (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) ^ L *
          jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) d) ∧
      0 ≤ jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) d) ∧
      jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) d) ≤
        Yq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) d) / 2 := by
  have hk : π.length - 1 - L < π.length := by omega
  have hga : π.getD (π.length - 1 - L) d = π[π.length - 1 - L] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hdrop : π.drop (π.length - (L + 1)) = π.getD (π.length - 1 - L) d :: π.drop (π.length - L) := by
    rw [show π.length - (L + 1) = π.length - 1 - L by omega, List.drop_eq_getElem_cons hk,
      show π.length - 1 - L + 1 = π.length - L by omega, hga]
  have hnd' : (π.getD (π.length - 1 - L) d :: π.drop (π.length - L)).Nodup := by
    rw [← hdrop]
    exact hnd.sublist (List.drop_sublist _ _)
  have hmem : ∀ i ∈ π.getD (π.length - 1 - L) d :: π.drop (π.length - L), s i = false := by
    rw [← hdrop]
    exact fun i hi => hfree i (List.mem_of_mem_drop hi)
  have hlen : (π.drop (π.length - L)).reverse.length = L := by
    rw [List.length_reverse, List.length_drop]
    omega
  obtain ⟨h1, h2, h3⟩ := transChain_jq_le hq v hm hr hα hρ (π.drop (π.length - L)).reverse s
    (List.nodup_reverse.2 (List.nodup_cons.1 hnd').2)
    (fun i hi => hmem i (List.mem_cons_of_mem _ (List.mem_reverse.1 hi)))
    (fun h => (List.nodup_cons.1 hnd').1 (List.mem_reverse.1 h)) (hmem _ List.mem_cons_self)
    List.toFinset_reverse
  refine ⟨?_, h2, h3⟩
  rw [hlen] at h1
  unfold routeX
  rw [hdrop, List.reverse_cons, transChain_append_singleton, List.toFinset_cons, freeSet_insert_eq_update]
  exact h1

/-- **A phase-2 step**: `qjs(y_i, y_{i+1}) ≤ κ^i j(s ∪ {v_1..v_i}, v_{i+1})`, with `0 ≤ j ≤ Y / 2`. -/
theorem routeY_step (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {ρ : LatW} (hρ : ρ.PosDef) (s : Fin (n / m) → Bool)
    {π : List (Fin (n / m))} (hnd : π.Nodup) (hfree : ∀ x ∈ π, s x = false) {i : ℕ} (hi : i < π.length)
    (d : Fin (n / m)) :
    qjs (routeY v m ρ s π i) (routeY v m ρ s π (i + 1)) ≤
        (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
          (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) ^ i *
          jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i d) ∧
      0 ≤ jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i d) ∧
      jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i d) ≤
        Yq v m ρ (freeSet s (π.take i).toFinset) (π.getD i d) / 2 := by
  have hga : π.getD i d = π[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have htake : π.take (i + 1) = π.take i ++ [π.getD i d] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hga]
  have hnd' := (List.nodup_concat (π.take i) (π.getD i d)).1 (by
    rw [List.concat_eq_append, ← htake]
    exact hnd.sublist (List.take_sublist _ _))
  have hlen : (π.take i).length = i := by
    rw [List.length_take]
    omega
  obtain ⟨h1, h2, h3⟩ := transChain_jq_le hq v hm hr hα hρ (π.take i) s hnd'.2
    (fun j hj => hfree j (List.mem_of_mem_take hj)) hnd'.1 (hfree _ (list_getD_mem hi d)) rfl
  refine ⟨?_, h2, h3⟩
  rw [hlen] at h1
  have hfs : (π.take i ++ [π.getD i d]).toFinset = insert (π.getD i d) (π.take i).toFinset := by
    ext u
    simp [or_comm]
  unfold routeY
  rw [htake, transChain_append_singleton, hfs, freeSet_insert_eq_update]
  exact h1

/-! ## The route inequality -/

/-- **Route inequality (M12).** For a route `π = [v₁, …, v_ρ]` of the cell graph from the paired cell `c`
(`Rqc.IsRoute`): `j(s, c) ≤ (3/2) · routeSum κ Y s π`, `κ = x / (1 − x)`, `x = 2 P_r / q^{2m}`. -/
theorem jq_le_routeSum (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (G : SimpleGraph (Fin n)) {ρ : LatW} (hρ : ρ.PosDef)
    (s : Fin (n / m) → Bool) (c : Fin (n / m)) (π : List (Fin (n / m))) (w : Fin (n / m))
    (hπ : Rqc.IsRoute (cellGraph G v m) s c π w) :
    jq v m ρ s c ≤ (3 / 2) * Rqc.routeSum
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
        (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))) (Yq v m ρ) s π := by
  obtain ⟨hhead, -, hnd, hfree, -, -⟩ := hπ
  have hκ0 := (kappa_mem (r := r) (r' := r') hq hα).1
  set κ := 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) /
    (1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m))
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hPh := hQ.conjTranspose_patProj s
  have hPP := hQ.patProj_mul_self s
  have hℓ1 : 1 ≤ π.length := by
    rcases π with _ | ⟨a, t⟩
    · simp at hhead
    · simp
  have hX := routeX_posDefOn hq v hm hr hα hρ s hnd hfree
  have hY := routeY_posDefOn hq v hm hr hα hρ s hnd hfree
  -- the triangle inequality through the common endpoint
  have hJ : jq v m ρ s c = qjs (routeX v m ρ s π 0) (routeY v m ρ s π 1) := by
    unfold jq
    rw [routeX_zero, routeY_one v m ρ s hhead]
  have h0 : √(jq v m ρ s c) ≤ √(qjs (routeX v m ρ s π 0) (routeX v m ρ s π π.length)) +
      √(qjs (routeY v m ρ s π 1) (routeY v m ρ s π π.length)) := by
    rw [hJ]
    refine (sqrt_qjs_triangle_on hPh hPP (hX 0) (hX π.length) (hY 1)).trans_eq ?_
    rw [routeX_length hq v hm hr hα ρ s hnd, qjs_comm (routeY v m ρ s π π.length)]
  -- the two chains
  have h1 : √(qjs (routeX v m ρ s π 0) (routeX v m ρ s π π.length)) ≤
      ∑ L ∈ Finset.range π.length,
        √(κ ^ L * jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) c)) := by
    rw [Finset.range_eq_Ico]
    refine (sqrt_qjs_le_sum_Ico_on hPh hPP (routeX v m ρ s π) (Nat.zero_le _) fun k _ _ => hX k).trans
      (Finset.sum_le_sum fun L hL => Real.sqrt_le_sqrt ?_)
    exact (routeX_step hq v hm hr hα hρ s hnd hfree (Finset.mem_Ico.1 hL).2 c).1
  have h2 : √(qjs (routeY v m ρ s π 1) (routeY v m ρ s π π.length)) ≤
      ∑ i ∈ Finset.Ico 1 π.length,
        √(κ ^ i * jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i c)) := by
    refine (sqrt_qjs_le_sum_Ico_on hPh hPP (routeY v m ρ s π) hℓ1 fun k _ _ => hY k).trans
      (Finset.sum_le_sum fun i hi => Real.sqrt_le_sqrt ?_)
    exact (routeY_step hq v hm hr hα hρ s hnd hfree (Finset.mem_Ico.1 hi).2 c).1
  -- weighted Cauchy–Schwarz
  have hj1 : ∀ L ∈ Finset.range π.length,
      0 ≤ jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) c) :=
    fun L hL => (routeX_step hq v hm hr hα hρ s hnd hfree (Finset.mem_range.1 hL) c).2.1
  have hj2 : ∀ i ∈ Finset.Ico 1 π.length, 0 ≤ jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i c) :=
    fun i hi => (routeY_step hq v hm hr hα hρ s hnd hfree (Finset.mem_Ico.1 hi).2 c).2.1
  have hA1 : 0 ≤ ∑ L ∈ Finset.range π.length, (2 * κ) ^ L *
      jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) c) :=
    Finset.sum_nonneg fun L hL => mul_nonneg (pow_nonneg (by linarith) L) (hj1 L hL)
  have c1 := sq_sum_sqrt_pow_mul_le (Finset.range π.length) hκ0
    (fun L => jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) c)) hj1
  have c2 := sq_sum_sqrt_pow_mul_le (Finset.Ico 1 π.length) hκ0
    (fun i => jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i c)) hj2
  have hA2 : 0 ≤ ∑ i ∈ Finset.Ico 1 π.length, (2 * κ) ^ i *
      jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i c) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (by linarith) i) (hj2 i hi)
  beta_reduce at c1 c2
  have c1' := c1.trans (mul_le_mul_of_nonneg_right (sum_geometric_two_le π.length) hA1)
  have c2' := c2.trans (mul_le_mul_of_nonneg_right (sum_Ico_one_half_pow_le π.length) hA2)
  rw [one_mul] at c2'
  have key := le_three_mul_of_sqrt_le (Finset.sum_nonneg fun L _ => Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) (h0.trans (add_le_add h1 h2)) c1' c2'
  refine key.trans ?_
  -- `j ≤ Y / 2` termwise
  have r1 : ∑ L ∈ Finset.range π.length, (2 * κ) ^ L *
      jq v m ρ (freeSet s (π.drop (π.length - L)).toFinset) (π.getD (π.length - 1 - L) c) ≤
      1 / 2 * ∑ L ∈ Finset.range π.length, (2 * κ) ^ L *
        (π[π.length - 1 - L]?).elim 0 (Yq v m ρ (freeSet s (π.drop (π.length - L)).toFinset)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun L hL => ?_
    have hL' := Finset.mem_range.1 hL
    rw [list_getElem?_eq_some_getD (by omega : π.length - 1 - L < π.length) c, Option.elim_some]
    have hp : 0 ≤ (2 * κ) ^ L := pow_nonneg (by linarith) L
    calc _ ≤ (2 * κ) ^ L * (Yq v m ρ (freeSet s (π.drop (π.length - L)).toFinset)
            (π.getD (π.length - 1 - L) c) / 2) :=
          mul_le_mul_of_nonneg_left (routeX_step hq v hm hr hα hρ s hnd hfree hL' c).2.2 hp
      _ = _ := by ring
  have r2 : ∑ i ∈ Finset.Ico 1 π.length, (2 * κ) ^ i *
      jq v m ρ (freeSet s (π.take i).toFinset) (π.getD i c) ≤
      1 / 2 * ∑ i ∈ Finset.Ico 1 π.length, (2 * κ) ^ i *
        (π[i]?).elim 0 (Yq v m ρ (freeSet s (π.take i).toFinset)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_Ico.1 hi).2
    rw [list_getElem?_eq_some_getD hi' c, Option.elim_some]
    have hp : 0 ≤ (2 * κ) ^ i := pow_nonneg (by linarith) i
    calc _ ≤ (2 * κ) ^ i * (Yq v m ρ (freeSet s (π.take i).toFinset) (π.getD i c) / 2) :=
          mul_le_mul_of_nonneg_left (routeY_step hq v hm hr hα hρ s hnd hfree hi' c).2.2 hp
      _ = _ := by ring
  unfold Rqc.routeSum
  linarith

end Cell

end StrongKDesign

end
