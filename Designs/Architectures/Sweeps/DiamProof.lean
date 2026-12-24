import StrongKDesign.LayeredSweep
import Architectures.Sweeps.DiamSweep
import Architectures.Sweeps.DiamRestart
import StrongDesign.BridgeBE
import StrongDesign.ProofMeasurable
import StrongDesign.StrongAssembly
import StrongKDesign.Bridge2

/-!
# Two-copy count for a fixed sweep from the diameter

Proof of `DiameterSweeps` (`DiamStatement.lean`).

## Main results

* `block_contract`: over `B₀ ++ B₀` the mass of zeros of the walk tree contracts in expectation.
* `sweep_tail`: from one site, `2 t` sweeps fail to reach consensus with probability at most `diamMass · a^D ρ^t`.
* `diameterSweeps : DiameterSweeps`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

open StrongDesign StrongDesign.Coins

variable {n q : ℕ}

/-! ## Constants, depending on `q`, `Δ`, `χ` only -/

/-- `(1 - p) ^ (5 Δ + 2)`, the probability of a witness. -/
def rho0 (q Δ : ℕ) : ℝ := (1 - coefP q) ^ (5 * Δ + 2)

/-- Unfavourable weight of the first sweep over favourable weight of both sweeps. -/
def cW (q Δ : ℕ) : ℝ := Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ * (2 * Δ : ℕ)

/-- Ratio of neighbouring gate weights times the number of neighbours. -/
def cDK (q Δ : ℕ) : ℝ := (2 * Δ : ℕ) * ((q : ℝ) ^ 2 + 2)

/-- Weight of the second sweep over the first. -/
def cTwo (q Δ χ : ℕ) : ℝ := (1 + cDK q Δ) ^ χ

/-- All unfavourable weight over all favourable weight. -/
def cU (q Δ χ : ℕ) : ℝ := (1 + cTwo q Δ χ) * cW q Δ + cTwo q Δ χ

/-- The slack `η` of the branching factor `a = q² + η`. -/
def diamEta (q Δ χ : ℕ) : ℝ := 1 / (4 * (cU q Δ χ + 1))

/-- The branching factor. -/
def diamA (q Δ χ : ℕ) : ℝ := (q : ℝ) ^ 2 + diamEta q Δ χ

/-- Bound on the total mass of the tree. -/
def diamMass (q Δ χ : ℕ) : ℝ := 1 + 2 / (1 - (q : ℝ) ^ 2 / diamA q Δ χ)

/-- Mass of zeros over weight of the disagreeing tree edges. -/
def cZ (q Δ χ : ℕ) : ℝ :=
  1 / (1 - (q : ℝ) ^ 2 / diamA q Δ χ) +
    (1 + 2 / (1 - (q : ℝ) ^ 2 / diamA q Δ χ)) / ((1 - (q : ℝ) ^ 2 / diamA q Δ χ) * (1 / diamMass q Δ χ))

/-- Mass of zeros over expected favourable weight of a block. -/
def cL (q Δ χ : ℕ) : ℝ := cZ q Δ χ * (1 + cDK q Δ) * (cW q Δ + 1)

/-- Contraction per block of two sweeps. -/
def diamRho (q Δ χ : ℕ) : ℝ := 1 - 1 / ((q : ℝ) ^ 2 + 1) / (2 * cL q Δ χ)

section Constants

variable {Δ χ : ℕ} (hq : 2 ≤ q)
include hq

theorem four_le_sq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem rho0_pos : 0 < rho0 q Δ := by
  refine pow_pos ?_ _
  unfold coefP
  rw [sub_pos, div_lt_one (by positivity)]; linarith

theorem cW_nonneg : 0 ≤ cW q Δ := by
  have := rho0_pos (Δ := Δ) hq
  unfold cW; positivity

omit hq in
theorem cDK_nonneg : 0 ≤ cDK q Δ := by unfold cDK; positivity

omit hq in
theorem one_le_cTwo : 1 ≤ cTwo q Δ χ := one_le_pow₀ (le_add_of_nonneg_right cDK_nonneg)

theorem cU_nonneg : 0 ≤ cU q Δ χ := by
  have h1 := cW_nonneg (Δ := Δ) hq
  have h2 := one_le_cTwo (q := q) (Δ := Δ) (χ := χ)
  unfold cU
  exact add_nonneg (mul_nonneg (by linarith) h1) (by linarith)

theorem diamEta_pos : 0 < diamEta q Δ χ := by
  have := cU_nonneg (Δ := Δ) (χ := χ) hq
  unfold diamEta; positivity

theorem diamEta_le : diamEta q Δ χ ≤ 1 / 4 := by
  have := cU_nonneg (Δ := Δ) (χ := χ) hq
  unfold diamEta
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem diamA_bounds : (q : ℝ) ^ 2 < diamA q Δ χ ∧ diamA q Δ χ ≤ (q : ℝ) ^ 2 + 1 := by
  have h1 := diamEta_pos (Δ := Δ) (χ := χ) hq
  have h2 := diamEta_le (Δ := Δ) (χ := χ) hq
  unfold diamA; constructor <;> linarith

theorem gap_pos : 0 < 1 - (q : ℝ) ^ 2 / diamA q Δ χ := by
  have h := (diamA_bounds (Δ := Δ) (χ := χ) hq).1
  have h4 := four_le_sq hq
  rw [sub_pos, div_lt_one (by linarith)]
  exact h

theorem one_le_diamMass : 1 ≤ diamMass q Δ χ := by
  have := gap_pos (Δ := Δ) (χ := χ) hq
  unfold diamMass
  exact le_add_of_nonneg_right (by positivity)

theorem one_le_cL : 1 ≤ cL q Δ χ := by
  have hg := gap_pos (Δ := Δ) (χ := χ) hq
  have h4 := four_le_sq hq
  have ha := (diamA_bounds (Δ := Δ) (χ := χ) hq).1
  have hM := one_le_diamMass (Δ := Δ) (χ := χ) hq
  have h1 : 1 ≤ cZ q Δ χ := by
    have h2 : 1 ≤ 1 / (1 - (q : ℝ) ^ 2 / diamA q Δ χ) := by
      rw [le_div_iff₀ hg]
      have : 0 ≤ (q : ℝ) ^ 2 / diamA q Δ χ := div_nonneg (by linarith) (by linarith)
      linarith
    unfold cZ
    exact h2.trans (le_add_of_nonneg_right (by positivity))
  have h2 := cDK_nonneg (q := q) (Δ := Δ)
  have h3 := cW_nonneg (Δ := Δ) hq
  unfold cL
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (by linarith)) (by linarith)

theorem diamRho_bounds : 0 ≤ diamRho q Δ χ ∧ diamRho q Δ χ < 1 := by
  have h4 := four_le_sq hq
  have hL := one_le_cL (Δ := Δ) (χ := χ) hq
  have h1 : 1 / ((q : ℝ) ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : 1 / ((q : ℝ) ^ 2 + 1) / (2 * cL q Δ χ) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h3 : 0 < 1 / ((q : ℝ) ^ 2 + 1) / (2 * cL q Δ χ) := by
    have : 0 < cL q Δ χ := by linarith
    positivity
  unfold diamRho
  constructor <;> linarith

end Constants

/-! ## The two sweeps as sums over positions -/

theorem ex_sum {ι : Type*} (s : Finset ι) (B : List (Edge n)) (V : Finset (Fin n)) (F : ι → Finset (Fin n) → ℝ) :
    ex q B V (fun D => ∑ i ∈ s, F i D) = ∑ i ∈ s, ex q B V (F i) := by
  induction B generalizing V with
  | nil => rfl
  | cons e B ih => simp only [ex_cons, ih, mul_sum, sum_add_distrib]

theorem cost_take (f : Finset (Fin n) → Edge n → ℝ) (B : List (Edge n)) (m : ℕ) (V : Finset (Fin n)) :
    cost q f (B.take m) V =
      ∑ k : Fin B.length, if (k : ℕ) < m then ex q (B.take k) V (fun D => f D B[k]) else 0 := by
  induction B generalizing m V with
  | nil => simp [cost]
  | cons e B ih =>
    cases m with
    | zero => simp [cost]
    | succ m =>
      change _ = ∑ k : Fin (B.length + 1),
        if (k : ℕ) < m + 1 then ex q ((e :: B).take k) V (fun D => f D (e :: B)[k]) else 0
      rw [Fin.sum_univ_succ, List.take_succ_cons]
      simp only [cost, ih, mul_sum, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
      split_ifs
      · rfl
      · simp

/-- Layers of a layered list, as a function of the position. -/
theorem exists_layers (Ls : List (List (Edge n))) (h : ∀ L ∈ Ls, L.Pairwise GateDisjoint) :
    ∃ lay : ℕ → ℕ, (∀ k < Ls.flatten.length, lay k < Ls.length) ∧
      ∀ k j (hkj : k < j) (hj : j < Ls.flatten.length),
        Touch (Ls.flatten[k]'(hkj.trans hj)) (Ls.flatten[j]) → lay k < lay j := by
  induction Ls with
  | nil => exact ⟨fun _ => 0, fun k hk => by simp at hk, fun k j _ hj => by simp at hj⟩
  | cons L Ls ih =>
    obtain ⟨lay, h1, h2⟩ := ih fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    have hL := List.pairwise_iff_getElem.1 (h L List.mem_cons_self)
    have hlen : (L :: Ls).flatten.length = L.length + Ls.flatten.length := by simp
    refine ⟨fun k => if k < L.length then 0 else lay (k - L.length) + 1, fun k hk => ?_,
      fun k j hkj hj ht => ?_⟩
    · dsimp only
      split_ifs with hkL
      · simp
      · have := h1 (k - L.length) (by omega)
        simp only [List.length_cons]; omega
    · dsimp only
      simp only [List.flatten_cons] at ht
      by_cases hjL : j < L.length
      · rw [List.getElem_append_left (hkj.trans hjL), List.getElem_append_left hjL] at ht
        exact absurd (hL k j (hkj.trans hjL) hjL hkj) ht
      · rw [ite_eq_right hjL]
        split_ifs with hkL
        · omega
        · rw [List.getElem_append_right (not_lt.1 hkL), List.getElem_append_right (not_lt.1 hjL)] at ht
          have := h2 (k - L.length) (j - L.length) (by omega) (by omega) ht
          omega

/-- **Tracing back.** `X₁ j`, `X₂ j` are the probabilities of a disagreement at position `j` in the two sweeps. -/
theorem second_le_first {P : ℕ} (adj : Fin P → Fin P → Prop) [DecidableRel adj]
    (lay : Fin P → ℕ) {χ D : ℕ} {K : ℝ} (hK : 0 ≤ K) (hlay : ∀ j, lay j < χ)
    (hstep : ∀ k j, k < j → adj k j → lay k < lay j) (hD : ∀ k, (univ.filter fun j => adj k j).card ≤ D)
    (w X1 X2 : Fin P → ℝ) (hw : ∀ k, 0 ≤ w k) (hX1 : ∀ k, 0 ≤ X1 k) (hX2 : ∀ k, 0 ≤ X2 k)
    (hwK : ∀ j k, adj k j → w j ≤ K * w k)
    (htr : ∀ j, X2 j ≤ (∑ k, if j < k then (if adj k j then X1 k else 0) else 0) +
      ∑ k, if k < j then (if adj k j then X2 k else 0) else 0) :
    ∑ k, w k * X2 k ≤ (1 + D * K) ^ χ * ∑ k, w k * X1 k := by
  set T := ∑ k, w k * X1 k with hT
  set A : ℕ → ℝ := fun m => ∑ k, if lay k < m then w k * X2 k else 0 with hA
  have hT0 : 0 ≤ T := sum_nonneg fun k _ => mul_nonneg (hw k) (hX1 k)
  have hA0 : ∀ m, 0 ≤ A m := fun m => sum_nonneg fun k _ => by
    split_ifs
    exacts [mul_nonneg (hw k) (hX2 k), le_rfl]
  have hrec : ∀ m, A (m + 1) ≤ A m + D * K * (T + A m) := by
    intro m
    set g : Fin P → ℝ := fun k => w k * X1 k + if lay k < m then w k * X2 k else 0 with hg
    have hg0 : ∀ k, 0 ≤ g k := fun k => by
      refine add_nonneg (mul_nonneg (hw k) (hX1 k)) ?_
      split_ifs
      exacts [mul_nonneg (hw k) (hX2 k), le_rfl]
    have hsumg : ∑ k, g k = T + A m := sum_add_distrib
    have hsplit : A (m + 1) = A m + ∑ j, if lay j = m then w j * X2 j else 0 := by
      simp only [hA, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy (lay j) m with h | h | h
      · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne, add_zero]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, zero_add]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne', add_zero]
    have hone : ∀ j, (if lay j = m then w j * X2 j else 0) ≤ ∑ k, if adj k j then K * g k else 0 := by
      intro j
      have hnn : 0 ≤ ∑ k, if adj k j then K * g k else 0 := sum_nonneg fun k _ => by
        split_ifs
        exacts [mul_nonneg hK (hg0 k), le_rfl]
      split_ifs with hj
      swap
      · exact hnn
      refine (mul_le_mul_of_nonneg_left (htr j) (hw j)).trans ?_
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun k _ => ?_
      by_cases hadj : adj k j
      swap
      · simp [hadj]
      simp only [ite_eq_left hadj]
      have h1 := hwK j k hadj
      have h2 : w j * X1 k ≤ K * g k := by
        refine (mul_le_mul_of_nonneg_right h1 (hX1 k)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hK
        split_ifs
        exacts [mul_nonneg (hw k) (hX2 k), le_rfl]
      rcases lt_trichotomy k j with h | h | h
      · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add]
        have hk : lay k < m := hj ▸ hstep k j h hadj
        refine (mul_le_mul_of_nonneg_right h1 (hX2 k)).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [hg]
        simp only [ite_eq_left hk]
        exact le_add_of_nonneg_left (mul_nonneg (hw k) (hX1 k))
      · subst h
        simp only [lt_irrefl, ite_false, add_zero, mul_zero]
        exact mul_nonneg hK (hg0 k)
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
        exact h2
    have hbound : ∑ j, (if lay j = m then w j * X2 j else 0) ≤ D * K * (T + A m) := by
      refine (sum_le_sum fun j _ => hone j).trans ?_
      rw [sum_comm, ← hsumg, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD k) (mul_nonneg hK (hg0 k))
    rw [hsplit]; linarith
  have hgeo : ∀ m, A m + T ≤ (1 + D * K) ^ m * T := by
    intro m
    induction m with
    | zero => simp [hA]
    | succ m ih =>
      have h1 := hrec m
      have h2 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 + D * K by positivity)
      rw [pow_succ', mul_assoc]
      linarith
  have hχ : A χ = ∑ k, w k * X2 k := sum_congr rfl fun k _ => ite_eq_left (hlay k)
  have := hgeo χ
  rw [hχ] at this
  linarith

theorem ex_near (h : Edge n) (B₀ l : List (Edge n)) (k : Fin B₀.length) (V : Finset (Fin n)) :
    ex q l V (fun D => near h D B₀[k]) = if Touch B₀[k] h then ex q l V (fun D => ind D B₀[k]) else 0 := by
  unfold near
  split_ifs
  · rfl
  · exact ex_const _ _ _ _

/-- A disagreement at position `j` in the second sweep comes from a neighbouring disagreement since the first firing. -/
theorem trace_le (B₀ : List (Edge n)) (V : Finset (Fin n)) (j : Fin B₀.length) :
    ex q (B₀ ++ B₀.take j) V (fun D => ind D B₀[j]) ≤
      (∑ k : Fin B₀.length, if j < k then
        (if Touch B₀[k] B₀[j] then ex q (B₀.take k) V (fun D => ind D B₀[k]) else 0) else 0) +
      ∑ k : Fin B₀.length, if k < j then
        (if Touch B₀[k] B₀[j] then ex q (B₀ ++ B₀.take k) V (fun D => ind D B₀[k]) else 0) else 0 := by
  have hj : (j : ℕ) < B₀.length := j.2
  set M := B₀.drop (j + 1) ++ B₀.take j with hM
  have hsplit : B₀ ++ B₀.take j = B₀.take j ++ (B₀[j] :: M) := by
    have : B₀.take j ++ B₀[j] :: B₀.drop (j + 1) = B₀ := by
      rw [Fin.getElem_fin, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
    rw [hM, ← List.cons_append, ← List.append_assoc, this]
  have htake : B₀.take j ++ [B₀[j]] = B₀.take (j + 1) := List.take_append_getElem hj
  have h1 : ex q (B₀ ++ B₀.take j) V (fun D => ind D B₀[j]) ≤
      ex q (B₀.take (j + 1)) V (cost q (near B₀[j]) M) := by
    rw [hsplit, ex_append, ← htake, ex_append]
    exact ex_mono _ _ _ fun D => ex_ind_after _ _ _
  have h2 : ex q (B₀.take (j + 1)) V (cost q (near B₀[j]) M) =
      ex q (B₀.take (j + 1)) V (cost q (near B₀[j]) (B₀.drop (j + 1))) +
        ex q B₀ V (cost q (near B₀[j]) (B₀.take j)) := by
    have e1 : cost q (near B₀[j]) M = fun D => cost q (near B₀[j]) (B₀.drop (j + 1)) D +
        ex q (B₀.drop (j + 1)) D (cost q (near B₀[j]) (B₀.take j)) := by
      funext D; rw [hM, cost_append]
    rw [e1, ex_add, ← ex_append q (B₀.take (j + 1)), List.take_append_drop]
  have h3 : ex q (B₀.take (j + 1)) V (cost q (near B₀[j]) (B₀.drop (j + 1))) =
      ∑ k : Fin B₀.length, if j < k then
        (if Touch B₀[k] B₀[j] then ex q (B₀.take k) V (fun D => ind D B₀[k]) else 0) else 0 := by
    have h5 := cost_append (q := q) (near B₀[j]) (B₀.take (j + 1)) (B₀.drop (j + 1)) V
    rw [List.take_append_drop, cost_eq_sum, cost_take] at h5
    rw [← sub_eq_iff_eq_add'.2 h5, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : j < k
    · rw [ite_eq_right (by rw [Fin.lt_def] at h; omega), ite_eq_left h, sub_zero, ex_near]
    · rw [ite_eq_left (by rw [Fin.lt_def] at h; omega), ite_eq_right h, sub_self]
  have h4' : ex q B₀ V (cost q (near B₀[j]) (B₀.take j)) =
      ∑ k : Fin B₀.length, if k < j then
        (if Touch B₀[k] B₀[j] then ex q (B₀ ++ B₀.take k) V (fun D => ind D B₀[k]) else 0) else 0 := by
    have e1 : cost q (near B₀[j]) (B₀.take j) = fun D => ∑ k : Fin B₀.length,
        if (k : ℕ) < j then ex q (B₀.take k) D (fun E => near B₀[j] E B₀[k]) else 0 := by
      funext D; exact cost_take _ _ _ _
    rw [e1, ex_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k < j
    · have h' : (k : ℕ) < j := h
      simp only [ite_eq_left h, ite_eq_left h']
      rw [← ex_append, ex_near]
    · have h' : ¬ (k : ℕ) < j := h
      simp only [ite_eq_right h, ite_eq_right h']
      exact ex_const _ _ _ _
  linarith

/-! ## The block -/

section Block

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℝ} {o : Fin n}

/-- Total parent weight of the two orientations of a gate. -/
def wt2 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (e : Edge n) : ℝ :=
  par G a o e.1.1 e.1.2 + par G a o e.1.2 e.1.1

/-- Mass of zeros. -/
def zmass (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (V : Finset (Fin n)) : ℝ :=
  ∑ x ∈ Vᶜ, mass G a o x

theorem wt2_eq {e : Edge n} {x y : Fin n} (h : edgeSym e = s(x, y)) :
    wt2 G a o e = par G a o x y + par G a o y x := by
  unfold wt2
  rcases ends_of_edgeSym h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact add_comm _ _

theorem wt2_nonneg (ha : 2 ≤ a) (e : Edge n) : 0 ≤ wt2 G a o e :=
  add_nonneg (par_nonneg ha _ _) (par_nonneg ha _ _)

theorem gp_add_gm (V : Finset (Fin n)) (e : Edge n) :
    gp G a o V e + gm G a o V e = wt2 G a o e * ind V e := by
  by_cases hc : IsConflict V e
  swap
  · simp [gp, gm, ind, conf_of_not_conflict _ hc]
  obtain ⟨w, z, hs, hw, hz⟩ := conflict_ends hc
  rw [gp, gm, ind, conf_eq _ hs hw hz, conf_eq _ hs hw hz, conf_eq _ hs hw hz, wt2_eq hs]
  ring

theorem zmass_nonneg (ha : 2 ≤ a) (V : Finset (Fin n)) : 0 ≤ zmass G a o V :=
  sum_nonneg fun _ _ => mass_nonneg ha _

variable {Δ : ℕ} (hq : 2 ≤ q) (hQa : (q : ℝ) ^ 2 < a) (haQ : a ≤ (q : ℝ) ^ 2 + 1)
  (hΔ : Δ ≤ q ^ 2 + 1) (hdeg : ∀ v, G.degree v ≤ Δ)
include hq hQa haQ hΔ hdeg

omit hQa haQ hdeg hq in
theorem degree_sub_one_le : (Δ : ℝ) - 1 ≤ (q : ℝ) ^ 2 := by
  have : (Δ : ℝ) ≤ (q : ℝ) ^ 2 + 1 := by exact_mod_cast hΔ
  linarith

/-- **Drift of one gate.** -/
theorem gate_drift {e : Edge n} (he : G.Adj e.1.1 e.1.2) (V : Finset (Fin n)) :
    coefP q * zmass G a o (step V e true) + (1 - coefP q) * zmass G a o (step V e false) ≤
      zmass G a o V + (-(1 / ((q : ℝ) ^ 2 + 1)) * gp G a o V e + (a - (q : ℝ) ^ 2) / a * gm G a o V e) := by
  have h4 := four_le_sq hq
  have ha : (2 : ℝ) ≤ a := by linarith
  have hQ := degree_sub_one_le hΔ
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  by_cases hc : IsConflict V e
  swap
  · rw [step_of_not_conflict hc, step_of_not_conflict hc, gp, gm, conf_of_not_conflict _ hc,
      conf_of_not_conflict _ hc]
    simp only [mul_zero, add_zero]
    exact le_of_eq (by ring)
  obtain ⟨x, y, hxy, hx, hy⟩ := conflict_ends hc
  have hadj : G.Adj x y := by
    rcases ends_of_edgeSym hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at he
    · rw [h1, h2] at he; exact he.symm
  have hmem := mem_step_of_ends hxy hx hy
  have ht : step V e true = insert y V := by
    ext v; rw [hmem, mem_insert]; split_ifs <;> grind
  have hf : step V e false = V.erase x := by
    ext v; rw [hmem, mem_erase]; split_ifs <;> grind
  have z1 : zmass G a o (insert y V) = zmass G a o V - mass G a o y := by
    unfold zmass
    rw [compl_insert, sum_erase_eq_sub (by simpa using hy)]
  have z2 : zmass G a o (V.erase x) = zmass G a o V + mass G a o x := by
    unfold zmass
    rw [compl_erase, sum_insert (by simpa using hx), add_comm]
  rw [ht, hf, z1, z2, gp, gm, conf_eq _ hxy hx hy, conf_eq _ hxy hx hy, mass_eq hadj, mass_eq hadj.symm]
  have hμx := mu_le_par (o := o) ha hQ hQ2 hQa hdeg haQ2 hadj.symm
  have hbr := bran_nonneg (G := G) (o := o) ha x y
  have hW := par_nonneg (G := G) (o := o) ha y x
  -- the favourable part of the child weight
  have key : 2 * par G a o x y - (q : ℝ) ^ 2 * mu G a o (x, y) ≤
      (2 - (q : ℝ) ^ 2 / a) * bran G a o x y := by
    have ha0 : (0 : ℝ) < a := by linarith
    have hc2 : 0 ≤ 2 - (q : ℝ) ^ 2 / a := by
      have : (q : ℝ) ^ 2 / a < 1 := (div_lt_one ha0).2 hQa
      linarith
    have hN := sum_nonneg fun t (_ : t ∈ (G.neighborFinset x).erase y) => mu_nonneg (G := G) (o := o) ha (t, x)
    rw [mu_adj ha hQ hQ2 hQa hdeg haQ2 hadj]
    unfold par bran
    set N := ∑ t ∈ (G.neighborFinset x).erase y, mu G a o (t, x)
    have hR : 2 * (if x = o then (1 : ℝ) else 0) - (q : ℝ) ^ 2 * (rfac G a o * if x = o then 1 else 0) ≤
        (2 - (q : ℝ) ^ 2 / a) * (if x = o ∧ 2 ≤ G.degree o then 1 else 0) := by
      by_cases h : x = o
      swap
      · rw [ite_eq_right h, ite_eq_right (fun k => h k.1)]; simp
      rw [ite_eq_left h]
      unfold rfac
      by_cases h1 : G.degree o ≤ 1
      · rw [ite_eq_left h1, ite_eq_right (by omega)]; linarith
      · rw [ite_eq_right h1, ite_eq_left ⟨h, by omega⟩]
        exact le_of_eq (by ring)
    have hS : 2 * N - (q : ℝ) ^ 2 * (cfac G a x * N) ≤
        (2 - (q : ℝ) ^ 2 / a) * (if 3 ≤ G.degree x then N else 0) := by
      unfold cfac
      by_cases h1 : G.degree x ≤ 2
      · rw [ite_eq_left h1, ite_eq_right (by omega), mul_zero]
        have := mul_nonneg (sub_nonneg.2 h4) hN
        linarith
      · rw [ite_eq_right h1, ite_eq_left (by omega)]
        exact le_of_eq (by ring)
    linarith
  unfold coefP
  have hQ1 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have ha0 : (0 : ℝ) < a := by linarith
  set Q := (q : ℝ) ^ 2 with hQdef
  have hcoef : 2 - Q / a ≤ 1 + (Q + 1) * ((a - Q) / a) := by
    have h1 : 2 - Q / a = 1 + (a - Q) / a := by field_simp; ring
    have h2 : 0 ≤ (a - Q) / a := div_nonneg (by linarith) ha0.le
    rw [h1]
    have := le_mul_of_one_le_left h2 (show (1 : ℝ) ≤ Q + 1 by linarith)
    linarith
  have hb := mul_le_mul_of_nonneg_right hcoef hbr
  have hW2 := mul_nonneg (show (0 : ℝ) ≤ Q - 2 by linarith) hW
  rw [← sub_nonneg]
  have e1 : ∀ Z Wx Wy μx μy B s : ℝ,
      Z + (-(1 / (Q + 1)) * (Wx - B + Wy) + s * B) -
        (Q / (Q + 1) * (Z - (Wy + μx)) + (1 - Q / (Q + 1)) * (Z + (Wx + μy))) =
      (Q * μx + Q * Wy - Wx - μy - Wx + B - Wy + (Q + 1) * s * B) / (Q + 1) := by
    intro Z Wx Wy μx μy B s
    field_simp
    ring
  rw [e1]
  refine div_nonneg ?_ hQ1.le
  linarith

theorem ex_zmass_le {l : List (Edge n)} (hl : ∀ e ∈ l, G.Adj e.1.1 e.1.2) (V : Finset (Fin n)) :
    ex q l V (zmass G a o) ≤ zmass G a o V +
      cost q (fun D e => -(1 / ((q : ℝ) ^ 2 + 1)) * gp G a o D e + (a - (q : ℝ) ^ 2) / a * gm G a o D e) l V := by
  induction l generalizing V with
  | nil => simp [cost]
  | cons e l ih =>
    have hl' : ∀ e ∈ l, G.Adj e.1.1 e.1.2 := fun f hf => hl f (List.mem_cons_of_mem _ hf)
    have h1 := avg_le_avg (q := q) (ih hl' (step V e true)) (ih hl' (step V e false))
    have h2 := gate_drift (o := o) hq hQa haQ hΔ hdeg (hl e List.mem_cons_self) V
    rw [ex_cons]; simp only [cost]
    linarith

theorem wt2_le_of_touch {e f : Edge n} (he : G.Adj e.1.1 e.1.2) (hf : G.Adj f.1.1 f.1.2) (ht : Touch e f) :
    wt2 G a o e ≤ ((q : ℝ) ^ 2 + 2) * wt2 G a o f := by
  have h4 := four_le_sq hq
  have ha : (2 : ℝ) ≤ a := by linarith
  have hQ := degree_sub_one_le hΔ
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  obtain ⟨y, hye, hyf⟩ : ∃ y, y ∈ edgeSym e ∧ y ∈ edgeSym f := by
    unfold Touch GateDisjoint at ht
    unfold edgeSym
    simp only [Sym2.mem_iff]
    by_cases h1 : e.1.1 = f.1.1
    · exact ⟨_, Or.inl rfl, Or.inl h1⟩
    by_cases h2 : e.1.1 = f.1.2
    · exact ⟨_, Or.inl rfl, Or.inr h2⟩
    by_cases h3 : e.1.2 = f.1.1
    · exact ⟨_, Or.inr rfl, Or.inl h3⟩
    by_cases h4 : e.1.2 = f.1.2
    · exact ⟨_, Or.inr rfl, Or.inr h4⟩
    exact absurd ⟨h1, h2, h3, h4⟩ ht
  have other : ∀ g : Edge n, G.Adj g.1.1 g.1.2 → y ∈ edgeSym g → ∃ x, edgeSym g = s(y, x) ∧ G.Adj y x := by
    intro g hg hy
    obtain ⟨x, hx⟩ := Sym2.mem_iff_exists.1 hy
    refine ⟨x, hx, ?_⟩
    have : s(y, x) ∈ G.edgeSet := hx ▸ hg
    exact this
  obtain ⟨x, hx, hax⟩ := other e he hye
  obtain ⟨z, hz, haz⟩ := other f hf hyf
  rw [wt2_eq hx, wt2_eq hz]
  have h1 : par G a o y x ≤ mass G a o y := by
    rw [mass_eq hax]; exact le_add_of_nonneg_right (mu_nonneg ha _)
  have h2 : par G a o x y ≤ a * mass G a o y := by
    refine (par_le_mu ha hQ hQ2 hQa hdeg haQ2 hax.symm).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [mass_eq hax]; exact le_add_of_nonneg_left (par_nonneg ha _ _)
  have h3 : mass G a o y ≤ par G a o y z + par G a o z y := by
    rw [mass_eq haz]
    exact add_le_add le_rfl (mu_le_par ha hQ hQ2 hQa hdeg haQ2 haz.symm)
  have hm := mass_nonneg (G := G) (o := o) ha y
  calc par G a o y x + par G a o x y ≤ (a + 1) * mass G a o y := by linarith
    _ ≤ ((q : ℝ) ^ 2 + 2) * (par G a o y z + par G a o z y) :=
        mul_le_mul (by linarith) h3 hm (by positivity)

omit hq hQa haQ hΔ hdeg in
/-- Every disagreeing tree edge sits over a disagreeing gate of the sweep. -/
theorem sum_par_le (ha : 2 ≤ a) {B : List (Edge n)} (hcov : ∀ u v, G.Adj u v → s(u, v) ∈ B.map edgeSym)
    (V : Finset (Fin n)) (φ : Fin n → Fin n → ℝ) (hφ : ∀ u v, G.Adj u v → φ u v ≤ par G a o u v + par G a o v u) :
    ∑ u ∈ V, ∑ v ∈ Vᶜ, (if G.Adj u v then φ u v else 0) ≤ ∑ k : Fin B.length, wt2 G a o B[k] * ind V B[k] := by
  rw [← sum_product' V Vᶜ (fun u v => if G.Adj u v then φ u v else 0), ← sum_filter]
  set S := (V ×ˢ Vᶜ).filter fun p => G.Adj p.1 p.2 with hS
  have hex : ∀ p ∈ S, ∃ k : Fin B.length, edgeSym B[k] = s(p.1, p.2) := by
    intro p hp
    rw [hS, mem_filter] at hp
    obtain ⟨e, he, hes⟩ := List.mem_map.1 (hcov _ _ hp.2)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    exact ⟨⟨k, hk⟩, hes⟩
  have hnn : ∀ k : Fin B.length, 0 ≤ wt2 G a o B[k] * ind V B[k] := fun k =>
    mul_nonneg (wt2_nonneg ha _) (ind_nonneg _ _)
  rcases S.eq_empty_or_nonempty with h | ⟨p0, hp0⟩
  · rw [h, sum_empty]; exact sum_nonneg fun k _ => hnn k
  obtain ⟨k0, -⟩ := hex p0 hp0
  have hex' : ∀ p, ∃ k : Fin B.length, p ∈ S → edgeSym B[k] = s(p.1, p.2) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨k, hk⟩ := hex p hp
      exact ⟨k, fun _ => hk⟩
    · exact ⟨k0, fun h => absurd h hp⟩
  choose κ hκ using hex'
  have hmem : ∀ p ∈ S, p.1 ∈ V ∧ p.2 ∉ V ∧ G.Adj p.1 p.2 := by
    intro p hp
    rw [hS, mem_filter, mem_product, mem_compl] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hinj : Set.InjOn κ S := by
    intro p hp r hr h
    have h1 : s(p.1, p.2) = s(r.1, r.2) := by
      rw [← hκ p hp, ← hκ r hr, h]
    rcases Sym2.eq_iff.1 h1 with ⟨u, v⟩ | ⟨u, _⟩
    · exact Prod.ext u v
    · exact absurd (u ▸ (hmem p hp).1) (hmem r hr).2.1
  have hle : ∀ p ∈ S, φ p.1 p.2 ≤ wt2 G a o B[κ p] * ind V B[κ p] := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    rw [ind, conf_eq _ (hκ p hp) h1 h2, mul_one, wt2_eq (hκ p hp)]
    exact hφ _ _ h3
  refine (sum_le_sum hle).trans ?_
  rw [← sum_image (f := fun k : Fin B.length => wt2 G a o B[k] * ind V B[k]) hinj]
  exact sum_le_univ_sum_of_nonneg hnn

end Block

theorem witness_sum {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} {a : ℝ} (hq : 2 ≤ q) (ha : 2 ≤ a)
    (haQ : a ≤ (q : ℝ) ^ 2 + 1) (hQ : (Δ : ℝ) - 1 ≤ (q : ℝ) ^ 2) (hQa : (q : ℝ) ^ 2 < a)
    (hdeg : ∀ v, G.degree v ≤ Δ) {B₀ : List (Edge n)} (hsimple : Simple G B₀)
    (hcov : ∀ u v, G.Adj u v → s(u, v) ∈ B₀.map edgeSym) (o : Fin n) (V : Finset (Fin n)) :
    cost q (gm G a o) B₀ V ≤ cW q Δ * cost q (gp G a o) (B₀ ++ B₀) V := by
  have hadj := hsimple.1
  have hnd := hsimple.2
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith [four_le_sq hq]
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  have hr := rho0_pos (Δ := Δ) hq
  have hone : ∀ j : Fin B₀.length, ex q (B₀.take j) V (fun D => gm G a o D B₀[j]) ≤
      Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ * cost q (gpn G a o B₀[j]) (B₀ ++ B₀) V := by
    intro j
    have hj : (j : ℕ) < B₀.length := j.2
    set e := B₀[j] with he
    set R := B₀.drop (j + 1) ++ B₀.take j with hR
    have hdrop : B₀.drop j = e :: B₀.drop (j + 1) := List.drop_eq_getElem_cons hj
    have hperm : (e :: R).Perm B₀ := by
      rw [hR, ← List.cons_append, ← hdrop]
      exact List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hs : Simple G (e :: R) :=
      ⟨fun f hf => hadj f (hperm.mem_iff.1 hf), (hperm.map edgeSym).nodup_iff.2 hnd⟩
    have hc : ∀ u v, G.Adj u v → s(u, v) ∈ (e :: R).map edgeSym := fun u v h =>
      (hperm.map edgeSym).mem_iff.2 (hcov u v h)
    have hb : ∀ D, gm G a o D e ≤ Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ *
        cost q (gpn G a o e) (e :: (R ++ [e])) D := by
      intro D
      have h := bran_le_cost (o := o) ha hQ hQ2 hQa hdeg haQ2 hq hs hc D
      have hC := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) (e :: (R ++ [e])) D
      rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haQ (Nat.cast_nonneg _)) hC)
    refine (ex_mono _ _ _ hb).trans ?_
    rw [ex_smul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hr.le)
    have hpre : B₀.drop j ++ B₀ = (e :: (R ++ [e])) ++ B₀.drop (j + 1) := by
      have h1 : B₀.take j ++ e :: B₀.drop (j + 1) = B₀ := by rw [← hdrop, List.take_append_drop]
      conv_lhs => arg 2; rw [← h1]
      rw [hdrop, hR]
      simp
    have h1 : ∀ D, cost q (gpn G a o e) (e :: (R ++ [e])) D ≤ cost q (gpn G a o e) (B₀.drop j ++ B₀) D := by
      intro D
      rw [hpre, cost_append]
      exact le_add_of_nonneg_right (ex_nonneg _ _ _ fun E => cost_nonneg (gpn_nonneg ha e) _ _)
    refine (ex_mono _ _ _ h1).trans ?_
    have h2 := cost_append (q := q) (gpn G a o e) (B₀.take j) (B₀.drop j ++ B₀) V
    rw [← List.append_assoc, List.take_append_drop] at h2
    rw [h2]
    exact le_add_of_nonneg_left (cost_nonneg (gpn_nonneg ha e) _ _)
  have hsum : ∑ j : Fin B₀.length, cost q (gpn G a o B₀[j]) (B₀ ++ B₀) V ≤ (2 * Δ : ℕ) * cost q (gp G a o) (B₀ ++ B₀) V := by
    rw [← cost_sum, ← cost_smul]
    refine cost_mono (fun D h hh => ?_) V
    have hh' : h ∈ B₀ := by simpa using hh
    unfold gpn
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gp_nonneg ha _ _)
    exact_mod_cast card_touch_le hdeg hsimple h
  rw [cost_eq_sum]
  refine (sum_le_sum fun j _ => hone j).trans ?_
  rw [← mul_sum, cW, mul_assoc (Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ)]
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg (by positivity) hr.le)

theorem touch_symm (e f : Edge n) (h : Touch e f) : Touch f e := by
  intro h'
  unfold GateDisjoint at h'
  exact h ⟨h'.1.symm, h'.2.2.1.symm, h'.2.1.symm, h'.2.2.2.symm⟩

theorem card_touched_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ v, G.degree v ≤ Δ)
    {B₀ : List (Edge n)} (hs : Simple G B₀) (k : Fin B₀.length) :
    (univ.filter fun j : Fin B₀.length => Touch B₀[k] B₀[j]).card ≤ 2 * Δ := by
  refine le_trans (card_le_card fun j hj => ?_) (card_touch_le hdeg hs (B₀[k.1]'k.2))
  rw [mem_filter] at hj ⊢
  exact ⟨mem_univ _, touch_symm _ _ hj.2⟩

/-- Weight of the disagreements of one sweep, by position. -/
theorem cost_weight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (B : List (Edge n)) (V : Finset (Fin n)) :
    cost q (gp G a o) B V + cost q (gm G a o) B V =
      ∑ k : Fin B.length, wt2 G a o B[k] * ex q (B.take k) V (fun D => ind D B[k]) := by
  have h : (fun D e => gp G a o D e + gm G a o D e) = fun D e => wt2 G a o e * ind D e := by
    funext D e; exact gp_add_gm D e
  rw [← cost_add, h, cost_eq_sum]
  exact sum_congr rfl fun k _ => ex_smul _ _ _ _ _

section Sweeps

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℝ} {o : Fin n} {Δ χ : ℕ} (hq : 2 ≤ q)
  (hQa : (q : ℝ) ^ 2 < a) (haQ : a ≤ (q : ℝ) ^ 2 + 1) (hΔ : Δ ≤ q ^ 2 + 1) (hdeg : ∀ v, G.degree v ≤ Δ)
  {B₀ : List (Edge n)} (hs : Simple G B₀)

include hq hQa haQ hΔ hdeg hs

/-- **The second sweep costs at most a constant times the first.** -/
theorem sweep_two_le {Ls : List (List (Edge n))} (hLs : Ls.length ≤ χ) (hflat : B₀ = Ls.flatten)
    (hpair : ∀ L ∈ Ls, L.Pairwise GateDisjoint) (V : Finset (Fin n)) :
    ex q B₀ V (cost q (gp G a o) B₀) + ex q B₀ V (cost q (gm G a o) B₀) ≤
      cTwo q Δ χ * (cost q (gp G a o) B₀ V + cost q (gm G a o) B₀ V) := by
  have ha : (2 : ℝ) ≤ a := by linarith [four_le_sq hq]
  have hadj := hs.1
  have hT2 : ex q B₀ V (cost q (gp G a o) B₀) + ex q B₀ V (cost q (gm G a o) B₀) =
      ∑ k : Fin B₀.length, wt2 G a o B₀[k] * ex q (B₀ ++ B₀.take k) V (fun D => ind D B₀[k]) := by
    rw [← ex_add, ex_congr q B₀ V (fun D => cost_weight (q := q) G a o B₀ D), ex_sum]
    exact sum_congr rfl fun k _ => by rw [ex_smul, ← ex_append]
  have hlay : ∃ lay : Fin B₀.length → ℕ, (∀ j, lay j < χ) ∧
      ∀ k j : Fin B₀.length, k < j → Touch B₀[k] B₀[j] → lay k < lay j := by
    subst hflat
    obtain ⟨lay, h1, h2⟩ := exists_layers Ls hpair
    exact ⟨fun k => lay k, fun j => (h1 j j.2).trans_le hLs, fun k j hkj ht => h2 k j hkj j.2 ht⟩
  obtain ⟨lay, hlay1, hlay2⟩ := hlay
  rw [hT2, cost_weight]
  exact second_le_first (fun k j : Fin B₀.length => Touch B₀[k] B₀[j]) lay (K := (q : ℝ) ^ 2 + 2)
    (by positivity) hlay1 hlay2 (card_touched_le hdeg hs) _ _ _ (fun k => wt2_nonneg ha _)
    (fun k => ex_nonneg _ _ _ fun D => ind_nonneg _ _) (fun k => ex_nonneg _ _ _ fun D => ind_nonneg _ _)
    (fun j k h => wt2_le_of_touch hq hQa haQ hΔ hdeg (hadj _ (List.getElem_mem _))
      (hadj _ (List.getElem_mem _)) (touch_symm _ _ h)) (trace_le B₀ V)

/-- **The initial disagreements are paid for by the first sweep.** -/
theorem initial_le (V : Finset (Fin n)) :
    ∑ k : Fin B₀.length, wt2 G a o B₀[k] * ind V B₀[k] ≤
      (1 + cDK q Δ) * (cost q (gp G a o) B₀ V + cost q (gm G a o) B₀ V) := by
  have ha : (2 : ℝ) ≤ a := by linarith [four_le_sq hq]
  have hadj := hs.1
  rw [cost_weight]
  set w : Fin B₀.length → ℝ := fun k => wt2 G a o B₀[k] with hw
  set X1 : Fin B₀.length → ℝ := fun k => ex q (B₀.take k) V (fun D => ind D B₀[k]) with hX1
  have hX1n : ∀ k, 0 ≤ X1 k := fun k => ex_nonneg _ _ _ fun D => ind_nonneg _ _
  have hwn : ∀ k, 0 ≤ w k := fun k => wt2_nonneg ha _
  change ∑ k, w k * ind V B₀[k] ≤ (1 + cDK q Δ) * ∑ k, w k * X1 k
  have hind : ∀ j : Fin B₀.length, ind V B₀[j] ≤
      X1 j + ∑ k : Fin B₀.length, (if Touch B₀[k] B₀[j] then X1 k else 0) := by
    intro j
    refine (ind_le_ex (q := q) B₀[j] (B₀.take j) V).trans (add_le_add le_rfl ?_)
    rw [cost_take]
    refine sum_le_sum fun k _ => ?_
    by_cases h : (k : ℕ) < j
    · rw [ite_eq_left h, ex_near]
    · rw [ite_eq_right h]
      split_ifs
      exacts [hX1n k, le_rfl]
  have h1 : ∑ k, w k * ind V B₀[k] ≤ ∑ j : Fin B₀.length, (w j * X1 j +
      ∑ k : Fin B₀.length, if Touch B₀[k] B₀[j] then ((q : ℝ) ^ 2 + 2) * (w k * X1 k) else 0) := by
    refine sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (hind j) (hwn j)).trans ?_
    rw [mul_add, mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
    split_ifs with h
    swap
    · rw [mul_zero]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (wt2_le_of_touch hq hQa haQ hΔ hdeg (hadj _ (List.getElem_mem _))
      (hadj _ (List.getElem_mem _)) (touch_symm _ _ h)) (hX1n k)
  have h2 : ∑ j : Fin B₀.length,
      (∑ k : Fin B₀.length, if Touch B₀[k] B₀[j] then ((q : ℝ) ^ 2 + 2) * (w k * X1 k) else 0) ≤
        cDK q Δ * ∑ k, w k * X1 k := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, cDK, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touched_le hdeg hs k)
      (mul_nonneg (by positivity) (mul_nonneg (hwn k) (hX1n k)))
  rw [sum_add_distrib] at h1
  linarith

end Sweeps

/-- **One block of two sweeps contracts the mass of zeros**, when the ones carry mass at least `1 / diamMass`. -/
theorem block_contract {Δ χ : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ Δ) {B₀ : List (Edge n)} (hB : LayeredSweep G χ B₀) (o : Fin n) (V : Finset (Fin n))
    (hones : 1 / diamMass q Δ χ ≤ ∑ x ∈ V, mass G (diamA q Δ χ) o x) :
    ex q (B₀ ++ B₀) V (zmass G (diamA q Δ χ) o) ≤ diamRho q Δ χ * zmass G (diamA q Δ χ) o V := by
  obtain ⟨hadj, hcov, hnd, Ls, hLs, hflat, hpair⟩ := hB
  have h4 := four_le_sq hq
  obtain ⟨hQa, haQ⟩ := diamA_bounds (Δ := Δ) (χ := χ) hq
  have e1 : diamA q Δ χ - (q : ℝ) ^ 2 = diamEta q Δ χ := by unfold diamA; ring
  generalize diamA q Δ χ = a at hQa haQ e1 hones ⊢
  have ha : (2 : ℝ) ≤ a := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hQ := degree_sub_one_le hΔ
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  have hsimple : Simple G B₀ := ⟨hadj, hnd⟩
  have hstep := ex_zmass_le (o := o) hq hQa haQ hΔ hdeg (l := B₀ ++ B₀)
    (fun e he => hadj e (by simpa using he)) V
  rw [cost_add, cost_smul, cost_smul, cost_append, cost_append, e1] at hstep
  have hwit := witness_sum hq ha haQ hQ hQa hdeg hsimple hcov o V
  rw [cost_append] at hwit
  have hsecond := sweep_two_le (o := o) hq hQa haQ hΔ hdeg hsimple hLs hflat hpair V
  have hinit := initial_le (o := o) hq hQa haQ hΔ hdeg hsimple V
  have hP1n : 0 ≤ cost q (gp G a o) B₀ V := cost_nonneg (gp_nonneg ha) _ _
  have hP2n : 0 ≤ ex q B₀ V (cost q (gp G a o) B₀) := ex_nonneg _ _ _ fun D => cost_nonneg (gp_nonneg ha) _ _
  have hU1n : 0 ≤ cost q (gm G a o) B₀ V := cost_nonneg (gm_nonneg ha) _ _
  generalize cost q (gp G a o) B₀ V = P1 at hstep hwit hsecond hinit hP1n
  generalize ex q B₀ V (cost q (gp G a o) B₀) = P2 at hstep hwit hsecond hP2n
  generalize cost q (gm G a o) B₀ V = U1 at hstep hwit hsecond hinit hU1n
  generalize ex q B₀ V (cost q (gm G a o) B₀) = U2 at hstep hsecond
  have hPtn : 0 ≤ P1 + P2 := by linarith
  have hC2 := one_le_cTwo (q := q) (Δ := Δ) (χ := χ)
  have hCW := cW_nonneg (Δ := Δ) hq
  -- all unfavourable weight
  have hUt : U1 + U2 ≤ cU q Δ χ * (P1 + P2) := by
    have h1 : U2 ≤ cTwo q Δ χ * (P1 + U1) := by linarith
    have h2 : (1 + cTwo q Δ χ) * U1 ≤ (1 + cTwo q Δ χ) * (cW q Δ * (P1 + P2)) :=
      mul_le_mul_of_nonneg_left hwit (by linarith)
    have h3 : cTwo q Δ χ * P1 ≤ cTwo q Δ χ * (P1 + P2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    unfold cU
    linarith
  -- the mass of zeros is at most `cL` times the favourable weight
  have hZ : zmass G a o V ≤ cZ q Δ χ * ((1 + cDK q Δ) * ((cW q Δ + 1) * (P1 + P2))) →
      zmass G a o V ≤ cL q Δ χ * (P1 + P2) := by
    intro h
    refine h.trans_eq ?_
    unfold cL; ring
  have hgap : 0 < 1 - (q : ℝ) ^ 2 / a := by
    rw [sub_pos, div_lt_one ha0]; exact hQa
  have hA : diamA q Δ χ = a := by unfold diamA; linarith
  have hM : diamMass q Δ χ = 1 + 2 / (1 - (q : ℝ) ^ 2 / a) := by unfold diamMass; rw [hA]
  have hz : zmass G a o V ≤ cZ q Δ χ * ∑ k : Fin B₀.length, wt2 G a o B₀[k] * ind V B₀[k] := by
    have hM1 := one_le_diamMass (Δ := Δ) (χ := χ) hq
    have hβ : (0 : ℝ) < 1 / diamMass q Δ χ := div_pos one_pos (by linarith)
    unfold cZ
    rw [hA]
    refine zeroMass_le ha hQ hQ2 hQa hdeg haQ2 V hβ hones ?_ ?_
    · exact sum_par_le (q := q) (Δ := Δ) ha hcov V _ fun u v _ => le_add_of_nonneg_right (par_nonneg ha _ _)
    · rw [sum_comm]
      have := sum_par_le (q := q) (Δ := Δ) (o := o) ha hcov V (fun u v => par G a o v u)
        (fun u v _ => le_add_of_nonneg_left (par_nonneg ha _ _))
      refine le_trans (le_of_eq (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)) this
      simp only [SimpleGraph.adj_comm]
  have hZ' : zmass G a o V ≤ cL q Δ χ * (P1 + P2) := by
    refine hZ (hz.trans (mul_le_mul_of_nonneg_left ?_ ?_))
    · have h1 : P1 + U1 ≤ (cW q Δ + 1) * (P1 + P2) := by linarith
      exact hinit.trans (mul_le_mul_of_nonneg_left h1
        (by have := cDK_nonneg (q := q) (Δ := Δ); linarith))
    · have hM1 := one_le_diamMass (Δ := Δ) (χ := χ) hq
      have : 0 ≤ 1 / diamMass q Δ χ := div_nonneg one_pos.le (by linarith)
      unfold cZ
      rw [hA]
      positivity
  have hsmall : diamEta q Δ χ / a * (U1 + U2) ≤ 1 / ((q : ℝ) ^ 2 + 1) / 2 * (P1 + P2) := by
    have hη := diamEta_pos (Δ := Δ) (χ := χ) hq
    have hcU := cU_nonneg (Δ := Δ) (χ := χ) hq
    have h1 : diamEta q Δ χ * cU q Δ χ ≤ 1 / 4 := by
      unfold diamEta
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    have h2 : diamEta q Δ χ / a * cU q Δ χ ≤ 1 / ((q : ℝ) ^ 2 + 1) / 2 := by
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ ha0 (by positivity)]
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ((q : ℝ) ^ 2 + 1) * 2 by positivity)
      linarith
    calc diamEta q Δ χ / a * (U1 + U2) ≤ diamEta q Δ χ / a * (cU q Δ χ * (P1 + P2)) :=
          mul_le_mul_of_nonneg_left hUt (div_nonneg hη.le ha0.le)
      _ = diamEta q Δ χ / a * cU q Δ χ * (P1 + P2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hPtn
  have hL := one_le_cL (Δ := Δ) (χ := χ) hq
  have hfin : 1 / ((q : ℝ) ^ 2 + 1) / (2 * cL q Δ χ) * zmass G a o V ≤
      1 / ((q : ℝ) ^ 2 + 1) / 2 * (P1 + P2) := by
    have h1 := mul_le_mul_of_nonneg_left hZ'
      (show 0 ≤ 1 / ((q : ℝ) ^ 2 + 1) / (2 * cL q Δ χ) from div_nonneg (by positivity) (by linarith))
    refine h1.trans_eq ?_
    have : cL q Δ χ ≠ 0 := by linarith
    field_simp
  unfold diamRho
  linarith

/-! ## Consensus -/

/-- **Consensus of the biased voter model in `2 t` sweeps**, from one site. -/
theorem sweep_tail {Δ χ : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {B₀ : List (Edge n)} (hB : LayeredSweep G χ B₀)
    (t : ℕ) (y : Fin n) :
    ex q (List.replicate t (B₀ ++ B₀)).flatten {y} notAbs ≤
      diamMass q Δ χ * diamA q Δ χ ^ G.diam * diamRho q Δ χ ^ t := by
  have h4 := four_le_sq hq
  obtain ⟨hQa, haQ⟩ := diamA_bounds (Δ := Δ) (χ := χ) hq
  obtain ⟨hρ0, hρ1⟩ := diamRho_bounds (Δ := Δ) (χ := χ) hq
  have hM1 := one_le_diamMass (Δ := Δ) (χ := χ) hq
  set a := diamA q Δ χ with hadef
  set M := diamMass q Δ χ with hMdef
  set ρ := diamRho q Δ χ
  have ha : (2 : ℝ) ≤ a := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hQ := degree_sub_one_le hΔ
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  -- total mass of the tree
  set m : Fin n → ℝ := fun o => ∑ x, mass G a o x with hm
  have hmM : ∀ o, m o ≤ M := fun o => by
    rw [hMdef, diamMass, ← hadef]
    exact sum_mass_le ha hQ hQ2 hQa hdeg haQ2
  have hm1 : ∀ o, 1 ≤ m o := fun o => by
    have h := inv_pow_dist_le_mass (o := o) ha hQ hQ2 hQa hdeg haQ2 hG o
    rw [SimpleGraph.dist_self, pow_zero] at h
    exact h.trans (single_le_sum (f := fun x => mass G a o x) (fun x _ => mass_nonneg ha _) (mem_univ o))
  have hm0 : ∀ o, 0 < m o := fun o => lt_of_lt_of_le one_pos (hm1 o)
  set Φ : Fin n → Finset (Fin n) → ℝ := fun o V => (m o)⁻¹ * zmass G a o V with hΦ
  have hΦ0 : ∀ o V, 0 ≤ Φ o V := fun o V => mul_nonneg (inv_nonneg.2 (hm0 o).le) (zmass_nonneg ha V)
  set Ψ : Finset (Fin n) → ℝ := fun V => if Absorbed V then 0 else univ.inf' univ_nonempty fun o => Φ o V
    with hΨ
  have hΨ0 : ∀ V, 0 ≤ Ψ V := fun V => by
    simp only [hΨ]
    split_ifs
    exacts [le_rfl, le_inf' _ _ fun o _ => hΦ0 o V]
  have hΨΦ : ∀ o V, Ψ V ≤ Φ o V := fun o V => by
    simp only [hΨ]
    split_ifs
    exacts [hΦ0 o V, inf'_le _ (mem_univ o)]
  -- one block
  have hblock : ∀ V, ex q (B₀ ++ B₀) V Ψ ≤ ρ * Ψ V := by
    intro V
    by_cases hV : Absorbed V
    · rw [ex_of_absorbed q _ hV]; simp [hΨ, hV]
    obtain ⟨o, -, ho⟩ := exists_mem_eq_inf' univ_nonempty fun o => Φ o V
    have hΨV : Ψ V = Φ o V := by simp only [hΨ, ite_eq_right hV]; exact ho
    have hsplit : zmass G a o V + ∑ x ∈ V, mass G a o x = m o := sum_compl_add_sum V _
    have hones : 1 / M ≤ ∑ x ∈ V, mass G a o x := by
      obtain ⟨u, hu⟩ : V.Nonempty := by
        rw [nonempty_iff_ne_empty]; exact fun h => hV (Or.inl h)
      have h1 : Φ o V ≤ Φ u V := ho ▸ inf'_le _ (mem_univ u)
      have h2 : 1 ≤ ∑ x ∈ V, mass G a u x := by
        have h := inv_pow_dist_le_mass (o := u) ha hQ hQ2 hQa hdeg haQ2 hG u
        rw [SimpleGraph.dist_self, pow_zero] at h
        exact h.trans (single_le_sum (f := fun x => mass G a u x) (fun x _ => mass_nonneg ha _) hu)
      have h3 : zmass G a u V + ∑ x ∈ V, mass G a u x = m u := sum_compl_add_sum V _
      have h5 : Φ u V ≤ 1 - 1 / M := by
        have e1 : Φ u V = 1 - (∑ x ∈ V, mass G a u x) / m u := by
          have h6 : zmass G a u V = m u - ∑ x ∈ V, mass G a u x := by linarith
          have := (hm0 u).ne'
          simp only [hΦ, h6]
          field_simp
        rw [e1]
        refine sub_le_sub_left ?_ 1
        exact (one_div_le_one_div_of_le (hm0 u) (hmM u)).trans (div_le_div_of_nonneg_right h2 (hm0 u).le)
      have h6 : zmass G a o V = Φ o V * m o := by
        have := (hm0 o).ne'
        simp only [hΦ]; field_simp
      have h7 : zmass G a o V ≤ (1 - 1 / M) * m o :=
        h6 ▸ mul_le_mul_of_nonneg_right (h1.trans h5) (hm0 o).le
      have h8 : 1 / M ≤ m o / M := div_le_div_of_nonneg_right (hm1 o) (by linarith)
      have e2 : (1 - 1 / M) * m o = m o - m o / M := by ring
      linarith
    refine (ex_mono _ _ _ fun D => hΨΦ o D).trans ?_
    rw [hΨV]
    simp only [hΦ]
    rw [ex_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (block_contract hq hΔ hdeg hB o V hones) (inv_nonneg.2 (hm0 o).le)
  -- non-consensus costs `Ψ`
  have hbad : ∀ V, (M * a ^ G.diam)⁻¹ * notAbs V ≤ Ψ V := by
    intro V
    by_cases hV : Absorbed V
    · simp [notAbs, hV, hΨ0 V]
    simp only [notAbs, ite_eq_right hV, mul_one, hΨ]
    refine le_inf' _ _ fun o _ => ?_
    obtain ⟨v, hv⟩ : ∃ v, v ∉ V := by
      by_contra h
      push Not at h
      exact hV (Or.inr (eq_univ_iff_forall.2 h))
    have hne : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.1 hG
    have h1 : (1 / a) ^ G.diam ≤ zmass G a o V := by
      refine le_trans (pow_le_pow_of_le_one (by positivity) ?_ (SimpleGraph.dist_le_diam hne))
        ((inv_pow_dist_le_mass (o := o) ha hQ hQ2 hQa hdeg haQ2 hG v).trans ?_)
      · rw [div_le_one ha0]; linarith
      · exact single_le_sum (f := fun x => mass G a o x) (fun x _ => mass_nonneg ha _) (by simpa using hv)
    have h2 : M⁻¹ ≤ (m o)⁻¹ := inv_anti₀ (hm0 o) (hmM o)
    rw [mul_inv, ← inv_pow, ← one_div a]
    exact mul_le_mul h2 h1 (pow_nonneg (by positivity) _) (inv_nonneg.2 (hm0 o).le)
  -- iterate
  have hkernel : ∀ t, voterKernelL q (List.replicate t (B₀ ++ B₀)).flatten =
      voterKernelL q (B₀ ++ B₀) ^ t := by
    intro t
    induction t with
    | zero => simp [voterKernelL]
    | succ t ih =>
      rw [List.replicate_succ, List.flatten_cons, pow_succ', ← ih]
      unfold voterKernelL
      rw [List.map_append, List.prod_append]
  have hKnn : ∀ V D, 0 ≤ voterKernelL q (B₀ ++ B₀) V D := by
    intro V D
    have h := ex_eq_sum_kernel q (B₀ ++ B₀) V (fun E => if E = D then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    rw [← h]
    exact ex_nonneg _ _ _ fun E => by split_ifs <;> norm_num
  have htail := lyapunov_tail (voterKernelL q (B₀ ++ B₀)) hKnn Ψ notAbs (β := (M * a ^ G.diam)⁻¹) hρ0
    (fun V => (ex_eq_sum_kernel q _ V Ψ) ▸ hblock V) hbad t {y}
  rw [← hkernel, ← ex_eq_sum_kernel] at htail
  have hΨ1 : Ψ {y} ≤ 1 := by
    refine (hΨΦ y _).trans ?_
    have h1 : zmass G a y {y} ≤ m y :=
      sum_le_univ_sum_of_nonneg fun x => mass_nonneg ha x
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hm0 y).le)
    rwa [inv_mul_cancel₀ (hm0 y).ne'] at this
  have hpos : 0 < M * a ^ G.diam := mul_pos (by linarith) (pow_pos ha0 _)
  have h := htail.trans (mul_le_of_le_one_right (pow_nonneg hρ0 t) hΨ1)
  rwa [inv_mul_eq_div, div_le_iff₀ hpos, mul_comm (ρ ^ t)] at h

/-- The constant of the depth. -/
def diamC (q Δ χ : ℕ) : ℝ :=
  2 * (Real.log ((q : ℝ) ^ 2 + 1) + Real.log (diamMass q Δ χ) / Real.log 2 + 1) / (1 - diamRho q Δ χ) +
    1 / Real.log 2 + 18

/-- The voter model started from one site, after `R` sweeps. -/
theorem alpha_le {Δ χ R : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {B₀ : List (Edge n)} (hB : LayeredSweep G χ B₀)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR : diamC q Δ χ * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ≤ R)
    (y : Fin n) : ex q (List.replicate R B₀).flatten {y} notAbs ≤ ε / n := by
  have h4 := four_le_sq hq
  obtain ⟨hQa, haQ⟩ := diamA_bounds (Δ := Δ) (χ := χ) hq
  obtain ⟨hρ0, hρ1⟩ := diamRho_bounds (Δ := Δ) (χ := χ) hq
  have hM1 := one_le_diamMass (Δ := Δ) (χ := χ) hq
  set t := R / 2 with ht
  have hsplit : (List.replicate R B₀).flatten =
      (List.replicate t (B₀ ++ B₀)).flatten ++ (List.replicate (R % 2) B₀).flatten := by
    have e1 : ∀ t, (List.replicate t (B₀ ++ B₀)).flatten = (List.replicate (2 * t) B₀).flatten := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, List.replicate_succ]
        simp
    rw [e1, ← List.flatten_append, List.replicate_append_replicate, ht, Nat.div_add_mod]
  have hmono : ex q (List.replicate R B₀).flatten {y} notAbs ≤
      ex q (List.replicate t (B₀ ++ B₀)).flatten {y} notAbs := by
    rw [hsplit, ex_append]
    refine ex_mono _ _ _ fun D => ?_
    by_cases hD : Absorbed D
    · rw [ex_of_absorbed q _ hD]
    · exact ex_le_of_le _ _ _ fun E => by
        simp only [notAbs, ite_eq_right hD]; split_ifs <;> norm_num
  refine hmono.trans ((sweep_tail hq hΔ hn hG hdeg hB t y).trans ?_)
  set a := diamA q Δ χ with hadef
  set M := diamMass q Δ χ with hMdef
  set ρ := diamRho q Δ χ with hρdef
  set D := G.diam with hD
  set L := Real.log ((n : ℝ) / ε) with hL
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hnε
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL2
  have hgap : 0 < 1 - ρ := by linarith
  have ha0 : 0 < a := by linarith
  have hla : Real.log a ≤ Real.log ((q : ℝ) ^ 2 + 1) := Real.log_le_log ha0 haQ
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM1
  set c1 := Real.log ((q : ℝ) ^ 2 + 1) with hc1
  set c2 := Real.log M / Real.log 2 with hc2
  have hc10 : 0 ≤ c1 := hla0.trans hla
  have hc20 : 0 ≤ c2 := div_nonneg hlM hlog2.le
  have hML : Real.log M ≤ c2 * L := by
    have e1 : c2 * Real.log 2 = Real.log M := by
      rw [hc2]; field_simp
    exact e1 ▸ mul_le_mul_of_nonneg_left hL2 hc20
  have h1L : 1 ≤ 1 / Real.log 2 * L := by
    rw [one_div_mul_eq_div, le_div_iff₀ hlog2]; linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hRt : (R : ℝ) ≤ 2 * t + 1 := by
    have : R ≤ 2 * t + 1 := by omega
    exact_mod_cast this
  have hkey : D * Real.log a + Real.log M + L ≤ (1 - ρ) * t := by
    have h1 : 2 * (c1 + c2 + 1) / (1 - ρ) * (D + L) + 1 / Real.log 2 * L ≤ R := by
      refine le_trans ?_ hR
      unfold diamC
      rw [← hMdef, ← hρdef, ← hc1, ← hc2, add_mul, add_mul]
      have h2 : 1 / Real.log 2 * L ≤ 1 / Real.log 2 * (D + L) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg one_pos.le hlog2.le)
      linarith
    have h2 : 2 * (c1 + c2 + 1) / (1 - ρ) * (D + L) ≤ 2 * t := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hgap] at h2
    have h3 : (D : ℝ) * Real.log a ≤ D * c1 := mul_le_mul_of_nonneg_left hla hD0
    have h5 := mul_nonneg hD0 (show 0 ≤ c2 + 1 by linarith)
    have h6 := mul_nonneg hL0.le hc10
    linarith
  have hρt : ρ ^ t ≤ Real.exp (-((1 - ρ) * t)) := by
    have h : ρ ≤ Real.exp (-(1 - ρ)) := by
      have := Real.add_one_le_exp (-(1 - ρ))
      linarith
    refine (pow_le_pow_left₀ hρ0 h t).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hMa : M * a ^ D = Real.exp (Real.log M + D * Real.log a) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log ha0]
  have hεn : ε / n = Real.exp (-L) := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  calc M * a ^ D * ρ ^ t ≤ M * a ^ D * Real.exp (-((1 - ρ) * t)) :=
        mul_le_mul_of_nonneg_left hρt (mul_nonneg (by linarith) (pow_nonneg ha0.le _))
    _ = Real.exp (Real.log M + D * Real.log a + -((1 - ρ) * t)) := by
        rw [hMa, ← Real.exp_add]
    _ ≤ ε / n := by
        rw [hεn]; exact Real.exp_le_exp.2 (by linarith)

theorem diamC_bound (hq : 2 ≤ q) (Δ χ : ℕ) : 18 ≤ diamC q Δ χ := by
  have h4 := four_le_sq hq
  have hρ := (diamRho_bounds (Δ := Δ) (χ := χ) hq).2
  have hM := one_le_diamMass (Δ := Δ) (χ := χ) hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ Real.log ((q : ℝ) ^ 2 + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (diamMass q Δ χ) / Real.log 2 := div_nonneg (Real.log_nonneg hM) hlog2.le
  have h3 : 0 ≤ 2 * (Real.log ((q : ℝ) ^ 2 + 1) + Real.log (diamMass q Δ χ) / Real.log 2 + 1) /
      (1 - diamRho q Δ χ) := div_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ 1 / Real.log 2 := div_nonneg one_pos.le hlog2.le
  unfold diamC
  linarith

end StrongKDesign.Diam

namespace StrongKDesign

open StrongDesign StrongDesign.Coins Diam

/-- **Strong `2`-designs from repetitions of one sweep, in depth `O (D + log (n / ε))`.** -/
theorem diameterSweeps : DiameterSweeps := by
  intro q Δ χ hq hΔ
  have hC := diamC_bound hq Δ χ
  refine ⟨diamC q Δ χ, by linarith, ?_⟩
  intro n G _ B₀ hn hG hdeg hB ε hε hε1 R M S hS hR
  have : NeZero q := ⟨by omega⟩
  have hlist : List.ofFn S = (List.replicate R B₀).flatten := by
    obtain ⟨Bw, hBw, h⟩ := hS
    have : Bw = fun _ => B₀ := funext hBw
    rw [h, this, List.ofFn_const]
  -- the reversed sweep is a sweep
  have hB' : LayeredSweep G χ B₀.reverse := hB.reverse
  have hrev : List.ofFn (rev S) = (List.replicate R B₀.reverse).flatten := by
    have h : List.ofFn (rev S) = (List.ofFn S).reverse := Grid.ofFn_rev S
    rw [h, hlist, List.reverse_flatten, List.map_replicate, List.reverse_replicate]
  have hL : 0 ≤ Real.log ((n : ℝ) / ε) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hε]; linarith
  -- windows
  have hwindow : IsWindow B₀ := by
    refine hG.mono fun x y hxy => ?_
    unfold gateGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    obtain ⟨e, he, hes⟩ := List.mem_map.1 (hB.2.1 x y hxy)
    exact ⟨⟨e, he, hes.symm⟩, hxy.ne⟩
  have hW : HasWindows S R IsWindow := by
    refine ⟨fun _ => [], fun _ => B₀, fun _ => hwindow, ?_⟩
    simp [hlist, List.ofFn_const]
  have hcount : sameTypeCount n q ε ≤ R := by
    refine (sameTypeCount_le n q ε (by omega) hq hε hε1).trans (le_trans ?_ hR)
    have e1 : Real.log ((n : ℝ) / ε) = Real.log n + Real.log (1 / ε) := by
      have : (n : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [Real.log_div this hε.ne', one_div, Real.log_inv]; ring
    rw [← e1]
    exact mul_le_mul hC (le_add_of_nonneg_left (Nat.cast_nonneg _)) hL (by linarith)
  have hR1 : 1 ≤ R := by
    have h1 : 0 < Real.log ((n : ℝ) / ε) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      refine Real.log_pos ?_
      rw [lt_div_iff₀ hε]; linarith
    have : (0 : ℝ) < R := lt_of_lt_of_le (mul_pos (by linarith)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) h1)) hR
    exact_mod_cast this
  have hT := Grid.everyTouched_of hn S hR1 hW
  have htau : tau (q := q) S ≤ ε := by
    refine tau_le_of_alphaAt hq hn S hT ε fun y => ?_
    rw [Coins.alphaAt_eq_alphaFrom, alphaFrom_eq_ex, hlist]
    exact alpha_le hq hΔ hn hG hdeg hB hε hε1 hR y
  have htau' : tau (q := q) (rev S) ≤ ε := by
    have hT' : EveryTouched (rev S) := fun k => by
      obtain ⟨i, hi⟩ := hT k
      exact ⟨Fin.rev i, by simpa [rev] using hi⟩
    refine tau_le_of_alphaAt hq hn (rev S) hT' ε fun y => ?_
    rw [Coins.alphaAt_eq_alphaFrom, alphaFrom_eq_ex, hrev]
    exact alpha_le hq hΔ hn hG hdeg hB' hε hε1 hR y
  have hmeas : MeasErrLe (q := q) S ε := by
    refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
    by_cases hfw : Q₁.forward = Q₂.forward
    · exact sameTypeWindows n q M R S ε hn hq hε hε1 hW hcount Q₁ Q₂ hfw α x
    · exact mixed_le hq S hT ε htau htau' Q₁ Q₂ hfw α x
  exact ⟨sErrLe_two_of_measErrLe hmeas, mErrLe_of_measErrLe hmeas⟩

end StrongKDesign

end
