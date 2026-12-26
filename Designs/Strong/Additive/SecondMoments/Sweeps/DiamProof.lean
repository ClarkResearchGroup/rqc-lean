import Designs.Strong.Additive.SecondMoments.Sweeps.DiamSweep
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.MeasurableError.Proof
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Model.TwoCopies

/-!
# Two-copy count from the diameter for sweeps with every edge once

Consensus of the biased voter model behind `DiameterSweeps` (`DiamStatement.lean`). The circuit is a sequence of sweeps
`β 0, β 1, …`; each fires every edge of `G` once, in its own order (`FiresOnce`).

One sweep lowers the mass of zeros by a multiple of its favourable weight and raises it by a small multiple of its
unfavourable weight. The unfavourable weight of one sweep is at most a constant times the favourable weight of that
sweep and the next two (`witness_sum`). The potential `aheadMass` is the mass of zeros minus a multiple of the
favourable weight expected in the next two sweeps; it contracts in every sweep.

## Main results

* `look_ahead`: the favourable weight expected in the next two sweeps is at most a constant times the mass of zeros.
* `sweep_contract`: one sweep contracts `aheadMass` in expectation, unless almost all of it is lost.
* `sweep_tail`: from one site, `t` sweeps fail to reach consensus with probability at most `2 · diamMass · a^D ρ^t`.
* `alpha_le`: from one site, consensus fails with probability at most `ε / n` after enough sweeps;
  `diameterSweeps : DiameterSweeps` follows in `DiamUnified.lean`.
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

open StrongDesign StrongDesign.Coins

variable {n q : ℕ}

/-! ## Constants, depending on `q` and `Δ` only -/

/-- `(1 - p) ^ (18 Δ + 2)`, the probability of a witness. -/
def rho0 (q Δ : ℕ) : ℝ := (1 - coefP q) ^ (2 * (9 * Δ) + 2)

/-- Unfavourable weight of a sweep over favourable weight of that sweep and the next two. -/
def cW (q Δ : ℕ) : ℝ := Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ * (2 * Δ : ℕ)

/-- Ratio of neighbouring gate weights times the number of neighbours. -/
def cDK (q Δ : ℕ) : ℝ := (2 * Δ : ℕ) * ((q : ℝ) ^ 2 + 2)

/-- The slack `η` of the branching factor `a = q² + η`. -/
def diamEta (q Δ : ℕ) : ℝ := 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) * (1 / (cW q Δ + 1))

/-- The branching factor. -/
def diamA (q Δ : ℕ) : ℝ := (q : ℝ) ^ 2 + diamEta q Δ

/-- Bound on the total mass of the tree. -/
def diamMass (q Δ : ℕ) : ℝ := 1 + 2 / (1 - (q : ℝ) ^ 2 / diamA q Δ)

/-- Mass of zeros over weight of the disagreeing tree edges, if the ones have mass at least `1 / (2 diamMass)`. -/
def cZ (q Δ : ℕ) : ℝ :=
  1 / (1 - (q : ℝ) ^ 2 / diamA q Δ) +
    (1 + 2 / (1 - (q : ℝ) ^ 2 / diamA q Δ)) / ((1 - (q : ℝ) ^ 2 / diamA q Δ) * (1 / (2 * diamMass q Δ)))

/-- Mass of zeros over expected favourable weight of three sweeps. -/
def cL (q Δ : ℕ) : ℝ := cZ q Δ * ((1 + cDK q Δ) * (cW q Δ + 1)) + 2 * diamMass q Δ

/-- Contraction per sweep. -/
def diamRho (q Δ : ℕ) : ℝ := 1 - 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) * (1 / cL q Δ)

section Constants

variable {Δ : ℕ} (hq : 2 ≤ q)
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

theorem diamEta_pos : 0 < diamEta q Δ := by
  have := cW_nonneg (Δ := Δ) hq
  unfold diamEta; positivity

theorem diamEta_le : diamEta q Δ ≤ 1 := by
  have h1 := cW_nonneg (Δ := Δ) hq
  have h2 := four_le_sq hq
  have h3 : 1 / ((q : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h4 : 1 / (cW q Δ + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h5 := mul_le_of_le_one_right (show 0 ≤ 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) by positivity) h4
  unfold diamEta
  linarith

theorem diamA_bounds : (q : ℝ) ^ 2 < diamA q Δ ∧ diamA q Δ ≤ (q : ℝ) ^ 2 + 1 := by
  have h1 := diamEta_pos (Δ := Δ) hq
  have h2 := diamEta_le (Δ := Δ) hq
  unfold diamA; constructor <;> linarith

/-- The slack is small against the witness constant, which does not depend on it. -/
theorem slack_le : (diamA q Δ - (q : ℝ) ^ 2) / diamA q Δ * cW q Δ ≤ 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) := by
  have hW := cW_nonneg (Δ := Δ) hq
  have h4 := four_le_sq hq
  have hη := diamEta_pos (Δ := Δ) hq
  have hA := (diamA_bounds (Δ := Δ) hq).1
  have e : diamA q Δ - (q : ℝ) ^ 2 = diamEta q Δ := by unfold diamA; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right (div_le_self hη.le (by linarith)) hW).trans ?_
  have h2 : 0 < cW q Δ + 1 := by linarith
  have e2 : diamEta q Δ * (cW q Δ + 1) = 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) := by
    unfold diamEta
    rw [mul_assoc, one_div_mul_cancel h2.ne', mul_one]
  rw [← e2]
  exact mul_le_mul_of_nonneg_left (by linarith) hη.le

theorem gap_pos : 0 < 1 - (q : ℝ) ^ 2 / diamA q Δ := by
  have h := (diamA_bounds (Δ := Δ) hq).1
  have h4 := four_le_sq hq
  rw [sub_pos, div_lt_one (by linarith)]
  exact h

theorem one_le_diamMass : 1 ≤ diamMass q Δ := by
  have := gap_pos (Δ := Δ) hq
  unfold diamMass
  exact le_add_of_nonneg_right (by positivity)

theorem cZ_nonneg : 0 ≤ cZ q Δ := by
  have hg := gap_pos (Δ := Δ) hq
  have hM : 0 < diamMass q Δ := lt_of_lt_of_le one_pos (one_le_diamMass hq)
  unfold cZ
  positivity

theorem one_le_cL : 1 ≤ cL q Δ := by
  have hM := one_le_diamMass (Δ := Δ) hq
  have h := mul_nonneg (cZ_nonneg (Δ := Δ) hq) (mul_nonneg
    (show 0 ≤ 1 + cDK q Δ by linarith [cDK_nonneg (q := q) (Δ := Δ)])
    (show 0 ≤ cW q Δ + 1 by linarith [cW_nonneg (Δ := Δ) hq]))
  unfold cL
  linarith

theorem diamRho_bounds : 0 ≤ diamRho q Δ ∧ diamRho q Δ < 1 := by
  have h4 := four_le_sq hq
  have hL := one_le_cL (Δ := Δ) hq
  have key : ∀ c l : ℝ, 0 < c → c ≤ 1 → 0 < l → l ≤ 1 → 0 ≤ 1 - 1 / 20 * c * l ∧ 1 - 1 / 20 * c * l < 1 := by
    intro c l h1 h2 h3 h4
    have h5 := mul_pos h1 h3
    have h6 := mul_le_of_le_one_right h1.le h4
    constructor <;> linarith
  unfold diamRho
  exact key _ _ (div_pos one_pos (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    (div_pos one_pos (by linarith)) ((div_le_one (by linarith)).2 hL)

end Constants

/-! ## A sweep as a sum over positions -/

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

theorem ex_near (h : Edge n) (B₀ l : List (Edge n)) (k : Fin B₀.length) (V : Finset (Fin n)) :
    ex q l V (fun D => near h D B₀[k]) = if Touch B₀[k] h then ex q l V (fun D => ind D B₀[k]) else 0 := by
  unfold near
  split_ifs
  · rfl
  · exact ex_const _ _ _ _

/-! ## Weights and drift -/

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

theorem _root_.StrongKDesign.FiresOnce.simple {G : SimpleGraph (Fin n)} {B : List (Edge n)} (h : FiresOnce G B) :
    Simple G B := ⟨h.1, h.2.2⟩

/-- **The unfavourable weight of a sweep is paid for by the favourable weight of this sweep and the next two.** -/
theorem witness_sum {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {Δ : ℕ} {a : ℝ} (hq : 2 ≤ q) (ha : 2 ≤ a)
    (haQ : a ≤ (q : ℝ) ^ 2 + 1) (hQ : (Δ : ℝ) - 1 ≤ (q : ℝ) ^ 2) (hQa : (q : ℝ) ^ 2 < a)
    (hdeg : ∀ v, G.degree v ≤ Δ) {B₁ B₂ B₃ : List (Edge n)} (h₁ : FiresOnce G B₁) (h₂ : FiresOnce G B₂)
    (h₃ : FiresOnce G B₃) (o : Fin n) (V : Finset (Fin n)) :
    cost q (gm G a o) B₁ V ≤ cW q Δ * cost q (gp G a o) (B₁ ++ (B₂ ++ B₃)) V := by
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith [four_le_sq hq]
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  have hr := rho0_pos (Δ := Δ) hq
  have hone : ∀ j : Fin B₁.length, ex q (B₁.take j) V (fun D => gm G a o D B₁[j]) ≤
      Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ * cost q (gpn G a o B₁[j]) (B₁ ++ (B₂ ++ B₃)) V := by
    intro j
    have hj : (j : ℕ) < B₁.length := j.2
    have hadj : G.Adj (B₁[j]).1.1 (B₁[j]).1.2 := h₁.1 _ (List.getElem_mem _)
    have hdrop : B₁.drop j = B₁[j] :: B₁.drop (j + 1) := List.drop_eq_getElem_cons hj
    generalize B₁[j] = e at hadj hdrop ⊢
    have hm : ∀ T : Finset (Fin n), T.card ≤ 3 → meets T (B₁.drop (j + 1) ++ B₂ ++ B₃) ≤ 9 * Δ := by
      intro T hT
      have a1 := (meets_mono T (List.drop_sublist (j + 1) B₁)).trans (meets_le hdeg h₁.simple T)
      have a2 := meets_le hdeg h₂.simple T
      have a3 := meets_le hdeg h₃.simple T
      have a4 := Nat.mul_le_mul_right Δ hT
      rw [meets_append, meets_append]
      generalize T.card * Δ = w at a1 a2 a3 a4
      omega
    have hl : e :: (B₁.drop (j + 1) ++ B₂ ++ B₃) = B₁.drop j ++ (B₂ ++ B₃) := by rw [hdrop]; simp
    have hb : ∀ D, gm G a o D e ≤ Δ * ((q : ℝ) ^ 2 + 1) / rho0 q Δ *
        cost q (gpn G a o e) (B₁.drop j ++ (B₂ ++ B₃)) D := by
      intro D
      have h := bran_le_cost (o := o) ha hQ hQ2 hQa hdeg haQ2 hq hadj hm
        (fun u v huv => by rw [List.map_append]; exact List.mem_append_right _ (h₂.2.1 u v huv)) h₃.2.1 D
      rw [hl] at h
      have hC := cost_nonneg (q := q) (gpn_nonneg (G := G) (o := o) ha e) (B₁.drop j ++ (B₂ ++ B₃)) D
      rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left haQ (Nat.cast_nonneg _)) hC)
    refine (ex_mono _ _ _ hb).trans ?_
    rw [ex_smul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hr.le)
    have h2 := cost_append (q := q) (gpn G a o e) (B₁.take j) (B₁.drop j ++ (B₂ ++ B₃)) V
    rw [← List.append_assoc (B₁.take j), List.take_append_drop] at h2
    rw [h2]
    exact le_add_of_nonneg_left (cost_nonneg (gpn_nonneg ha e) _ _)
  have hsum : ∑ j : Fin B₁.length, cost q (gpn G a o B₁[j]) (B₁ ++ (B₂ ++ B₃)) V ≤
      (2 * Δ : ℕ) * cost q (gp G a o) (B₁ ++ (B₂ ++ B₃)) V := by
    rw [← cost_sum, ← cost_smul]
    refine cost_mono (fun D h _ => ?_) V
    unfold gpn
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (gp_nonneg ha _ _)
    exact_mod_cast card_touch_le hdeg h₁.simple h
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
theorem cost_weight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n)
    (B : List (Edge n)) (V : Finset (Fin n)) :
    cost q (gp G a o) B V + cost q (gm G a o) B V =
      ∑ k : Fin B.length, wt2 G a o B[k] * ex q (B.take k) V (fun D => ind D B[k]) := by
  have h : (fun D e => gp G a o D e + gm G a o D e) = fun D e => wt2 G a o e * ind D e := by
    funext D e; exact gp_add_gm D e
  rw [← cost_add, h, cost_eq_sum]
  exact sum_congr rfl fun k _ => ex_smul _ _ _ _ _

/-- The favourable weight of a sweep is bounded by a number that does not depend on the sweep. -/
theorem cost_gp_le {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℝ} {o : Fin n} (ha : 2 ≤ a)
    {B : List (Edge n)} (hB : Simple G B) (V : Finset (Fin n)) :
    cost q (gp G a o) B V ≤ ∑ e : Edge n, wt2 G a o e := by
  have h1 := cost_weight (q := q) G a o B V
  have h2 := cost_nonneg (q := q) (gm_nonneg (G := G) (o := o) ha) B V
  have h3 : ∑ k : Fin B.length, wt2 G a o B[k] * ex q (B.take k) V (fun D => ind D B[k]) ≤
      ∑ k : Fin B.length, wt2 G a o B[k] := sum_le_sum fun k _ =>
    mul_le_of_le_one_right (wt2_nonneg ha _) (ex_le_of_le _ _ _ fun D => ind_le_one _ _)
  have hnd : B.Nodup := List.Nodup.of_map _ hB.2
  have hinj : ∀ i j : Fin B.length, B[i] = B[j] → i = j := fun i j hij => by
    have h : B[(i : ℕ)] = B[(j : ℕ)] := hij
    exact Fin.ext (hnd.getElem_inj_iff.1 h)
  have h4 : ∑ k : Fin B.length, wt2 G a o B[k] ≤ ∑ e : Edge n, wt2 G a o e :=
    calc ∑ k : Fin B.length, wt2 G a o B[k]
        = ∑ e ∈ univ.image (fun k : Fin B.length => B[k]), wt2 G a o e :=
          (sum_image fun i _ j _ h => hinj i j h).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun e => wt2_nonneg ha e
  linarith

section Sweeps

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℝ} {o : Fin n} {Δ : ℕ} (hq : 2 ≤ q)
  (hQa : (q : ℝ) ^ 2 < a) (haQ : a ≤ (q : ℝ) ^ 2 + 1) (hΔ : Δ ≤ q ^ 2 + 1) (hdeg : ∀ v, G.degree v ≤ Δ)
  {B₀ : List (Edge n)} (hs : Simple G B₀)

include hq hQa haQ hΔ hdeg hs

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

/-! ## The mass of zeros, corrected by the next two sweeps -/

/-- Mass of zeros minus a multiple of the favourable weight expected in the next two sweeps `B₁` and `B₂`. -/
def aheadMass (q : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) (o : Fin n) (B₁ B₂ : List (Edge n))
    (V : Finset (Fin n)) : ℝ :=
  zmass G a o V - 1 / ((q : ℝ) ^ 2 + 1) *
    (1 / 5 * cost q (gp G a o) B₁ V + 1 / 10 * ex q B₁ V (cost q (gp G a o) B₂))

theorem cost_three (f : Finset (Fin n) → Edge n → ℝ) (B₁ B₂ B₃ : List (Edge n)) (V : Finset (Fin n)) :
    cost q f (B₁ ++ (B₂ ++ B₃)) V =
      cost q f B₁ V + (ex q B₁ V (cost q f B₂) + ex q B₁ V (fun D => ex q B₂ D (cost q f B₃))) := by
  have h : ex q B₁ V (cost q f (B₂ ++ B₃)) =
      ex q B₁ V (cost q f B₂) + ex q B₁ V (fun D => ex q B₂ D (cost q f B₃)) :=
    (ex_congr q B₁ V fun D => cost_append f B₂ B₃ D).trans (ex_add q B₁ V _ _)
  rw [cost_append, h]

section Ahead

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℝ} {o : Fin n} {Δ : ℕ} (hq : 2 ≤ q)
  (hQa : (q : ℝ) ^ 2 < a) (haQ : a ≤ (q : ℝ) ^ 2 + 1) (hΔ : Δ ≤ q ^ 2 + 1) (hdeg : ∀ v, G.degree v ≤ Δ)
  (hslack : (a - (q : ℝ) ^ 2) / a * cW q Δ ≤ 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)))

include hq hQa haQ hΔ hdeg hslack

/-- **Drift of one sweep.** The favourable weight of three sweeps absorbs the unfavourable weight of the first. -/
theorem sweep_drift {B₁ B₂ B₃ : List (Edge n)} (h₁ : FiresOnce G B₁) (h₂ : FiresOnce G B₂) (h₃ : FiresOnce G B₃)
    (V : Finset (Fin n)) :
    ex q B₁ V (zmass G a o) ≤ zmass G a o V - 1 / ((q : ℝ) ^ 2 + 1) *
      (cost q (gp G a o) B₁ V - 1 / 20 * cost q (gp G a o) (B₁ ++ (B₂ ++ B₃)) V) := by
  have h4 := four_le_sq hq
  have ha : (2 : ℝ) ≤ a := by linarith
  have hstep := ex_zmass_le (o := o) hq hQa haQ hΔ hdeg h₁.1 V
  rw [cost_add, cost_smul, cost_smul] at hstep
  have hwit := witness_sum hq ha haQ (degree_sub_one_le hΔ) hQa hdeg h₁ h₂ h₃ o V
  have hσ : 0 ≤ (a - (q : ℝ) ^ 2) / a := div_nonneg (by linarith) (by linarith)
  have hF := cost_nonneg (q := q) (gp_nonneg (G := G) (o := o) ha) (B₁ ++ (B₂ ++ B₃)) V
  have h1 := mul_le_mul_of_nonneg_left hwit hσ
  have h2 := mul_le_mul_of_nonneg_right hslack hF
  generalize 1 / ((q : ℝ) ^ 2 + 1) = c at hstep h2 ⊢
  generalize (a - (q : ℝ) ^ 2) / a = σ at hstep h1 h2
  rw [← mul_assoc] at h1
  linarith

/-- **Looking ahead.** The favourable weight expected in the next two sweeps is at most a constant times the mass of
zeros. With an error term `T / 2^J` this follows by induction on `J`, from the bound for the sequence that starts one
sweep later. -/
theorem look_ahead {β : ℕ → List (Edge n)} (hβ : ∀ i, FiresOnce G (β i)) (V : Finset (Fin n)) :
    1 / ((q : ℝ) ^ 2 + 1) *
      (1 / 2 * cost q (gp G a o) (β 0) V + 1 / 5 * ex q (β 0) V (cost q (gp G a o) (β 1))) ≤ zmass G a o V := by
  have h4 := four_le_sq hq
  have ha : (2 : ℝ) ≤ a := by linarith
  have hdrift := fun (γ : ℕ → List (Edge n)) (hγ : ∀ i, FiresOnce G (γ i)) =>
    sweep_drift (o := o) hq hQa haQ hΔ hdeg hslack (hγ 0) (hγ 1) (hγ 2)
  have hc0 : 0 ≤ 1 / ((q : ℝ) ^ 2 + 1) := by positivity
  have hc1 : 1 / ((q : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  generalize 1 / ((q : ℝ) ^ 2 + 1) = c at hdrift hc0 hc1 ⊢
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℝ, (∀ B, FiresOnce G B → ∀ D, cost q (gp G a o) B D ≤ T) ∧ 0 ≤ T :=
    ⟨∑ e : Edge n, wt2 G a o e, fun B hB D => cost_gp_le ha hB.simple D, sum_nonneg fun e _ => wt2_nonneg ha e⟩
  have hgp : ∀ B D, 0 ≤ cost q (gp G a o) B D := fun B D => cost_nonneg (gp_nonneg ha) B D
  have key : ∀ J : ℕ, ∀ γ : ℕ → List (Edge n), (∀ i, FiresOnce G (γ i)) → ∀ V : Finset (Fin n),
      c * (1 / 2 * cost q (gp G a o) (γ 0) V + 1 / 5 * ex q (γ 0) V (cost q (gp G a o) (γ 1))) ≤
        zmass G a o V + T * (1 / 2) ^ J := by
    intro J
    induction J with
    | zero =>
      intro γ hγ V
      have h1 := hT _ (hγ 0) V
      have h2 : ex q (γ 0) V (cost q (gp G a o) (γ 1)) ≤ T := ex_le_of_le _ _ _ (hT _ (hγ 1))
      have h3 := zmass_nonneg (G := G) (o := o) ha V
      have h5 : 1 / 2 * cost q (gp G a o) (γ 0) V + 1 / 5 * ex q (γ 0) V (cost q (gp G a o) (γ 1)) ≤ T := by
        linarith
      have h6 := (mul_le_mul_of_nonneg_left h5 hc0).trans (mul_le_of_le_one_left hT0 hc1)
      rw [pow_zero, mul_one]
      linarith
    | succ J ih =>
      intro γ hγ V
      have h1 : ex q (γ 0) V (fun D => c * (1 / 2 * cost q (gp G a o) (γ 1) D +
            1 / 5 * ex q (γ 1) D (cost q (gp G a o) (γ 2)))) ≤
          ex q (γ 0) V (fun D => zmass G a o D + T * (1 / 2) ^ J) :=
        ex_mono q (γ 0) V (ih (fun i => γ (i + 1)) fun i => hγ (i + 1))
      have e1 : ex q (γ 0) V (fun D => c * (1 / 2 * cost q (gp G a o) (γ 1) D +
            1 / 5 * ex q (γ 1) D (cost q (gp G a o) (γ 2)))) =
          c * (1 / 2 * ex q (γ 0) V (cost q (gp G a o) (γ 1)) +
            1 / 5 * ex q (γ 0) V (fun D => ex q (γ 1) D (cost q (gp G a o) (γ 2)))) := by
        rw [ex_smul, ex_add, ex_smul, ex_smul]
      have e2 : ex q (γ 0) V (fun D => zmass G a o D + T * (1 / 2) ^ J) =
          ex q (γ 0) V (zmass G a o) + T * (1 / 2) ^ J := by
        rw [ex_add, ex_const]
      rw [e1, e2] at h1
      have h2 := hdrift γ hγ V
      rw [cost_three] at h2
      have h3 : 0 ≤ ex q (γ 0) V (zmass G a o) := ex_nonneg _ _ _ (zmass_nonneg ha)
      have n0 := mul_nonneg hc0 (hgp (γ 0) V)
      have n2 : 0 ≤ c * ex q (γ 0) V (fun D => ex q (γ 1) D (cost q (gp G a o) (γ 2))) :=
        mul_nonneg hc0 (ex_nonneg _ _ _ fun D => ex_nonneg _ _ _ (hgp (γ 2)))
      have e3 : T * (1 / 2 : ℝ) ^ (J + 1) = 1 / 2 * (T * (1 / 2) ^ J) := by ring
      rw [e3]
      generalize T * (1 / 2 : ℝ) ^ J = τ at h1 ⊢
      linarith
  have hlim : Filter.Tendsto (fun J : ℕ => zmass G a o V + T * (1 / 2 : ℝ) ^ J) Filter.atTop
      (nhds (zmass G a o V + T * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul T).const_add _
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim fun J => key J β hβ V

theorem aheadMass_bounds {β : ℕ → List (Edge n)} (hβ : ∀ i, FiresOnce G (β i)) (V : Finset (Fin n)) :
    1 / 2 * zmass G a o V ≤ aheadMass q G a o (β 0) (β 1) V ∧ aheadMass q G a o (β 0) (β 1) V ≤ zmass G a o V := by
  have ha : (2 : ℝ) ≤ a := by linarith [four_le_sq hq]
  have h := look_ahead (o := o) hq hQa haQ hΔ hdeg hslack hβ V
  have hc0 : 0 ≤ 1 / ((q : ℝ) ^ 2 + 1) := by positivity
  have n0 := mul_nonneg hc0 (cost_nonneg (q := q) (gp_nonneg (G := G) (o := o) ha) (β 0) V)
  have n1 := mul_nonneg hc0 (ex_nonneg q (β 0) V (cost_nonneg (q := q) (gp_nonneg (G := G) (o := o) ha) (β 1)))
  unfold aheadMass
  generalize 1 / ((q : ℝ) ^ 2 + 1) = c at h n0 n1 ⊢
  constructor <;> linarith

/-- One sweep lowers `aheadMass` by a multiple of the favourable weight of three sweeps. -/
theorem aheadMass_drift {β : ℕ → List (Edge n)} (hβ : ∀ i, FiresOnce G (β i)) (V : Finset (Fin n)) :
    ex q (β 0) V (aheadMass q G a o (β 1) (β 2)) ≤ aheadMass q G a o (β 0) (β 1) V -
      1 / 20 * (1 / ((q : ℝ) ^ 2 + 1) * cost q (gp G a o) (β 0 ++ (β 1 ++ β 2)) V) := by
  have ha : (2 : ℝ) ≤ a := by linarith [four_le_sq hq]
  have h := sweep_drift (o := o) hq hQa haQ hΔ hdeg hslack (hβ 0) (hβ 1) (hβ 2) V
  have hc0 : 0 ≤ 1 / ((q : ℝ) ^ 2 + 1) := by positivity
  have n0 := mul_nonneg hc0 (cost_nonneg (q := q) (gp_nonneg (G := G) (o := o) ha) (β 0) V)
  have e : ex q (β 0) V (zmass G a o) = ex q (β 0) V (aheadMass q G a o (β 1) (β 2)) +
      1 / ((q : ℝ) ^ 2 + 1) * (1 / 5 * ex q (β 0) V (cost q (gp G a o) (β 1)) +
        1 / 10 * ex q (β 0) V (fun D => ex q (β 1) D (cost q (gp G a o) (β 2)))) := by
    have h1 : ex q (β 0) V (zmass G a o) = ex q (β 0) V (fun D => aheadMass q G a o (β 1) (β 2) D +
        1 / ((q : ℝ) ^ 2 + 1) * (1 / 5 * cost q (gp G a o) (β 1) D +
          1 / 10 * ex q (β 1) D (cost q (gp G a o) (β 2)))) :=
      ex_congr q (β 0) V fun D => by unfold aheadMass; ring
    rw [h1, ex_add, ex_smul, ex_add, ex_smul, ex_smul]
  rw [e] at h
  rw [cost_three] at h ⊢
  have e0 : aheadMass q G a o (β 0) (β 1) V = zmass G a o V - 1 / ((q : ℝ) ^ 2 + 1) *
      (1 / 5 * cost q (gp G a o) (β 0) V + 1 / 10 * ex q (β 0) V (cost q (gp G a o) (β 1))) := rfl
  rw [e0]
  generalize 1 / ((q : ℝ) ^ 2 + 1) = c at h n0 ⊢
  linarith

end Ahead

/-- **One sweep contracts `aheadMass`**, unless it is close to the total mass of the tree. If the ones have mass at
least `1 / (2 diamMass)`, the favourable weight of three sweeps is comparable to the mass of zeros because some edges
disagree; otherwise it is large because `aheadMass` is much smaller than the mass of zeros. -/
theorem sweep_contract {Δ : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ Δ) {a : ℝ} (hadef : a = diamA q Δ) {β : ℕ → List (Edge n)}
    (hβ : ∀ i, FiresOnce G (β i)) (o : Fin n) (V : Finset (Fin n)) (hm : 1 ≤ ∑ x, mass G a o x)
    (hP : aheadMass q G a o (β 0) (β 1) V ≤ (1 - 1 / diamMass q Δ) * ∑ x, mass G a o x) :
    ex q (β 0) V (aheadMass q G a o (β 1) (β 2)) ≤ diamRho q Δ * aheadMass q G a o (β 0) (β 1) V := by
  have h4 := four_le_sq hq
  have hQa := (diamA_bounds (Δ := Δ) hq).1
  have haQ := (diamA_bounds (Δ := Δ) hq).2
  have hslack := slack_le (Δ := Δ) hq
  rw [← hadef] at hQa haQ hslack
  have ha : (2 : ℝ) ≤ a := by linarith
  have hQ := degree_sub_one_le hΔ
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) ^ 2 := by linarith
  have haQ2 : a ≤ (q : ℝ) ^ 2 + 2 := by linarith
  have hM1 := one_le_diamMass (Δ := Δ) hq
  have hM0 : 0 < diamMass q Δ := lt_of_lt_of_le one_pos hM1
  have hcov := (hβ 0).2.1
  have hPZ := (aheadMass_bounds (o := o) hq hQa haQ hΔ hdeg hslack hβ V).2
  have hdrift := aheadMass_drift (o := o) hq hQa haQ hΔ hdeg hslack hβ V
  have hinit := initial_le (o := o) hq hQa haQ hΔ hdeg (hβ 0).simple V
  have hwit := witness_sum hq ha haQ hQ hQa hdeg (hβ 0) (hβ 1) (hβ 2) o V
  have hthree := cost_three (q := q) (gp G a o) (β 0) (β 1) (β 2) V
  have n0 : 0 ≤ cost q (gp G a o) (β 0) V := cost_nonneg (gp_nonneg ha) _ _
  have n1 : 0 ≤ ex q (β 0) V (cost q (gp G a o) (β 1)) := ex_nonneg _ _ _ (cost_nonneg (gp_nonneg ha) _)
  have n2 : 0 ≤ ex q (β 0) V (fun D => ex q (β 1) D (cost q (gp G a o) (β 2))) :=
    ex_nonneg _ _ _ fun D => ex_nonneg _ _ _ (cost_nonneg (gp_nonneg ha) _)
  have hF0 : 0 ≤ cost q (gp G a o) (β 0 ++ (β 1 ++ β 2)) V := cost_nonneg (gp_nonneg ha) _ _
  have e0 : aheadMass q G a o (β 0) (β 1) V = zmass G a o V - 1 / ((q : ℝ) ^ 2 + 1) *
      (1 / 5 * cost q (gp G a o) (β 0) V + 1 / 10 * ex q (β 0) V (cost q (gp G a o) (β 1))) := rfl
  generalize cost q (gp G a o) (β 0 ++ (β 1 ++ β 2)) V = F at hdrift hwit hthree hF0
  -- the mass of zeros is at most `cL` times the favourable weight of three sweeps
  have hZ : zmass G a o V ≤ cL q Δ * F := by
    have hDK := cDK_nonneg (q := q) (Δ := Δ)
    have hW := cW_nonneg (Δ := Δ) hq
    have hcZ := cZ_nonneg (Δ := Δ) hq
    have hL : cL q Δ * F = cZ q Δ * ((1 + cDK q Δ) * ((cW q Δ + 1) * F)) + 2 * diamMass q Δ * F := by
      unfold cL; ring
    rcases le_or_gt (1 / (2 * diamMass q Δ)) (∑ x ∈ V, mass G a o x) with h | h
    · have hz : zmass G a o V ≤ cZ q Δ * ∑ k : Fin (β 0).length, wt2 G a o (β 0)[k] * ind V (β 0)[k] := by
        unfold cZ
        rw [← hadef]
        refine zeroMass_le ha hQ hQ2 hQa hdeg haQ2 V (div_pos one_pos (by linarith)) h ?_ ?_
        · exact sum_par_le (q := q) (Δ := Δ) ha hcov V _ fun u v _ => le_add_of_nonneg_right (par_nonneg ha _ _)
        · rw [sum_comm]
          have := sum_par_le (q := q) (Δ := Δ) (o := o) ha hcov V (fun u v => par G a o v u)
            (fun u v _ => le_add_of_nonneg_left (par_nonneg ha _ _))
          refine le_trans (le_of_eq (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)) this
          simp only [SimpleGraph.adj_comm]
      have h5 : cost q (gp G a o) (β 0) V + cost q (gm G a o) (β 0) V ≤ (cW q Δ + 1) * F := by linarith
      have h6 := hz.trans (mul_le_mul_of_nonneg_left
        (hinit.trans (mul_le_mul_of_nonneg_left h5 (by linarith))) hcZ)
      have h7 : 0 ≤ 2 * diamMass q Δ * F := mul_nonneg (by linarith) hF0
      linarith
    · have hsplit : zmass G a o V + ∑ x ∈ V, mass G a o x = ∑ x, mass G a o x := sum_compl_add_sum V _
      have hV0 : 0 ≤ ∑ x ∈ V, mass G a o x := sum_nonneg fun x _ => mass_nonneg ha x
      have hc1 : 1 / ((q : ℝ) ^ 2 + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have h5 : 1 / ((q : ℝ) ^ 2 + 1) *
          (1 / 5 * cost q (gp G a o) (β 0) V + 1 / 10 * ex q (β 0) V (cost q (gp G a o) (β 1))) ≤ F :=
        (mul_le_of_le_one_left (by linarith) hc1).trans (by linarith)
      have h6 : 1 / (2 * diamMass q Δ) = 1 / 2 * (1 / diamMass q Δ) := by ring
      have h7 : 1 / diamMass q Δ * diamMass q Δ = 1 := one_div_mul_cancel hM0.ne'
      have hμ : 0 < 1 / diamMass q Δ := div_pos one_pos hM0
      rw [e0] at hP
      rw [h6] at h
      generalize 1 / ((q : ℝ) ^ 2 + 1) *
        (1 / 5 * cost q (gp G a o) (β 0) V + 1 / 10 * ex q (β 0) V (cost q (gp G a o) (β 1))) = w at hP h5
      generalize 1 / diamMass q Δ = μ at hP h h7 hμ
      generalize ∑ x, mass G a o x = m at hm hP hsplit
      have h8 : 1 / 2 * (μ * m) ≤ F := by
        have h9 := mul_le_mul_of_nonneg_left hm hμ.le
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * diamMass q Δ by linarith)
      have h10 : 2 * diamMass q Δ * (1 / 2 * (μ * m)) = m := by
        calc 2 * diamMass q Δ * (1 / 2 * (μ * m)) = μ * diamMass q Δ * m := by ring
          _ = m := by rw [h7, one_mul]
      have h11 : 0 ≤ cZ q Δ * ((1 + cDK q Δ) * ((cW q Δ + 1) * F)) :=
        mul_nonneg hcZ (mul_nonneg (by linarith) (mul_nonneg (by linarith) hF0))
      linarith
  have hL1 := one_le_cL (Δ := Δ) hq
  have hr0 : 0 ≤ 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) * (1 / cL q Δ) :=
    mul_nonneg (by positivity) (div_nonneg one_pos.le (by linarith))
  have hfin : 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) * (1 / cL q Δ) * aheadMass q G a o (β 0) (β 1) V ≤
      1 / 20 * (1 / ((q : ℝ) ^ 2 + 1) * F) := by
    refine (mul_le_mul_of_nonneg_left (hPZ.trans hZ) hr0).trans_eq ?_
    have hL : 1 / cL q Δ * cL q Δ = 1 := one_div_mul_cancel (lt_of_lt_of_le one_pos hL1).ne'
    calc 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) * (1 / cL q Δ) * (cL q Δ * F)
        = 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1) * F) * (1 / cL q Δ * cL q Δ) := by ring
      _ = 1 / 20 * (1 / ((q : ℝ) ^ 2 + 1) * F) := by rw [hL, mul_one]
  have e : diamRho q Δ * aheadMass q G a o (β 0) (β 1) V = aheadMass q G a o (β 0) (β 1) V -
      1 / 20 * (1 / ((q : ℝ) ^ 2 + 1)) * (1 / cL q Δ) * aheadMass q G a o (β 0) (β 1) V := by
    unfold diamRho; ring
  rw [e]
  exact hdrift.trans (sub_le_sub_left hfin _)

/-! ## Consensus -/

/-- **Consensus of the biased voter model in `t` sweeps**, from one site. The sweeps after the first `t` do not matter;
they only enter the potential. -/
theorem sweep_tail {Δ : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {β : ℕ → List (Edge n)}
    (hβ : ∀ i, FiresOnce G (β i)) (t : ℕ) (y : Fin n) :
    ex q (List.ofFn fun i : Fin t => β i).flatten {y} notAbs ≤
      2 * diamMass q Δ * diamA q Δ ^ G.diam * diamRho q Δ ^ t := by
  have h4 := four_le_sq hq
  obtain ⟨hQa, haQ⟩ := diamA_bounds (Δ := Δ) hq
  obtain ⟨hρ0, hρ1⟩ := diamRho_bounds (Δ := Δ) hq
  have hslack := slack_le (Δ := Δ) hq
  have hM1 := one_le_diamMass (Δ := Δ) hq
  set a := diamA q Δ with hadef
  set M := diamMass q Δ with hMdef
  set ρ := diamRho q Δ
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
  have hself : ∀ o, 1 ≤ mass G a o o := fun o => by
    have h := inv_pow_dist_le_mass (o := o) ha hQ hQ2 hQa hdeg haQ2 hG o
    rwa [SimpleGraph.dist_self, pow_zero] at h
  have hm1 : ∀ o, 1 ≤ m o := fun o =>
    (hself o).trans (single_le_sum (f := fun x => mass G a o x) (fun x _ => mass_nonneg ha _) (mem_univ o))
  have hm0 : ∀ o, 0 < m o := fun o => lt_of_lt_of_le one_pos (hm1 o)
  have hb := fun (γ : ℕ → List (Edge n)) (hγ : ∀ i, FiresOnce G (γ i)) (o : Fin n) (V : Finset (Fin n)) =>
    aheadMass_bounds (o := o) hq hQa haQ hΔ hdeg hslack hγ V
  set Φ : (ℕ → List (Edge n)) → Fin n → Finset (Fin n) → ℝ :=
    fun γ o V => (m o)⁻¹ * aheadMass q G a o (γ 0) (γ 1) V with hΦ
  have hΦ0 : ∀ γ, (∀ i, FiresOnce G (γ i)) → ∀ o V, 0 ≤ Φ γ o V := fun γ hγ o V =>
    mul_nonneg (inv_nonneg.2 (hm0 o).le)
      ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (zmass_nonneg (G := G) (o := o) ha V)).trans (hb γ hγ o V).1)
  set Ψ : (ℕ → List (Edge n)) → Finset (Fin n) → ℝ := fun γ V =>
    if Absorbed V then 0 else univ.inf' univ_nonempty fun o => Φ γ o V with hΨ
  have hΨ0 : ∀ γ, (∀ i, FiresOnce G (γ i)) → ∀ V, 0 ≤ Ψ γ V := fun γ hγ V => by
    simp only [hΨ]
    split_ifs
    exacts [le_rfl, le_inf' _ _ fun o _ => hΦ0 γ hγ o V]
  have hΨΦ : ∀ γ, (∀ i, FiresOnce G (γ i)) → ∀ o V, Ψ γ V ≤ Φ γ o V := fun γ hγ o V => by
    simp only [hΨ]
    split_ifs
    exacts [hΦ0 γ hγ o V, inf'_le _ (mem_univ o)]
  -- one sweep
  have hsweep : ∀ γ, (∀ i, FiresOnce G (γ i)) → ∀ V, ex q (γ 0) V (Ψ fun i => γ (i + 1)) ≤ ρ * Ψ γ V := by
    intro γ hγ V
    by_cases hV : Absorbed V
    · rw [ex_of_absorbed q _ hV]; simp [hΨ, hV]
    obtain ⟨o, -, ho⟩ := exists_mem_eq_inf' univ_nonempty fun o => Φ γ o V
    have hΨV : Ψ γ V = Φ γ o V := by simp only [hΨ, ite_eq_right hV]; exact ho
    have hP : aheadMass q G a o (γ 0) (γ 1) V ≤ (1 - 1 / M) * m o := by
      obtain ⟨u, hu⟩ : V.Nonempty := by
        rw [nonempty_iff_ne_empty]; exact fun h => hV (Or.inl h)
      have h1 : Φ γ o V ≤ Φ γ u V := ho ▸ inf'_le _ (mem_univ u)
      have h2 : 1 ≤ ∑ x ∈ V, mass G a u x :=
        (hself u).trans (single_le_sum (f := fun x => mass G a u x) (fun x _ => mass_nonneg ha _) hu)
      have h3 : zmass G a u V + ∑ x ∈ V, mass G a u x = m u := sum_compl_add_sum V _
      have h5 : Φ γ u V ≤ 1 - 1 / M := by
        have h6 : aheadMass q G a u (γ 0) (γ 1) V ≤ m u - 1 := (hb γ hγ u V).2.trans (by linarith)
        have h7 : (m u)⁻¹ * (m u - 1) = 1 - 1 / m u := by
          rw [mul_sub, inv_mul_cancel₀ (hm0 u).ne', mul_one, one_div]
        exact ((mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 (hm0 u).le)).trans_eq h7).trans
          (sub_le_sub_left (one_div_le_one_div_of_le (hm0 u) (hmM u)) 1)
      have h6 : aheadMass q G a o (γ 0) (γ 1) V = Φ γ o V * m o := by
        have := (hm0 o).ne'
        simp only [hΦ]; field_simp
      rw [h6]
      exact mul_le_mul_of_nonneg_right (h1.trans h5) (hm0 o).le
    refine (ex_mono _ _ _ fun D => hΨΦ _ (fun i => hγ (i + 1)) o D).trans ?_
    rw [hΨV]
    simp only [hΦ]
    rw [ex_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sweep_contract hq hΔ hdeg hadef hγ o V (hm1 o) hP) (inv_nonneg.2 (hm0 o).le)
  -- non-consensus costs `Ψ`
  have hbad : ∀ γ, (∀ i, FiresOnce G (γ i)) → ∀ V, (2 * M * a ^ G.diam)⁻¹ * notAbs V ≤ Ψ γ V := by
    intro γ hγ V
    by_cases hV : Absorbed V
    · simp [notAbs, hV, hΨ0 γ hγ V]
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
    have h3 : 1 / 2 * (1 / a) ^ G.diam ≤ aheadMass q G a o (γ 0) (γ 1) V :=
      (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (hb γ hγ o V).1
    have e : (2 * M * a ^ G.diam)⁻¹ = M⁻¹ * (1 / 2 * (1 / a) ^ G.diam) := by
      rw [mul_inv, mul_inv, ← inv_pow, ← one_div a]; ring
    rw [e]
    exact mul_le_mul h2 h3 (mul_nonneg (by norm_num) (pow_nonneg (by positivity) _)) (inv_nonneg.2 (hm0 o).le)
  -- iterate
  have hiter : ∀ t : ℕ, ∀ γ : ℕ → List (Edge n), (∀ i, FiresOnce G (γ i)) → ∀ V,
      (2 * M * a ^ G.diam)⁻¹ * ex q (List.ofFn fun i : Fin t => γ i).flatten V notAbs ≤ ρ ^ t * Ψ γ V := by
    intro t
    induction t with
    | zero =>
      intro γ hγ V
      rw [List.ofFn_zero, List.flatten_nil, ex_nil, pow_zero, one_mul]
      exact hbad γ hγ V
    | succ t ih =>
      intro γ hγ V
      have e : (List.ofFn fun i : Fin (t + 1) => γ i).flatten =
          γ 0 ++ (List.ofFn fun i : Fin t => γ (i + 1)).flatten := by
        simp [List.ofFn_succ]
      rw [e, ex_append, ← ex_smul]
      refine (ex_mono _ _ _ fun D => ih (fun i => γ (i + 1)) (fun i => hγ (i + 1)) D).trans ?_
      rw [ex_smul, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsweep γ hγ V) (pow_nonneg hρ0 t)
  have hΨ1 : Ψ β {y} ≤ 1 := by
    refine (hΨΦ β hβ y _).trans ?_
    have h1 : aheadMass q G a y (β 0) (β 1) {y} ≤ m y :=
      (hb β hβ y {y}).2.trans (sum_le_univ_sum_of_nonneg fun x => mass_nonneg ha x)
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hm0 y).le)
    rwa [inv_mul_cancel₀ (hm0 y).ne'] at this
  have hpos : 0 < 2 * M * a ^ G.diam := mul_pos (by linarith) (pow_pos ha0 _)
  have h := (hiter t β hβ {y}).trans (mul_le_of_le_one_right (pow_nonneg hρ0 t) hΨ1)
  rwa [inv_mul_eq_div, div_le_iff₀ hpos, mul_comm (ρ ^ t)] at h

/-- The constant of the depth. -/
def diamC (q Δ : ℕ) : ℝ :=
  (Real.log ((q : ℝ) ^ 2 + 1) + Real.log (2 * diamMass q Δ) / Real.log 2 + 1) / (1 - diamRho q Δ) + 18

theorem diamC_bound (hq : 2 ≤ q) (Δ : ℕ) : 18 ≤ diamC q Δ := by
  have h4 := four_le_sq hq
  have hρ := (diamRho_bounds (Δ := Δ) hq).2
  have hM := one_le_diamMass (Δ := Δ) hq
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 0 ≤ Real.log ((q : ℝ) ^ 2 + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (2 * diamMass q Δ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  have h3 : 0 ≤ (Real.log ((q : ℝ) ^ 2 + 1) + Real.log (2 * diamMass q Δ) / Real.log 2 + 1) /
      (1 - diamRho q Δ) := div_nonneg (by linarith) (by linarith)
  unfold diamC
  linarith

/-- The voter model started from one site, after `R` sweeps. -/
theorem alpha_le {Δ R : ℕ} (hq : 2 ≤ q) (hΔ : Δ ≤ q ^ 2 + 1) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 2 ≤ n) (hG : G.Connected) (hdeg : ∀ v, G.degree v ≤ Δ) {Bw : Fin R → List (Edge n)}
    (hB : ∀ i, FiresOnce G (Bw i)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hR : diamC q Δ * ((G.diam : ℝ) + Real.log ((n : ℝ) / ε)) ≤ R) (y : Fin n) :
    ex q (List.ofFn Bw).flatten {y} notAbs ≤ ε / n := by
  have h4 := four_le_sq hq
  obtain ⟨hQa, haQ⟩ := diamA_bounds (Δ := Δ) hq
  obtain ⟨hρ0, hρ1⟩ := diamRho_bounds (Δ := Δ) hq
  have hM1 := one_le_diamMass (Δ := Δ) hq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnε : (2 : ℝ) ≤ n / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ Real.log ((n : ℝ) / ε) := Real.log_le_log (by norm_num) hnε
  have hD0 : (0 : ℝ) ≤ G.diam := Nat.cast_nonneg _
  -- after the last sweep the sequence is repeated
  have hR0 : 0 < R := by
    have h : (0 : ℝ) < R := lt_of_lt_of_le
      (mul_pos (by linarith [diamC_bound hq Δ]) (by linarith)) hR
    exact_mod_cast h
  have hBw : (List.ofFn fun i : Fin R => Bw ⟨(i : ℕ) % R, Nat.mod_lt i hR0⟩) = List.ofFn Bw :=
    congrArg List.ofFn (funext fun i => congrArg Bw (Fin.ext (Nat.mod_eq_of_lt i.2)))
  have htail : ex q (List.ofFn Bw).flatten {y} notAbs ≤
      2 * diamMass q Δ * diamA q Δ ^ G.diam * diamRho q Δ ^ R := by
    rw [← hBw]
    exact sweep_tail hq hΔ hn hG hdeg (β := fun i => Bw ⟨i % R, Nat.mod_lt i hR0⟩) (fun i => hB _) R y
  refine htail.trans ?_
  have hM2 : 1 ≤ 2 * diamMass q Δ := by linarith
  set a := diamA q Δ
  set M := 2 * diamMass q Δ
  set ρ := diamRho q Δ
  set D := G.diam
  set L := Real.log ((n : ℝ) / ε) with hL
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL2
  have hgap : 0 < 1 - ρ := by linarith
  have ha0 : 0 < a := by linarith
  have hla : Real.log a ≤ Real.log ((q : ℝ) ^ 2 + 1) := Real.log_le_log ha0 haQ
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  set c1 := Real.log ((q : ℝ) ^ 2 + 1)
  set c2 := Real.log M / Real.log 2 with hc2
  have hc10 : 0 ≤ c1 := hla0.trans hla
  have hc20 : 0 ≤ c2 := div_nonneg hlM hlog2.le
  have hML : Real.log M ≤ c2 * L := by
    have e1 : c2 * Real.log 2 = Real.log M := by
      rw [hc2]; field_simp
    exact e1 ▸ mul_le_mul_of_nonneg_left hL2 hc20
  have hkey : D * Real.log a + Real.log M + L ≤ (1 - ρ) * R := by
    have h1 : (c1 + c2 + 1) / (1 - ρ) * (D + L) ≤ R := by
      refine le_trans ?_ hR
      unfold diamC
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hgap] at h1
    have h3 : (D : ℝ) * Real.log a ≤ D * c1 := mul_le_mul_of_nonneg_left hla hD0
    have h5 := mul_nonneg hD0 (show 0 ≤ c2 + 1 by linarith)
    have h6 := mul_nonneg hL0.le hc10
    linarith
  have hρt : ρ ^ R ≤ Real.exp (-((1 - ρ) * R)) := by
    have h : ρ ≤ Real.exp (-(1 - ρ)) := by
      have := Real.add_one_le_exp (-(1 - ρ))
      linarith
    refine (pow_le_pow_left₀ hρ0 h R).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hMa : M * a ^ D = Real.exp (Real.log M + D * Real.log a) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log ha0]
  have hεn : ε / n = Real.exp (-L) := by
    rw [Real.exp_neg, hL, Real.exp_log (by positivity), inv_div]
  calc M * a ^ D * ρ ^ R ≤ M * a ^ D * Real.exp (-((1 - ρ) * R)) :=
        mul_le_mul_of_nonneg_left hρt (mul_nonneg (by linarith) (pow_nonneg ha0.le _))
    _ = Real.exp (Real.log M + D * Real.log a + -((1 - ρ) * R)) := by
        rw [hMa, ← Real.exp_add]
    _ ≤ ε / n := by
        rw [hεn]; exact Real.exp_le_exp.2 (by linarith)

end StrongKDesign.Diam

end
