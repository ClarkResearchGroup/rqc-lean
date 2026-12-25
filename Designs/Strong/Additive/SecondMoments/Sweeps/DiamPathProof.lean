import Designs.Strong.Additive.SecondMoments.Sweeps.DiamPathStatement
import Designs.Strong.Additive.SecondMoments.Sweeps.DiamPathWeight
import Designs.TwoCopies.VoterReduction.Coins
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.TwoCopies.MeasurableError.Proof
import Designs.TwoCopies.ConflictCounts.WindowTools
import Designs.Model.TwoCopies

/-!
# The `D^α n^{1−α}` bound

Proof of `PathPowerK2` (`DiamPathStatement.lean`). The crossings of the biased voter model are cut into groups. A group
started with smaller side `s` consists of `m = max 1 (s / 2)` crossings; during it the weights of `DiamPathWeight.lean`
are averaged over shortest paths from the current ones to the current zeros. One exponential supermartingale combines
the number of crossings incident to these paths, the change of the weighted mass, and the drift of the number of ones.

## Main results

* `ex_le_of_paths`: an exponential supermartingale bound along coin paths.
* `gate_le_one`: the supermartingale step.
* `path_lower`: along a path without consensus the exponent is at least linear in the number of windows.
* `pathPowerK2 : PathPowerK2` (in `DiamUnified.lean`).
-/

open Finset

noncomputable section

namespace StrongKDesign.Diam

open StrongDesign StrongDesign.Coins

variable {n q Δ : ℕ}

/-! ## The scalar quantities -/

/-- `h(t) = min 1 ((D / t)^α)`. -/
def hfun (D : ℕ) (α : ℝ) (t : ℕ) : ℝ := min 1 (((D : ℝ) / t) ^ α)

/-- `F(i) = ∑_{j = 1}^{i} h(min (j, n + 1 − j))`. -/
def Ffun (n D : ℕ) (α : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, hfun D α (min (j + 1) (n - j))

/-- The smaller side. -/
def sideOf (V : Finset (Fin n)) : ℕ := min V.card (n - V.card)

/-- The number of crossings of a group started at `V`. -/
def groupSize (V : Finset (Fin n)) : ℕ := max 1 (sideOf V / 2)

section Scalar

variable {D : ℕ} {α : ℝ} (hD : 1 ≤ D) (hα0 : 0 < α) (hα1 : α < 1)

theorem hfun_nonneg (t : ℕ) : 0 ≤ hfun D α t :=
  le_min zero_le_one (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

theorem hfun_le_one (t : ℕ) : hfun D α t ≤ 1 := min_le_left _ _

include hα0 in
theorem hfun_anti {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) : hfun D α t ≤ hfun D α s := by
  have h1 : (0 : ℝ) < s := by exact_mod_cast hs
  refine min_le_min le_rfl (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hα0.le)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h1 (by exact_mod_cast hst)

include hα0 hα1 in
/-- Raising the argument by a factor at most `c` lowers `h` by a factor at most `c`. -/
theorem hfun_scale {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {c : ℝ} (hc : 1 ≤ c) (h : (t : ℝ) ≤ c * s) :
    hfun D α s ≤ c * hfun D α t := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hc0 : 0 < c := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (D : ℝ) / s ≤ c * ((D : ℝ) / t) := by
    rw [mul_div_assoc', div_le_div_iff₀ hs0 ht0]
    have := mul_le_mul_of_nonneg_left h hD0
    linarith
  have h2 : ((D : ℝ) / s) ^ α ≤ c * ((D : ℝ) / t) ^ α := by
    refine (Real.rpow_le_rpow (div_nonneg hD0 hs0.le) h1 hα0.le).trans ?_
    rw [Real.mul_rpow hc0.le (div_nonneg hD0 ht0.le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg hD0 ht0.le) _)
    exact (Real.rpow_le_rpow_of_exponent_le hc hα1.le).trans_eq (Real.rpow_one c)
  unfold hfun
  rw [mul_min_of_nonneg _ _ hc0.le, mul_one]
  exact le_min ((min_le_left _ _).trans hc) ((min_le_right _ _).trans h2)

include hD hα0 hα1 in
/-- `s h(s) ≥ 1`. -/
theorem one_le_mul_hfun {s : ℕ} (hs : 1 ≤ s) : 1 ≤ (s : ℝ) * hfun D α s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (s : ℝ)⁻¹ ≤ hfun D α s := by
    refine le_min (inv_le_one_of_one_le₀ hs1) ?_
    have h2 : (s : ℝ)⁻¹ ≤ (s : ℝ)⁻¹ ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge (inv_pos.2 hs0) (inv_le_one_of_one_le₀ hs1) hα1.le
      rwa [Real.rpow_one] at this
    refine h2.trans (Real.rpow_le_rpow (inv_nonneg.2 hs0.le) ?_ hα0.le)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hD) hs0.le
  have := mul_le_mul_of_nonneg_left h1 hs0.le
  rwa [mul_inv_cancel₀ hs0.ne'] at this

/-- `D^α n^{1−α}`. -/
def sizeM (n D : ℕ) (α : ℝ) : ℝ := (D : ℝ) ^ α * (n : ℝ) ^ (1 - α)

include hD hα0 hα1 in
theorem one_le_sizeM (hn : 1 ≤ n) : 1 ≤ sizeM n D α :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast hD) hα0.le)
    (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))

omit hD hα0 in
include hα1 in
theorem mul_hfun_le_sizeM {m s : ℕ} (hs : 1 ≤ s) (hms : m ≤ s) (hsn : s ≤ n) :
    (m : ℝ) * hfun D α s ≤ sizeM n D α := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have h1 : (s : ℝ) * hfun D α s ≤ sizeM n D α := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hs0.le).trans ?_
    have e : (s : ℝ) * ((D : ℝ) / s) ^ α = (D : ℝ) ^ α * (s : ℝ) ^ (1 - α) := by
      rw [Real.div_rpow hD0 hs0.le, Real.rpow_sub hs0, Real.rpow_one]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs0.le (by exact_mod_cast hsn) (by linarith))
      (Real.rpow_nonneg hD0 _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hms) (hfun_nonneg s)).trans h1

theorem Ffun_nonneg (i : ℕ) : 0 ≤ Ffun n D α i := sum_nonneg fun _ _ => hfun_nonneg _

theorem Ffun_mono {i j : ℕ} (h : i ≤ j) : Ffun n D α i ≤ Ffun n D α j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => hfun_nonneg _

include hα0 hα1 in
theorem sum_rpow_neg_le (N : ℕ) : ∑ j ∈ range N, ((j : ℝ) + 1) ^ (-α) ≤ (N : ℝ) ^ (1 - α) / (1 - α) := by
  have h1α : 0 < 1 - α := by linarith
  induction N with
  | zero => simp [Real.zero_rpow h1α.ne']
  | succ N ih =>
    rw [sum_range_succ]
    have ht : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hB := rpow_one_add_le_one_add_mul_self (s := -(1 / ((N : ℝ) + 1))) (by
      have : 1 / ((N : ℝ) + 1) ≤ 1 := by
        rw [div_le_one ht]; have := Nat.cast_nonneg (α := ℝ) N; linarith
      linarith) h1α.le (by linarith)
    have e : 1 + -(1 / ((N : ℝ) + 1)) = N / ((N : ℝ) + 1) := by field_simp; ring
    rw [e, Real.div_rpow (Nat.cast_nonneg _) ht.le, div_le_iff₀ (Real.rpow_pos_of_pos ht _)] at hB
    have e2 : (1 + (1 - α) * -(1 / ((N : ℝ) + 1))) * ((N : ℝ) + 1) ^ (1 - α) =
        ((N : ℝ) + 1) ^ (1 - α) - (1 - α) * ((N : ℝ) + 1) ^ (-α) := by
      have e3 : ((N : ℝ) + 1) ^ (-α) = ((N : ℝ) + 1) ^ (1 - α) / ((N : ℝ) + 1) := by
        rw [show -α = 1 - α - 1 by ring, Real.rpow_sub_one ht.ne']
      rw [e3]; ring
    rw [e2] at hB
    have h2 : ((N : ℝ) + 1) ^ (-α) ≤ (((N : ℝ) + 1) ^ (1 - α) - (N : ℝ) ^ (1 - α)) / (1 - α) := by
      rw [le_div_iff₀ h1α]; linarith
    push_cast
    refine (add_le_add ih h2).trans_eq ?_
    ring

include hα0 hα1 in
theorem Ffun_le : Ffun n D α n ≤ 2 / (1 - α) * sizeM n D α := by
  have h1α : 0 < 1 - α := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hsum : ∑ j ∈ range n, hfun D α (j + 1) ≤ sizeM n D α / (1 - α) := by
    have h1 : ∀ j ∈ range n, hfun D α (j + 1) ≤ (D : ℝ) ^ α * ((j : ℝ) + 1) ^ (-α) := by
      intro j _
      refine (min_le_right _ _).trans_eq ?_
      push_cast
      rw [Real.div_rpow hD0 (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sizeM, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (sum_rpow_neg_le hα0 hα1 n) (Real.rpow_nonneg hD0 _)
  have h2 : Ffun n D α n ≤ ∑ j ∈ range n, hfun D α (j + 1) + ∑ j ∈ range n, hfun D α (n - j) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rcases min_choice (j + 1) (n - j) with h | h <;> rw [h]
    exacts [le_add_of_nonneg_right (hfun_nonneg _), le_add_of_nonneg_left (hfun_nonneg _)]
  have h3 : ∑ j ∈ range n, hfun D α (n - j) = ∑ j ∈ range n, hfun D α (j + 1) := by
    rw [← sum_range_reflect (fun j => hfun D α (j + 1)) n]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    congr 1; omega
  rw [h3] at h2
  refine h2.trans ((add_le_add hsum hsum).trans_eq ?_)
  ring

end Scalar

/-- The exponential step for the number of ones, for `h(s + 1) ≥ h(s) / 2`. -/
theorem scalar_step' {p H a b : ℝ} (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1) (hH : 0 ≤ H) (hH1 : H ≤ 1) (ha : H / 2 ≤ a)
    (hb : b ≤ H) :
    p * Real.exp (1 / 10 * (3 / 20 * H - a)) + (1 - p) * Real.exp (1 / 10 * (3 / 20 * H + b)) ≤ 1 := by
  have key : ∀ y : ℝ, |y| ≤ 1 → Real.exp y ≤ 1 + y + y ^ 2 := by
    intro y hy
    have := Real.abs_exp_sub_one_sub_id_le hy
    have := (abs_le.1 this).2
    linarith
  set x : ℝ := -(7 / 200) * H with hx
  set y : ℝ := 23 / 200 * H with hy
  have h1 : Real.exp (1 / 10 * (3 / 20 * H - a)) ≤ Real.exp x := Real.exp_le_exp.2 (by rw [hx]; linarith)
  have h2 : Real.exp (1 / 10 * (3 / 20 * H + b)) ≤ Real.exp y := Real.exp_le_exp.2 (by rw [hy]; linarith)
  have h3 : Real.exp x ≤ 1 + x + x ^ 2 := key x (abs_le.2 ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩)
  have h4 : Real.exp y ≤ 1 + y + y ^ 2 := key y (abs_le.2 ⟨by rw [hy]; linarith, by rw [hy]; linarith⟩)
  have hxy : x ≤ y := by rw [hx, hy]; linarith
  have h5 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 hxy
  have h6 : p * Real.exp x + (1 - p) * Real.exp y ≤ 4 / 5 * Real.exp x + 1 / 5 * Real.exp y := by
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ p - 4 / 5 by linarith)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p by linarith)
  have h8 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - p by linarith)
  have hH2 : H ^ 2 ≤ H := by nlinarith
  have e : 4 / 5 * (1 + x + x ^ 2) + 1 / 5 * (1 + y + y ^ 2) = 1 - H / 200 + 29 / 8000 * H ^ 2 := by
    rw [hx, hy]; ring
  linarith

/-! ## The process -/

/-- The state: the set of ones, the pairs chosen for the current group, the crossings left in it. -/
structure St (n : ℕ) where
  /-- the ones -/
  V : Finset (Fin n)
  /-- the pairs -/
  S : Finset (Fin n × Fin n)
  /-- crossings left -/
  k : ℕ

/-- A new group at `V`. -/
def fresh (V : Finset (Fin n)) : St n := ⟨V, V ×ˢ Vᶜ, groupSize V⟩

/-- The state after the gate `e` with coin `β`. -/
def nextSt (st : St n) (e : Edge n) (β : Bool) : St n :=
  if IsConflict st.V e then
    (if st.k ≤ 1 then fresh (step st.V e β) else ⟨step st.V e β, st.S, st.k - 1⟩)
  else st

theorem nextSt_V (st : St n) (e : Edge n) (β : Bool) : (nextSt st e β).V = step st.V e β := by
  unfold nextSt
  by_cases h : IsConflict st.V e
  · rw [ite_eq_left h]; split_ifs <;> rfl
  · rw [ite_eq_right h, step_of_not_conflict h]

/-- The constants of the exponent: `φ` mixes the two martingales. -/
structure Par (n : ℕ) where
  /-- diameter -/
  D : ℕ
  /-- exponent -/
  α : ℝ
  /-- mixing weight -/
  φ : ℝ
  /-- weighted mass for a pair -/
  W : Fin n × Fin n → Finset (Fin n) → ℝ
  /-- is the gate incident to the path of the pair -/
  inc : Fin n × Fin n → Edge n → Bool

/-- Average over the pairs. -/
def avg (S : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ) : ℝ := (∑ p ∈ S, f p) / S.card

/-- The first exponent: incident crossings minus the change of the frozen weighted mass. -/
def incX (P : Par n) (S : Finset (Fin n × Fin n)) (V V' : Finset (Fin n)) (e : Edge n) : ℝ :=
  Real.log (5 / 4) * avg S (fun p => if P.inc p e then 1 else 0) - (avg S (fun p => P.W p V') - avg S (fun p => P.W p V))

/-- The second exponent: the drift of the number of ones. -/
def incY (P : Par n) (V V' : Finset (Fin n)) : ℝ :=
  1 / 10 * (3 / 20 * hfun P.D P.α (sideOf V) - (Ffun n P.D P.α V'.card - Ffun n P.D P.α V.card))

/-- The increment of the exponent at a gate. -/
def inc (P : Par n) (st : St n) (e : Edge n) (β : Bool) : ℝ :=
  if IsConflict st.V e then
    P.φ * incX P st.S st.V (step st.V e β) e + (1 - P.φ) * incY P st.V (step st.V e β)
  else 0

/-- The exponent along a coin path. -/
def expo (P : Par n) : List (Edge n) → St n → (ℕ → Bool) → ℝ
  | [], _, _ => 0
  | e :: B, st, ω => inc P st e (ω 0) + expo P B (nextSt st e (ω 0)) (fun i => ω (i + 1))

/-- **Supermartingale bound.** If every gate has `E exp (increment) ≤ 1` and every coin path without consensus has
exponent at least `C`, then consensus fails with probability at most `exp (−C)`. -/
theorem ex_le_of_paths (P : Par n) (E : Edge n → Prop)
    (hgate : ∀ (st : St n) (e : Edge n), E e →
      coefP q * Real.exp (inc P st e true) + (1 - coefP q) * Real.exp (inc P st e false) ≤ 1)
    (B : List (Edge n)) (st : St n) (C : ℝ) (hB : ∀ e ∈ B, E e)
    (h : ∀ ω, ¬ Absorbed (Coins.run B st.V ω) → C ≤ expo P B st ω) :
    ex q B st.V notAbs ≤ Real.exp (-C) := by
  induction B generalizing st C with
  | nil =>
    rw [ex_nil, notAbs]
    split_ifs with hV
    · exact (Real.exp_pos _).le
    · have := h (fun _ => false) (by simpa using hV)
      exact Real.one_le_exp (by simpa [expo] using this)
  | cons e B ih =>
    have next : ∀ β, ex q B (step st.V e β) notAbs ≤ Real.exp (-C) * Real.exp (inc P st e β) := by
      intro β
      have h1 := ih (nextSt st e β) (C - inc P st e β) (fun f hf => hB f (List.mem_cons_of_mem _ hf)) (fun ω hω => by
        have := h (fun i => Nat.casesOn i β ω) (by
          rw [Coins.run_cons]
          rw [nextSt_V] at hω
          exact hω)
        change C ≤ inc P st e β + expo P B (nextSt st e β) ω at this
        linarith)
      rw [nextSt_V] at h1
      refine h1.trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [ex_cons]
    refine (add_le_add (mul_le_mul_of_nonneg_left (next true) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (next false) (one_sub_coefP_nonneg q))).trans ?_
    have := mul_le_mul_of_nonneg_left (hgate st e (hB e List.mem_cons_self)) (Real.exp_pos (-C)).le
    linarith

/-! ## One gate -/

theorem mem_step_of_edge {V : Finset (Fin n)} {e : Edge n} {y x : Fin n} (h : edgeSym e = s(y, x)) (hy : y ∈ V)
    (hx : x ∉ V) (β : Bool) (v : Fin n) : v ∈ step V e β ↔ if v = y ∨ v = x then β = true else v ∈ V := by
  have h' : (e.1.1 = y ∧ e.1.2 = x) ∨ (e.1.1 = x ∧ e.1.2 = y) := Sym2.eq_iff.1 h
  have hc : IsConflict V e := by
    unfold IsConflict
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2]; exact ⟨hy, hx⟩)
    · exact Or.inr (by rw [h1, h2]; exact ⟨hx, hy⟩)
  cases β
  · rw [step_false hc]
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [mem_erase] <;> split_ifs <;> grind
  · rw [step_true hc]
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> simp only [mem_insert] <;> split_ifs <;> grind

theorem card_insert_of_conflict {V : Finset (Fin n)} {e : Edge n} {y x : Fin n} (h : edgeSym e = s(y, x))
    (hy : y ∈ V) (hx : x ∉ V) : step V e true = insert x V ∧ step V e false = V.erase y := by
  have hmem := mem_step_of_edge h hy hx
  constructor
  · ext v; rw [hmem, mem_insert]; split_ifs <;> grind
  · ext v; rw [hmem, mem_erase]; split_ifs <;> grind

theorem conflict_split {V : Finset (Fin n)} {e : Edge n} (h : IsConflict V e) :
    ∃ y x, edgeSym e = s(y, x) ∧ y ∈ V ∧ x ∉ V := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, _, rfl, h1, h2⟩
  · exact ⟨_, _, Sym2.eq_swap, h2, h1⟩

theorem four_fifths_coefP (hq : 2 ≤ q) : 4 / 5 ≤ coefP q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold coefP
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- The drift of the number of ones at a crossing. -/
theorem gate_Y (P : Par n) (hα0 : 0 < P.α) (hα1 : P.α < 1) (hq : 2 ≤ q) {V : Finset (Fin n)} {e : Edge n}
    (hc : IsConflict V e) :
    coefP q * Real.exp (incY P V (step V e true)) + (1 - coefP q) * Real.exp (incY P V (step V e false)) ≤ 1 := by
  obtain ⟨y, x, hs, hy, hx⟩ := conflict_split hc
  obtain ⟨ht, hf⟩ := card_insert_of_conflict hs hy hx
  have h1 : (step V e true).card = V.card + 1 := by rw [ht, card_insert_of_notMem hx]
  have hpos : 0 < V.card := card_pos.2 ⟨y, hy⟩
  have h2 : (step V e false).card = V.card - 1 := by rw [hf, card_erase_of_mem hy]
  have hlt : V.card < n := by
    have := card_lt_univ_of_notMem hx
    simpa using this
  obtain ⟨i, hi⟩ : ∃ i, V.card = i + 1 := ⟨V.card - 1, by omega⟩
  set H := hfun P.D P.α (sideOf V) with hH
  have hs1 : 1 ≤ sideOf V := by unfold sideOf; omega
  have eup : Ffun n P.D P.α (i + 1 + 1) = Ffun n P.D P.α (i + 1) + hfun P.D P.α (min (i + 1 + 1) (n - (i + 1))) :=
    sum_range_succ _ _
  have edown : Ffun n P.D P.α (i + 1) = Ffun n P.D P.α i + hfun P.D P.α (min (i + 1) (n - i)) :=
    sum_range_succ _ _
  unfold incY
  rw [h1, h2, hi, Nat.add_sub_cancel, ← hH]
  have hrw : 1 / 10 * (3 / 20 * H - (Ffun n P.D P.α i - Ffun n P.D P.α (i + 1))) =
      1 / 10 * (3 / 20 * H + hfun P.D P.α (min (i + 1) (n - i))) := by
    rw [edown]; ring
  rw [hrw, eup, add_sub_cancel_left]
  refine scalar_step' (four_fifths_coefP hq) (coefP_le_one q) (hfun_nonneg _) (hfun_le_one _) ?_ ?_
  · have hm1 : 1 ≤ min (i + 1 + 1) (n - (i + 1)) := by omega
    have hm2 : min (i + 1 + 1) (n - (i + 1)) ≤ sideOf V + 1 := by unfold sideOf; omega
    have h3 := hfun_scale (D := P.D) hα0 hα1 (s := sideOf V) (t := sideOf V + 1) hs1 (by omega)
      (c := 2) one_le_two (by push_cast; have : (1 : ℝ) ≤ sideOf V := by exact_mod_cast hs1
                              linarith)
    have h4 := hfun_anti (D := P.D) hα0 hm1 hm2
    linarith
  · have hm : sideOf V ≤ min (i + 1) (n - i) := by unfold sideOf; omega
    exact hfun_anti hα0 hs1 hm

/-- **Jensen over the pairs.** -/
theorem exp_avg_le {S : Finset (Fin n × Fin n)} (hS : S.Nonempty) (f : Fin n × Fin n → ℝ) :
    Real.exp (avg S f) ≤ avg S (fun p => Real.exp (f p)) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h := convexOn_exp.map_sum_le (t := S) (w := fun _ => (S.card : ℝ)⁻¹) (p := f)
    (fun _ _ => (inv_pos.2 hc).le) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at h
  unfold avg
  rwa [div_eq_inv_mul, div_eq_inv_mul]

/-- **The supermartingale step.** `hpair` is the statement for one pair. -/
theorem gate_le_one (P : Par n) (hα0 : 0 < P.α) (hα1 : P.α < 1) (hφ0 : 0 ≤ P.φ) (hφ1 : P.φ ≤ 1) (hq : 2 ≤ q)
    (st : St n) (e : Edge n)
    (hpair : ∀ p ∈ st.S, IsConflict st.V e →
      coefP q * Real.exp (Real.log (5 / 4) * (if P.inc p e then 1 else 0) - (P.W p (step st.V e true) - P.W p st.V)) +
      (1 - coefP q) *
        Real.exp (Real.log (5 / 4) * (if P.inc p e then 1 else 0) - (P.W p (step st.V e false) - P.W p st.V)) ≤ 1) :
    coefP q * Real.exp (inc P st e true) + (1 - coefP q) * Real.exp (inc P st e false) ≤ 1 := by
  have hp0 := coefP_nonneg q
  have hp1 := one_sub_coefP_nonneg q
  by_cases hc : IsConflict st.V e
  swap
  · simp [inc, hc]
  set X : Bool → ℝ := fun β => incX P st.S st.V (step st.V e β) e with hX
  set Y : Bool → ℝ := fun β => incY P st.V (step st.V e β) with hY
  have hmix : ∀ β, Real.exp (inc P st e β) ≤ P.φ * Real.exp (X β) + (1 - P.φ) * Real.exp (Y β) := by
    intro β
    have h := convexOn_exp.2 (Set.mem_univ (X β)) (Set.mem_univ (Y β)) hφ0 (sub_nonneg.2 hφ1) (by ring)
    simp only [smul_eq_mul] at h
    rw [inc, ite_eq_left hc]
    exact h
  have hYle : coefP q * Real.exp (Y true) + (1 - coefP q) * Real.exp (Y false) ≤ 1 := gate_Y P hα0 hα1 hq hc
  have hXle : coefP q * Real.exp (X true) + (1 - coefP q) * Real.exp (X false) ≤ 1 := by
    rcases st.S.eq_empty_or_nonempty with h | hS
    · simp [hX, incX, avg, h]
    set g : Bool → Fin n × Fin n → ℝ := fun β p =>
      Real.log (5 / 4) * (if P.inc p e then 1 else 0) - (P.W p (step st.V e β) - P.W p st.V) with hg
    have hXg : ∀ β, X β = avg st.S (g β) := by
      intro β
      simp only [hX, incX, avg, hg, sum_sub_distrib, ← mul_sum]
      ring
    have h1 : ∀ β, Real.exp (X β) ≤ avg st.S (fun p => Real.exp (g β p)) := fun β => hXg β ▸ exp_avg_le hS _
    refine (add_le_add (mul_le_mul_of_nonneg_left (h1 true) hp0)
      (mul_le_mul_of_nonneg_left (h1 false) hp1)).trans ?_
    have hcard : (0 : ℝ) < st.S.card := by exact_mod_cast hS.card_pos
    unfold avg
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_one hcard, mul_sum, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum fun p hp => hpair p hp hc).trans_eq ?_
    simp
  refine (add_le_add (mul_le_mul_of_nonneg_left (hmix true) hp0)
    (mul_le_mul_of_nonneg_left (hmix false) hp1)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hXle hφ0
  have h2 := mul_le_mul_of_nonneg_left hYle (sub_nonneg.2 hφ1)
  linarith

/-! ## Segments of a coin path -/

/-- Number of crossings. -/
def crs : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → ℕ
  | [], _, _ => 0
  | e :: B, V, ω => (if IsConflict V e then 1 else 0) + crs B (step V e (ω 0)) (fun i => ω (i + 1))

/-- Number of incident crossings, averaged over the pairs. -/
def Rsum (P : Par n) (S : Finset (Fin n × Fin n)) : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → ℝ
  | [], _, _ => 0
  | e :: B, V, ω => (if IsConflict V e then avg S (fun p => if P.inc p e then 1 else 0) else 0) +
      Rsum P S B (step V e (ω 0)) (fun i => ω (i + 1))

/-- Sum of `h(smaller side)` over the crossings. -/
def Hsum (P : Par n) : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → ℝ
  | [], _, _ => 0
  | e :: B, V, ω => (if IsConflict V e then hfun P.D P.α (sideOf V) else 0) +
      Hsum P B (step V e (ω 0)) (fun i => ω (i + 1))

/-- The exponent of a segment inside one group. -/
def gsum (P : Par n) (S : Finset (Fin n × Fin n)) (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) : ℝ :=
  P.φ * (Real.log (5 / 4) * Rsum P S B V ω -
      (avg S (fun p => P.W p (Coins.run B V ω)) - avg S (fun p => P.W p V))) +
    (1 - P.φ) * (1 / 10 * (3 / 20 * Hsum P B V ω -
      (Ffun n P.D P.α (Coins.run B V ω).card - Ffun n P.D P.α V.card)))

theorem gsum_nil (P : Par n) (S : Finset (Fin n × Fin n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    gsum P S [] V ω = 0 := by
  simp [gsum, Rsum, Hsum]

theorem gsum_cons (P : Par n) (st : St n) (e : Edge n) (B : List (Edge n)) (ω : ℕ → Bool) :
    gsum P st.S (e :: B) st.V ω =
      inc P st e (ω 0) + gsum P st.S B (step st.V e (ω 0)) (fun i => ω (i + 1)) := by
  unfold gsum inc
  simp only [Rsum, Hsum, Coins.run_cons]
  split_ifs with h
  · unfold incX incY; ring
  · rw [step_of_not_conflict h]; ring

/-- **The first group.** Either the list ends before the group does, or the group ends with a gate of the list. -/
theorem first_group (P : Par n) (B : List (Edge n)) (st : St n) (hk : 1 ≤ st.k) (ω : ℕ → Bool) :
    (crs B st.V ω < st.k ∧ expo P B st ω = gsum P st.S B st.V ω) ∨
    ∃ B₁ B₂ ω', B = B₁ ++ B₂ ∧ crs B₁ st.V ω = st.k ∧
      Coins.run B st.V ω = Coins.run B₂ (Coins.run B₁ st.V ω) ω' ∧
      expo P B st ω = gsum P st.S B₁ st.V ω + expo P B₂ (fresh (Coins.run B₁ st.V ω)) ω' := by
  induction B generalizing st ω with
  | nil => exact Or.inl ⟨hk, by simp [expo, gsum_nil]⟩
  | cons e B ih =>
    set V' := step st.V e (ω 0) with hV'
    have cons : ∀ st' : St n, st'.V = V' → st'.S = st.S → nextSt st e (ω 0) = st' → 1 ≤ st'.k →
        st.k = st'.k + (if IsConflict st.V e then 1 else 0) →
        (crs (e :: B) st.V ω < st.k ∧ expo P (e :: B) st ω = gsum P st.S (e :: B) st.V ω) ∨
        ∃ B₁ B₂ ω', e :: B = B₁ ++ B₂ ∧ crs B₁ st.V ω = st.k ∧
          Coins.run (e :: B) st.V ω = Coins.run B₂ (Coins.run B₁ st.V ω) ω' ∧
          expo P (e :: B) st ω = gsum P st.S B₁ st.V ω + expo P B₂ (fresh (Coins.run B₁ st.V ω)) ω' := by
      intro st' hV hS hnext hk' hkk
      rcases ih st' hk' (fun i => ω (i + 1)) with ⟨h1, h2⟩ | ⟨B₁, B₂, ω', h1, h2, h3, h4⟩
      · rw [hV] at h1 h2
        refine Or.inl ⟨?_, ?_⟩
        · simp only [crs, ← hV']; omega
        · simp only [expo, hnext, h2, hS]
          rw [gsum_cons]
      · rw [hV] at h2 h3 h4
        refine Or.inr ⟨e :: B₁, B₂, ω', by rw [h1, List.cons_append], ?_, ?_, ?_⟩
        · simp only [crs, ← hV']; omega
        · simpa only [Coins.run_cons, ← hV'] using h3
        · simp only [expo, hnext, h4, hS, Coins.run_cons, ← hV']
          rw [gsum_cons]; ring
    by_cases hc : IsConflict st.V e
    swap
    · have hV : V' = st.V := step_of_not_conflict hc _
      refine cons st hV.symm rfl (ite_eq_right hc) hk (by rw [ite_eq_right hc, add_zero])
    by_cases h1 : st.k ≤ 1
    · have hk1 : st.k = 1 := by omega
      refine Or.inr ⟨[e], B, fun i => ω (i + 1), rfl, ?_, ?_, ?_⟩
      · simp [crs, hc, hk1]
      · simp
      · have hnext : nextSt st e (ω 0) = fresh V' := by rw [nextSt, ite_eq_left hc, ite_eq_left h1]
        simp only [expo, hnext, Coins.run_cons, Coins.run_nil, ← hV']
        rw [gsum_cons, ← hV', gsum_nil, add_zero]
    · refine cons ⟨V', st.S, st.k - 1⟩ rfl rfl (by rw [nextSt, ite_eq_left hc, ite_eq_right h1]) ?_ ?_
      · show 1 ≤ st.k - 1
        omega
      · show st.k = st.k - 1 + _
        rw [ite_eq_left hc]; omega

/-! ## Facts about a segment -/

theorem run_shift (A B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    Coins.run (A ++ B) V ω = Coins.run B (Coins.run A V ω) (fun i => ω (i + A.length)) := by
  rw [Coins.run_append]; simp only [add_comm]

theorem crs_append (A B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    crs (A ++ B) V ω = crs A V ω + crs B (Coins.run A V ω) (fun i => ω (i + A.length)) := by
  induction A generalizing V ω with
  | nil => simp [crs]
  | cons e A ih =>
    simp only [List.cons_append, crs, Coins.run_cons, ih, List.length_cons, add_assoc]

theorem Rsum_append (P : Par n) (S : Finset (Fin n × Fin n)) (A B : List (Edge n)) (V : Finset (Fin n))
    (ω : ℕ → Bool) :
    Rsum P S (A ++ B) V ω = Rsum P S A V ω + Rsum P S B (Coins.run A V ω) (fun i => ω (i + A.length)) := by
  induction A generalizing V ω with
  | nil => simp [Rsum]
  | cons e A ih =>
    simp only [List.cons_append, Rsum, Coins.run_cons, ih, List.length_cons, add_assoc]

/-- The sites that change somewhere along the segment. -/
def touched : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → Finset (Fin n)
  | [], _, _ => ∅
  | e :: B, V, ω => (univ.filter fun v => ¬ (v ∈ step V e (ω 0) ↔ v ∈ V)) ∪
      touched B (step V e (ω 0)) (fun i => ω (i + 1))

theorem card_changed_le (V : Finset (Fin n)) (e : Edge n) (β : Bool) :
    (univ.filter fun v => ¬ (v ∈ step V e β ↔ v ∈ V)).card ≤ if IsConflict V e then 1 else 0 := by
  split_ifs with hc
  swap
  · rw [step_of_not_conflict hc]; simp
  obtain ⟨y, x, hs, hy, hx⟩ := conflict_split hc
  obtain ⟨ht, hf⟩ := card_insert_of_conflict hs hy hx
  cases β
  · refine (card_le_card (t := {y}) fun v hv => ?_).trans (card_singleton _).le
    rw [mem_filter, hf, mem_erase] at hv
    rw [mem_singleton]; tauto
  · refine (card_le_card (t := {x}) fun v hv => ?_).trans (card_singleton _).le
    rw [mem_filter, ht, mem_insert] at hv
    rw [mem_singleton]; tauto

theorem card_touched_le_crs (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    (touched B V ω).card ≤ crs B V ω := by
  induction B generalizing V ω with
  | nil => simp [touched]
  | cons e B ih =>
    exact (card_union_le _ _).trans (Nat.add_le_add (card_changed_le V e (ω 0)) (ih _ _))

theorem mem_run_iff_of_not_touched {B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool} {v : Fin n}
    (h : v ∉ touched B V ω) : v ∈ Coins.run B V ω ↔ v ∈ V := by
  induction B generalizing V ω with
  | nil => simp
  | cons e B ih =>
    rw [touched, mem_union, not_or, mem_filter] at h
    rw [Coins.run_cons, ih h.2]
    have := h.1
    simpa using this

/-- The two ends of the pair keep their values along the segment. -/
def Stays (p : Fin n × Fin n) : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → Prop
  | [], V, _ => p.1 ∈ V ∧ p.2 ∉ V
  | e :: B, V, ω => (p.1 ∈ V ∧ p.2 ∉ V) ∧ Stays p B (step V e (ω 0)) (fun i => ω (i + 1))

theorem Stays.here {p : Fin n × Fin n} {B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool}
    (h : Stays p B V ω) : p.1 ∈ V ∧ p.2 ∉ V := by
  cases B
  exacts [h, h.1]

theorem stays_of_not_touched {p : Fin n × Fin n} {B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool}
    (h1 : p.1 ∈ V) (h2 : p.2 ∉ V) (t1 : p.1 ∉ touched B V ω) (t2 : p.2 ∉ touched B V ω) : Stays p B V ω := by
  induction B generalizing V ω with
  | nil => exact ⟨h1, h2⟩
  | cons e B ih =>
    rw [touched, mem_union, not_or, mem_filter] at t1 t2
    have k1 : p.1 ∈ step V e (ω 0) ↔ p.1 ∈ V := by simpa using t1.1
    have k2 : p.2 ∈ step V e (ω 0) ↔ p.2 ∈ V := by simpa using t2.1
    exact ⟨⟨h1, h2⟩, ih (k1.2 h1) (fun h => h2 (k2.1 h)) t1.2 t2.2⟩

theorem stays_append {p : Fin n × Fin n} {A B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool}
    (h : Stays p (A ++ B) V ω) :
    Stays p A V ω ∧ Stays p B (Coins.run A V ω) (fun i => ω (i + A.length)) := by
  induction A generalizing V ω with
  | nil => exact ⟨h.here, by simpa using h⟩
  | cons e A ih =>
    obtain ⟨h1, h2⟩ := ih h.2
    refine ⟨⟨h.1, h1⟩, ?_⟩
    have e1 : (fun i => ω (i + (e :: A).length)) = fun i => (fun j => ω (j + 1)) (i + A.length) := by
      funext i; simp [add_assoc]
    rw [e1, Coins.run_cons]; exact h2

/-- If no gate of the list is a disagreeing gate that meets `T`, then `T` keeps its values. -/
theorem quiet_segment (T : Finset (Fin n)) (B : List (Edge n)) (U : Finset (Fin n)) (ω : ℕ → Bool)
    (h : ∀ (A C : List (Edge n)) (e : Edge n), B = A ++ e :: C → IsConflict (Coins.run A U ω) e →
      e.1.1 ∉ T ∧ e.1.2 ∉ T) :
    ∀ e ∈ B, e.1.1 ∈ T → e.1.2 ∈ T → (e.1.1 ∈ U ↔ e.1.2 ∈ U) := by
  induction B generalizing U ω with
  | nil => simp
  | cons f B ih =>
    have hkeep : ∀ v ∈ T, v ∈ step U f (ω 0) ↔ v ∈ U := by
      intro v hv
      refine mem_step_iff _ ?_
      by_cases hc : IsConflict U f
      · obtain ⟨h1, h2⟩ := h [] B f rfl hc
        exact Or.inr ⟨fun k => h1 (k ▸ hv), fun k => h2 (k ▸ hv)⟩
      · exact Or.inl hc
    intro e he h1 h2
    rcases List.mem_cons.1 he with rfl | he
    · by_contra hne
      have hc : IsConflict U e := by unfold IsConflict; tauto
      exact (h [] B e rfl hc).1 h1
    · have := ih (step U f (ω 0)) (fun i => ω (i + 1)) (fun A C g hB hc =>
        h (f :: A) C g (by rw [hB, List.cons_append]) hc) e he h1 h2
      rwa [hkeep _ h1, hkeep _ h2] at this

theorem Rsum_nonneg (P : Par n) (S : Finset (Fin n × Fin n)) (B : List (Edge n)) (V : Finset (Fin n))
    (ω : ℕ → Bool) : 0 ≤ Rsum P S B V ω := by
  induction B generalizing V ω with
  | nil => exact le_rfl
  | cons e B ih =>
    refine add_nonneg ?_ (ih _ _)
    split_ifs
    swap
    · exact le_rfl
    exact div_nonneg (sum_nonneg fun p _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- The number of crossing gates incident to the path of `p`. -/
def hits (P : Par n) (p : Fin n × Fin n) : List (Edge n) → Finset (Fin n) → (ℕ → Bool) → ℝ
  | [], _, _ => 0
  | e :: B, V, ω => (if IsConflict V e then (if P.inc p e then 1 else 0) else 0) +
      hits P p B (step V e (ω 0)) (fun i => ω (i + 1))

theorem Rsum_eq_avg (P : Par n) (S : Finset (Fin n × Fin n)) (B : List (Edge n)) (V : Finset (Fin n))
    (ω : ℕ → Bool) : Rsum P S B V ω = avg S (fun p => hits P p B V ω) := by
  induction B generalizing V ω with
  | nil => simp [Rsum, hits, avg]
  | cons e B ih =>
    simp only [Rsum, hits, ih]
    split_ifs
    · simp only [avg, sum_add_distrib, add_div]
    · simp only [zero_add]

theorem hits_nonneg (P : Par n) (p : Fin n × Fin n) (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool) :
    0 ≤ hits P p B V ω := by
  induction B generalizing V ω with
  | nil => exact le_rfl
  | cons e B ih =>
    refine add_nonneg ?_ (ih _ _)
    split_ifs <;> norm_num

theorem one_le_hits {P : Par n} {p : Fin n × Fin n} {B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool}
    (A C : List (Edge n)) (e : Edge n) (hB : B = A ++ e :: C) (hc : IsConflict (Coins.run A V ω) e)
    (hi : P.inc p e = true) : 1 ≤ hits P p B V ω := by
  induction A generalizing B V ω with
  | nil =>
    subst hB
    simp only [List.nil_append, hits]
    rw [ite_eq_left (by simpa using hc), hi]
    exact le_add_of_nonneg_right (hits_nonneg _ _ _ _ _)
  | cons f A ih =>
    subst hB
    simp only [List.cons_append, hits]
    refine le_add_of_nonneg_of_le (by split_ifs <;> norm_num) (ih rfl (by simpa using hc))

/-- A list with a window and no consensus has a crossing. -/
theorem one_le_crs {G : SimpleGraph (Fin n)} (hG : G.Connected) {B : List (Edge n)} (hB : CoversG G B)
    {V : Finset (Fin n)} (hV : ¬ Absorbed V) (ω : ℕ → Bool) : 1 ≤ crs B V ω := by
  have hw : IsWindow B := by
    refine hG.mono fun x y hxy => ?_
    unfold gateGraph
    rw [SimpleGraph.fromEdgeSet_adj]
    obtain ⟨e, he, hes⟩ := hB x y hxy
    exact ⟨⟨e, he, hes.symm⟩, hxy.ne⟩
  by_contra h
  have h0 : crs B V ω = 0 := by omega
  obtain ⟨e, he, hc⟩ := Coins.exists_conflict_of_isWindow hw hV
  have key : ∀ (B : List (Edge n)) (ω : ℕ → Bool), crs B V ω = 0 → ∀ e ∈ B, ¬ IsConflict V e := by
    intro B
    induction B with
    | nil => simp
    | cons f B ih =>
      intro ω h0 e he hc
      simp only [crs] at h0
      have hf : ¬ IsConflict V f := fun k => by rw [ite_eq_left k] at h0; omega
      rw [ite_eq_right hf, zero_add, step_of_not_conflict hf] at h0
      rcases List.mem_cons.1 he with rfl | he
      exacts [hf hc, ih _ h0 e he hc]
  exact key B ω h0 e he hc

theorem not_absorbed_prefix {A B : List (Edge n)} {V : Finset (Fin n)} {ω ω' : ℕ → Bool}
    (h : ¬ Absorbed (Coins.run B (Coins.run A V ω) ω')) : ¬ Absorbed (Coins.run A V ω) := by
  intro hA
  have key : ∀ (B : List (Edge n)) (ω : ℕ → Bool) (U : Finset (Fin n)), Absorbed U → Coins.run B U ω = U := by
    intro B
    induction B with
    | nil => simp
    | cons e B ih =>
      intro ω U hU
      rw [Coins.run_cons, step_of_absorbed hU, ih _ _ hU]
  rw [key B ω' _ hA] at h
  exact h hA

theorem run_absorbed {B : List (Edge n)} {V : Finset (Fin n)} {ω : ℕ → Bool} (h : ¬ Absorbed (Coins.run B V ω)) :
    ¬ Absorbed V := by
  have := not_absorbed_prefix (A := []) (B := B) (V := V) (ω := ω) (ω' := ω) (by simpa using h)
  simpa using this

/-- `N` windows without consensus have at least `N` crossings. -/
theorem le_crs_of_windows {G : SimpleGraph (Fin n)} (hG : G.Connected) (N : ℕ) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool), Grid.HW B N (CoversG G) →
      ¬ Absorbed (Coins.run B V ω) → N ≤ crs B V ω := by
  induction N with
  | zero => intros; exact Nat.zero_le _
  | succ N ih =>
    intro B V ω hB hV
    obtain ⟨W, Bw, l, rfl, hBw, hl⟩ := Grid.HW_succ.1 hB
    rw [run_shift] at hV
    have hU := run_absorbed hV
    have h2 := ih l _ _ hl hV
    rw [run_shift] at hU
    have h1 := one_le_crs hG hBw (run_absorbed hU) (fun i => ω (i + W.length))
    rw [crs_append, crs_append]
    omega

/-- Windows split between the two parts of a list, losing at most one. -/
theorem HW_split {α : Type*} {Q : List α → Prop} (N : ℕ) :
    ∀ (A B : List α), Grid.HW (A ++ B) N Q → ∃ N₁ N₂, Grid.HW A N₁ Q ∧ Grid.HW B N₂ Q ∧ N ≤ N₁ + N₂ + 1 := by
  have zero : ∀ l : List α, Grid.HW l 0 Q := fun l => ⟨fun _ => l, Fin.elim0, fun k => k.elim0, by simp⟩
  have pre : ∀ (M : ℕ) (X Y : List α), Grid.HW Y M Q → Grid.HW (X ++ Y) M Q := by
    intro M X Y h
    cases M with
    | zero => exact zero _
    | succ M =>
      obtain ⟨W, Bw, l, rfl, hBw, hl⟩ := Grid.HW_succ.1 h
      exact Grid.HW_succ.2 ⟨X ++ W, Bw, l, by simp, hBw, hl⟩
  induction N with
  | zero => intro A B _; exact ⟨0, 0, zero _, zero _, by omega⟩
  | succ N ih =>
    intro A B h
    obtain ⟨W, Bw, l, he, hBw, hl⟩ := Grid.HW_succ.1 h
    rcases List.append_eq_append_iff.1 he with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · -- `A` is a prefix of `W ++ Bw`
      refine ⟨0, N, zero _, ?_, by omega⟩
      rw [h2]; exact pre N C l hl
    · -- `W ++ Bw` is a prefix of `A`
      rw [h2] at hl
      obtain ⟨N₁, N₂, k1, k2, k3⟩ := ih C B hl
      refine ⟨N₁ + 1, N₂, ?_, k2, by omega⟩
      exact Grid.HW_succ.2 ⟨W, Bw, C, h1, hBw, k1⟩

/-- Every window inside a group contributes a quarter to the incident crossings of the pairs that stay. -/
theorem windows_hits {G : SimpleGraph (Fin n)} {P : Par n} {p : Fin n × Fin n} {supp : Finset (Fin n)}
    (hinc : ∀ e : Edge n, e.1.1 ∈ supp ∨ e.1.2 ∈ supp → P.inc p e = true)
    (hpath : ∀ U : Finset (Fin n), p.1 ∈ U → p.2 ∉ U → ∀ B : List (Edge n), CoversG G B →
      (∀ e ∈ B, e.1.1 ∈ supp → e.1.2 ∈ supp → (e.1.1 ∈ U ↔ e.1.2 ∈ U)) → False) (N : ℕ) :
    ∀ (B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool), Grid.HW B N (CoversG G) → Stays p B V ω →
      (N : ℝ) ≤ hits P p B V ω := by
  have happ : ∀ (A B : List (Edge n)) (V : Finset (Fin n)) (ω : ℕ → Bool),
      hits P p (A ++ B) V ω = hits P p A V ω + hits P p B (Coins.run A V ω) (fun i => ω (i + A.length)) := by
    intro A
    induction A with
    | nil => simp [hits]
    | cons e A ih =>
      intro B V ω
      simp only [List.cons_append, hits, Coins.run_cons, ih, List.length_cons, add_assoc]
  induction N with
  | zero => intros; simp [hits_nonneg]
  | succ N ih =>
    intro B V ω hB hs
    obtain ⟨W, Bw, l, rfl, hBw, hl⟩ := Grid.HW_succ.1 hB
    obtain ⟨hs1, hs2⟩ := stays_append hs
    obtain ⟨-, hs3⟩ := stays_append hs1
    rw [happ, happ]
    have h2 := ih l _ _ hl hs2
    have h1 : 1 ≤ hits P p Bw (Coins.run W V ω) (fun i => ω (i + W.length)) := by
      by_contra hcon
      set U := Coins.run W V ω
      refine hpath U hs3.here.1 hs3.here.2 Bw hBw
        (quiet_segment supp Bw U (fun i => ω (i + W.length)) fun A C e hB hc => ?_)
      rw [← not_or]
      intro hm
      exact hcon (one_le_hits A C e hB hc (hinc e hm))
    have h0 := hits_nonneg P p W V ω
    push_cast
    linarith

/-- `H` collects at least `h(s)` per crossing while the smaller side stays at most `s`. -/
theorem le_Hsum (P : Par n) (hα0 : 0 < P.α) (s : ℕ) (B : List (Edge n)) :
    ∀ (V : Finset (Fin n)) (ω : ℕ → Bool), ¬ Absorbed (Coins.run B V ω) → sideOf V + crs B V ω ≤ s + 1 →
      (crs B V ω : ℝ) * hfun P.D P.α s ≤ Hsum P B V ω := by
  induction B with
  | nil => intros; simp [crs, Hsum]
  | cons e B ih =>
    intro V ω hV hs
    have hV0 := run_absorbed hV
    have hside : 1 ≤ sideOf V := by
      have h1 : V.Nonempty := by
        rw [nonempty_iff_ne_empty]; exact fun h => hV0 (Or.inl h)
      have h2 : V.card < n := by
        have h3 : V ≠ univ := fun h => hV0 (Or.inr h)
        have := card_lt_card (ssubset_univ_iff.2 h3)
        simpa using this
      have := h1.card_pos
      unfold sideOf; omega
    rw [Coins.run_cons] at hV
    by_cases hc : IsConflict V e
    swap
    · have hst : step V e (ω 0) = V := step_of_not_conflict hc _
      simp only [crs, Hsum, ite_eq_right hc, zero_add, hst] at hs hV ⊢
      exact ih V _ hV hs
    simp only [crs, Hsum, ite_eq_left hc] at hs ⊢
    have hside' : sideOf (step V e (ω 0)) ≤ sideOf V + 1 := by
      have h1 := card_changed_le V e (ω 0)
      rw [ite_eq_left hc] at h1
      set C := univ.filter fun v => ¬ (v ∈ step V e (ω 0) ↔ v ∈ V) with hC
      have h2 : step V e (ω 0) ⊆ V ∪ C := by
        intro v hv
        rw [mem_union, hC, mem_filter]
        by_cases h : v ∈ V
        exacts [Or.inl h, Or.inr ⟨mem_univ _, by tauto⟩]
      have h3 : V ⊆ step V e (ω 0) ∪ C := by
        intro v hv
        rw [mem_union, hC, mem_filter]
        by_cases h : v ∈ step V e (ω 0)
        exacts [Or.inl h, Or.inr ⟨mem_univ _, by tauto⟩]
      have h4 := (card_le_card h2).trans (card_union_le _ _)
      have h5 := (card_le_card h3).trans (card_union_le _ _)
      unfold sideOf; omega
    have h1 := hfun_anti (D := P.D) hα0 hside (show sideOf V ≤ s by omega)
    by_cases hr : crs B (step V e (ω 0)) (fun i => ω (i + 1)) = 0
    · rw [hr, add_zero, Nat.cast_one, one_mul]
      have h2 : 0 ≤ Hsum P B (step V e (ω 0)) (fun i => ω (i + 1)) := by
        clear ih hV hs hr
        generalize step V e (ω 0) = U
        generalize (fun i => ω (i + 1)) = ω'
        induction B generalizing U ω' with
        | nil => exact le_rfl
        | cons f B ih2 =>
          refine add_nonneg ?_ (ih2 _ _)
          split_ifs
          exacts [hfun_nonneg _, le_rfl]
      linarith
    · have h2 := ih _ _ hV (by omega)
      push_cast
      linarith

/-! ## The lower bound along a path -/

/-- What the weights have to satisfy. -/
structure Good (G : SimpleGraph (Fin n)) (P : Par n) (K : ℝ) (supp : Fin n × Fin n → Finset (Fin n)) : Prop where
  inc_of_mem : ∀ p e, e.1.1 ∈ supp p ∨ e.1.2 ∈ supp p → P.inc p e = true
  path : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ U : Finset (Fin n), p.1 ∈ U → p.2 ∉ U → ∀ B : List (Edge n), CoversG G B →
    (∀ e ∈ B, e.1.1 ∈ supp p → e.1.2 ∈ supp p → (e.1.1 ∈ U ↔ e.1.2 ∈ U)) → False
  weight : ∀ (p : Fin n × Fin n) (U U' T : Finset (Fin n)) (m : ℕ), 1 ≤ m → (∀ v ∉ T, v ∈ U' ↔ v ∈ U) → T.card ≤ m →
    |P.W p U' - P.W p U| ≤ K * (m * hfun P.D P.α m)

theorem avg_le_of_le {S : Finset (Fin n × Fin n)} {f : Fin n × Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ S, f p ≤ c) : avg S f ≤ c := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [avg, hS] using hc
  have h0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [avg, div_le_iff₀ h0, mul_comm]
  have := sum_le_card_nsmul S f c h
  rwa [nsmul_eq_mul] at this

/-- **Along a coin path without consensus the exponent grows linearly in the number of windows.** -/
theorem path_lower {G : SimpleGraph (Fin n)} (hG : G.Connected) {P : Par n} {K : ℝ}
    {supp : Fin n × Fin n → Finset (Fin n)} (hgood : Good G P K supp) (hK : 0 ≤ K) (hD : 1 ≤ P.D) (hα0 : 0 < P.α)
    (hα1 : P.α < 1) (hφ0 : 0 ≤ P.φ) (hφ : P.φ * (100 * (3 * Real.log (5 / 4) / 2 + 3 * K) + 1) = 1)
    (len : ℕ) : ∀ (B : List (Edge n)) (N : ℕ) (V : Finset (Fin n)) (ω : ℕ → Bool), B.length = len →
      Grid.HW B N (CoversG G) → ¬ Absorbed (Coins.run B V ω) →
      P.φ * Real.log (5 / 4) / 4 * N -
          P.φ * (Real.log (5 / 4) / 2 + 3 * K * sizeM n P.D P.α) -
          (1 - P.φ) * (1 / 10) * (Ffun n P.D P.α n - Ffun n P.D P.α V.card) ≤
        expo P B (fresh V) ω := by
  set c := Real.log (5 / 4) with hc
  have hc0 : 0 < c := Real.log_pos (by norm_num)
  have hφ1 : P.φ ≤ 1 := by
    have h1 : 0 ≤ 100 * (3 * c / 2 + 3 * K) := by linarith
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 100 * (3 * c / 2 + 3 * K) + 1 by linarith) hφ0
    linarith
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro B N V ω hlen hB hV
    have hV0 := run_absorbed hV
    have hVne : V.Nonempty := by
      rw [nonempty_iff_ne_empty]; exact fun h => hV0 (Or.inl h)
    have hVlt : V.card < n := by
      have h3 : V ≠ univ := fun h => hV0 (Or.inr h)
      have := card_lt_card (ssubset_univ_iff.2 h3)
      simpa using this
    set s0 := sideOf V with hs0
    have hs1 : 1 ≤ s0 := by
      have := hVne.card_pos
      rw [hs0]; unfold sideOf; omega
    have hsn : s0 ≤ n := by rw [hs0]; unfold sideOf; omega
    set m := groupSize V with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hms : m ≤ s0 := by
      rw [hm]; unfold groupSize; omega
    set S := V ×ˢ Vᶜ with hS
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hVne
      obtain ⟨y, hy⟩ : Vᶜ.Nonempty := by
        rw [← card_pos, card_compl, Fintype.card_fin]; omega
      exact ⟨(x, y), mem_product.2 ⟨hx, hy⟩⟩
    set h0 := hfun P.D P.α s0 with hh0
    have hh0n : 0 ≤ h0 := hfun_nonneg _
    -- `m h(s0)`
    have h3m : s0 ≤ 3 * m := by
      rw [hm]; unfold groupSize; omega
    have hmh : 1 / 3 ≤ (m : ℝ) * h0 := by
      have h1 := one_le_mul_hfun hD hα0 hα1 hs1
      have h2 : (s0 : ℝ) ≤ 3 * m := by exact_mod_cast h3m
      have := mul_le_mul_of_nonneg_right h2 hh0n
      linarith
    have hmM : (m : ℝ) * h0 ≤ sizeM n P.D P.α := mul_hfun_le_sizeM hα1 hs1 hms hsn
    have hmhm : (m : ℝ) * hfun P.D P.α m ≤ 3 * ((m : ℝ) * h0) := by
      have h1 := hfun_scale (D := P.D) hα0 hα1 hm1 hs1 (c := 3) (by norm_num) (by exact_mod_cast h3m)
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    -- a segment of this group with at most `m` crossings
    have seg : ∀ (A : List (Edge n)) (N₁ : ℕ), Grid.HW A N₁ (CoversG G) → crs A V ω ≤ m →
        ¬ Absorbed (Coins.run A V ω) →
        P.φ * (c * (((N₁ : ℝ) + 1) / 4 - 1 / 2) - 3 * K * ((m : ℝ) * h0)) +
          (1 - P.φ) * (1 / 10 * (3 / 20 * Hsum P A V ω -
            (Ffun n P.D P.α (Coins.run A V ω).card - Ffun n P.D P.α V.card))) ≤ gsum P S A V ω := by
      intro A N₁ hA hcr hAV
      have hR : (N₁ : ℝ) - 1 ≤ 4 * Rsum P S A V ω := by
        by_cases h2 : 2 ≤ s0
        swap
        · have h1 := le_crs_of_windows hG N₁ A V ω hA hAV
          have h3 : m = 1 := by rw [hm]; unfold groupSize; omega
          have h4 : (N₁ : ℝ) ≤ 1 := by exact_mod_cast h1.trans (h3 ▸ hcr)
          have h5 := Rsum_nonneg P S A V ω
          linarith
        set T := touched A V ω with hT
        have hTc : 2 * T.card ≤ s0 := by
          have h1 := (card_touched_le_crs A V ω).trans hcr
          have h3 : m = s0 / 2 := by rw [hm]; unfold groupSize; omega
          rw [← hT] at h1
          omega
        set Gd := (V \ T) ×ˢ (Vᶜ \ T) with hGd
        have hsub : Gd ⊆ S := product_subset_product sdiff_subset sdiff_subset
        have hcard : S.card ≤ 4 * Gd.card := by
          rw [hS, hGd, card_product, card_product]
          have h1 : V.card ≤ 2 * (V \ T).card := by
            have := card_le_card_sdiff_add_card (s := V) (t := T)
            have : s0 ≤ V.card := by rw [hs0]; exact min_le_left _ _
            omega
          have h3 : Vᶜ.card ≤ 2 * (Vᶜ \ T).card := by
            have := card_le_card_sdiff_add_card (s := Vᶜ) (t := T)
            have : s0 ≤ Vᶜ.card := by
              rw [card_compl, Fintype.card_fin, hs0]; exact min_le_right _ _
            omega
          calc V.card * Vᶜ.card ≤ (2 * (V \ T).card) * (2 * (Vᶜ \ T).card) := Nat.mul_le_mul h1 h3
            _ = 4 * ((V \ T).card * (Vᶜ \ T).card) := by ring
        have hgood' : ∀ p ∈ Gd, (N₁ : ℝ) ≤ hits P p A V ω := by
          intro p hp
          rw [hGd, mem_product, mem_sdiff, mem_sdiff, mem_compl] at hp
          have hne : p.1 ≠ p.2 := fun h => hp.2.1 (h ▸ hp.1.1)
          exact windows_hits (hgood.inc_of_mem p) (hgood.path p hne) N₁ A V ω hA
            (stays_of_not_touched hp.1.1 hp.2.1 hp.1.2 hp.2.2)
        have h1 : (Gd.card : ℝ) * N₁ ≤ ∑ p ∈ S, hits P p A V ω := by
          have h3 := card_nsmul_le_sum Gd (fun p => hits P p A V ω) N₁ hgood'
          rw [nsmul_eq_mul] at h3
          exact h3.trans (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hits_nonneg _ _ _ _ _)
        have hSc : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
        have h4 : (N₁ : ℝ) ≤ 4 * Rsum P S A V ω := by
          rw [Rsum_eq_avg, avg, mul_div_assoc', le_div_iff₀ hSc]
          have h5 : (S.card : ℝ) ≤ 4 * Gd.card := by exact_mod_cast hcard
          have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) N₁)
          linarith
        linarith
      have hW : avg S (fun p => P.W p (Coins.run A V ω)) - avg S (fun p => P.W p V) ≤ 3 * K * ((m : ℝ) * h0) := by
        have e : avg S (fun p => P.W p (Coins.run A V ω)) - avg S (fun p => P.W p V) =
            avg S (fun p => P.W p (Coins.run A V ω) - P.W p V) := by
          simp only [avg, sum_sub_distrib, sub_div]
        rw [e]
        refine avg_le_of_le (mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hh0n)) fun p _ => ?_
        have h1 := hgood.weight p V (Coins.run A V ω) (touched A V ω) m hm1
          (fun v hv => mem_run_iff_of_not_touched hv) ((card_touched_le_crs A V ω).trans hcr)
        refine (le_abs_self _).trans (h1.trans ?_)
        have := mul_le_mul_of_nonneg_left hmhm hK
        linarith
      unfold gsum
      rw [← hc]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hφ0) le_rfl
      have := mul_le_mul_of_nonneg_left (show ((N₁ : ℝ) + 1) / 4 - 1 / 2 ≤ Rsum P S A V ω by linarith) hc0.le
      linarith
    have hF : ∀ U : Finset (Fin n), Ffun n P.D P.α U.card ≤ Ffun n P.D P.α n := fun U =>
      Ffun_mono (by simpa using card_le_univ U)
    rcases first_group P B (fresh V) hm1 ω with ⟨h1, h2⟩ | ⟨B₁, B₂, ω', h1, h2, h3, h4⟩
    · -- the list ends inside the first group
      have h1' : crs B V ω ≤ m := le_of_lt h1
      have h3 := seg B N hB h1' hV
      change expo P B (fresh V) ω = gsum P S B V ω at h2
      rw [h2]
      refine le_trans ?_ h3
      have hH : 0 ≤ Hsum P B V ω := by
        have h5 := le_Hsum P hα0 (s0 + m - 1) B V ω hV (by omega)
        exact le_trans (mul_nonneg (Nat.cast_nonneg _) (hfun_nonneg _)) h5
      have h4 : P.φ * (c * N / 4 - (c / 2 + 3 * K * sizeM n P.D P.α)) ≤
          P.φ * (c * (((N : ℝ) + 1) / 4 - 1 / 2) - 3 * K * ((m : ℝ) * h0)) := by
        refine mul_le_mul_of_nonneg_left ?_ hφ0
        have := mul_le_mul_of_nonneg_left hmM (show 0 ≤ 3 * K by linarith)
        linarith
      have h5 : (1 - P.φ) * (1 / 10 * (Ffun n P.D P.α (Coins.run B V ω).card - Ffun n P.D P.α V.card)) ≤
          (1 - P.φ) * (1 / 10 * (Ffun n P.D P.α n - Ffun n P.D P.α V.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right (hF _) _) (by norm_num))
          (sub_nonneg.2 hφ1)
      have h6 := mul_nonneg (sub_nonneg.2 hφ1) hH
      linarith
    · -- a complete group, then the rest
      change crs B₁ V ω = m at h2
      change Coins.run B V ω = Coins.run B₂ (Coins.run B₁ V ω) ω' at h3
      change expo P B (fresh V) ω = gsum P S B₁ V ω + expo P B₂ (fresh (Coins.run B₁ V ω)) ω' at h4
      obtain ⟨N₁, N₂, k1, k2, k3⟩ := HW_split N B₁ B₂ (h1 ▸ hB)
      have hV2 : ¬ Absorbed (Coins.run B₂ (Coins.run B₁ V ω) ω') := h3 ▸ hV
      have hV1 := run_absorbed hV2
      have hlen2 : B₂.length < len := by
        have h5 : B₁ ≠ [] := by
          rintro rfl
          simp only [crs] at h2; omega
        have := List.length_pos_of_ne_nil h5
        rw [← hlen, h1, List.length_append]; omega
      have hrec := ih _ hlen2 B₂ N₂ (Coins.run B₁ V ω) ω' rfl k2 hV2
      have h5 := seg B₁ N₁ k1 h2.le hV1
      have hH : (m : ℝ) * ((2 / 3) * h0) ≤ Hsum P B₁ V ω := by
        have h6 := le_Hsum P hα0 (s0 + m - 1) B₁ V ω hV1 (by omega)
        rw [h2] at h6
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h6
        have h7 : 2 * (s0 + m - 1) ≤ 3 * s0 := by
          have : m ≤ s0 := hms
          have : 2 * m ≤ s0 + 1 := by rw [hm]; unfold groupSize; omega
          omega
        have h8 := hfun_scale (D := P.D) hα0 hα1 hs1 (show 1 ≤ s0 + m - 1 by omega) (c := 3 / 2) (by norm_num)
          (by
            have : (2 : ℝ) * ((s0 + m - 1 : ℕ) : ℝ) ≤ 3 * s0 := by exact_mod_cast h7
            linarith)
        linarith
      rw [h4]
      -- the constants of one complete group
      have hkey : P.φ * (c / 2 + 3 * K * ((m : ℝ) * h0)) ≤
          (1 - P.φ) * (1 / 10 * (3 / 20 * ((m : ℝ) * ((2 / 3) * h0)))) := by
        have h6 : c / 2 + 3 * K * ((m : ℝ) * h0) ≤ (3 * c / 2 + 3 * K) * ((m : ℝ) * h0) := by
          have := mul_le_mul_of_nonneg_left hmh (show 0 ≤ 3 * c / 2 by linarith)
          linarith
        have h7 : P.φ * (3 * c / 2 + 3 * K) = (1 - P.φ) / 100 := by linarith
        refine (mul_le_mul_of_nonneg_left h6 hφ0).trans_eq ?_
        rw [← mul_assoc, h7]; ring
      have h6 : (1 - P.φ) * (1 / 10 * (3 / 20 * ((m : ℝ) * ((2 / 3) * h0)))) ≤
          (1 - P.φ) * (1 / 10 * (3 / 20 * Hsum P B₁ V ω)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by norm_num))
          (by norm_num)) (sub_nonneg.2 hφ1)
      have h7 : P.φ * c / 4 * N ≤ P.φ * c / 4 * ((N₁ : ℝ) + N₂ + 1) := by
        refine mul_le_mul_of_nonneg_left (by exact_mod_cast k3) ?_
        have := mul_nonneg hφ0 hc0.le
        linarith
      linarith

end StrongKDesign.Diam

end
