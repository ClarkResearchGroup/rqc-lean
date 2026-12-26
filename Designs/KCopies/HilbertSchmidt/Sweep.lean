import Designs.KCopies.HilbertSchmidt.WindowGap
import Designs.KCopies.Averages.GateRules
import Designs.Graphs.EdgeColouring

/-!
# Contraction of the Hilbert–Schmidt norm by a sweep

Plan: `Notes/plans/EXPANDER_LOGDEPTH_PLAN.md`, package 2. Notation of
`RqcLean/Channel/CondExp.lean` and `Designs/KCopies/Averages/Circuit.lean`: on the
`(p, p')` register, `P_e = gateCE p p' α e`, `E = haarCE p p' α`, `chanList l` the composition of the gate CEs along `l`
(head first).

**One pass.** For `x_0 = X`, `x_j = P_{l_j} x_{j−1}` and `y = x_{|l|} = chanList l X`: if every gate of `l` touches at
most `g` later and at most `g` earlier gates, then
`Σ_i ‖(I − P_{l_i}) y‖² ≤ g² Σ_j ‖x_j − x_{j−1}‖² = g² (‖X‖² − ‖y‖²)`. Proof: `(I − P_i) x_i = 0`; for a later
gate `j` not touching `i`, `P_j` commutes with `P_i` and `‖(I − P_i) x_j‖ ≤ ‖(I − P_i) x_{j−1}‖`; for a touching one
the increment adds at most `‖x_j − x_{j−1}‖`. So `‖(I − P_i) y‖ ≤ Σ_{j > i, j touches i} ‖x_j − x_{j−1}‖`;
Cauchy–Schwarz (at most `g` terms) and the count of earlier touching gates (at most `g`) give the claim.

**Contraction.** With the tree comparison (`treeGap_haarCE`), on `ker E` one pass of a `g`-sweep `T` satisfies
`‖y‖² ≤ sweepRate g Δ ‖X‖²`, `sweepRate g Δ = 1 / (1 + Δ² / (2 g²))`, and `s` passes give
`‖chanList (T^s) X − E X‖² ≤ sweepRate g Δ ^ s ‖X‖²` for all `X`.

## Main results

* `hsN_chanList_le_hsN`: a gate list does not increase the Hilbert–Schmidt norm;
* `sum_hsF_chanList_le`: the one-pass inequality;
* `hsN_chanList_le_of_haarCE_eq_zero`: one pass on `ker E`;
* **`hsN_sweeps_sub_haarCE_le`**: `s` passes, every `X`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The squared contraction factor of one sweep: `1 / (1 + Δ² / (2 g²))`. -/
def sweepRate (g : ℕ) (Δ : ℝ) : ℝ := 1 / (1 + Δ ^ 2 / (2 * (g : ℝ) ^ 2))

variable {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

theorem card_filter_fin_eq (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin M => P j.val).card = ((Finset.range M).filter P).card := by
  refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro a _ b _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simpa using hb.2, rfl⟩

/-- A gate list does not increase the Hilbert–Schmidt norm. -/
theorem hsN_chanList_le_hsN {p p' : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (l : List (Edge n))
    (Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) : hsN (chanList p p' α l Z) ≤ hsN Z := by
  induction l generalizing Z with
  | nil => simp
  | cons e l ih =>
    rw [chanList_cons]
    exact (ih _).trans (hsN_map_le (isCondExp_gateCE p p' α e) Z)

theorem chanList_haarCE (l : List (Edge n))
    (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (haarCE p p' α Y) = haarCE p p' α Y := by
  induction l with
  | nil => simp
  | cons e l ih => rw [chanList_cons, gateCE_haarCE, ih]

/-- Telescoping of the squared increments of a sequence of gate twirls. -/
theorem sum_hsN_incr (M : ℕ) (e : ℕ → Edge n)
    (x : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hx : ∀ j < M, x (j + 1) = gateCE p p' α (e j) (x j)) :
    ∑ j ∈ Finset.range M, hsN (x (j + 1) - x j) = hsN (x 0) - hsN (x M) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hx' : ∀ j < m, x (j + 1) = gateCE p p' α (e j) (x j) := fun j hj => hx j (by omega)
    rw [Finset.sum_range_succ, ih hx']
    have h := hsN_pythagoras (isCondExp_gateCE p p' α (e m)) (x m)
    rw [← hx m (by omega)] at h
    rw [hsN_sub_comm]
    linarith

/-- `‖(I − P_i) x_M‖` is at most the sum of the increments at later gates touching `i`. -/
theorem hsNorm_le_sum_incr (M : ℕ) (e : ℕ → Edge n)
    (x : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hx : ∀ j < M, x (j + 1) = gateCE p p' α (e j) (x j)) (i : ℕ) (hi : i < M) :
    hsNorm (x M - gateCE p p' α (e i) (x M)) ≤
      ∑ j ∈ Finset.range M, if i < j ∧ Touches (e i) (e j) then hsNorm (x (j + 1) - x j) else 0 := by
  have hP := isCondExp_gateCE (q := q) p p' α (e i)
  have key : ∀ m, i + 1 ≤ m → m ≤ M → hsNorm (x m - gateCE p p' α (e i) (x m)) ≤
      ∑ j ∈ Finset.range m, if i < j ∧ Touches (e i) (e j) then hsNorm (x (j + 1) - x j) else 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      have h0 : x (i + 1) - gateCE p p' α (e i) (x (i + 1)) = 0 := by
        rw [hx i hi, hP.idem, sub_self]
      rw [h0]
      have : hsNorm (0 : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) = 0 := by
        simp [hsNorm, hsN]
      rw [this]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs
      · exact hsNorm_nonneg _
      · exact le_rfl
    | succ m hm ih =>
      intro hmM
      have ih' := ih (by omega)
      have hxm := hx m (by omega)
      have hQ := isCondExp_gateCE (q := q) p p' α (e m)
      rw [Finset.sum_range_succ]
      by_cases hT : Touches (e i) (e m)
      · simp only [And.intro (show i < m by omega) hT, and_self, ↓reduceIte]
        have hz : x (m + 1) - gateCE p p' α (e i) (x (m + 1)) =
            (x m - gateCE p p' α (e i) (x m)) +
              ((x (m + 1) - x m) - gateCE p p' α (e i) (x (m + 1) - x m)) := by
          rw [map_sub]
          abel
        rw [hz]
        refine (hsNorm_add_le _ _).trans ?_
        have h2 := hsNorm_le_of_hsN_le (hsN_sub_map_le hP (x (m + 1) - x m))
        linarith
      · simp only [hT, and_false, ↓reduceIte, add_zero]
        have hz : x (m + 1) - gateCE p p' α (e i) (x (m + 1)) =
            gateCE p p' α (e m) (x m - gateCE p p' α (e i) (x m)) := by
          rw [hxm, map_sub, gateCE_comm_of_not_touches p p' α hT]
        rw [hz]
        exact (hsNorm_le_of_hsN_le (hsN_map_le hQ _)).trans ih'
  exact key M (by omega) le_rfl

/-- Cauchy–Schwarz step: one gate's `hsF` against the increments at later touching gates. -/
theorem hsF_le_card_mul (M g : ℕ) (e : ℕ → Edge n)
    (x : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hx : ∀ j < M, x (j + 1) = gateCE p p' α (e j) (x j)) (i : ℕ) (hi : i < M)
    (hc : ((Finset.range M).filter fun j => i < j ∧ Touches (e i) (e j)).card ≤ g) :
    hsF (gateCE p p' α (e i)) (x M) ≤
      g * ∑ j ∈ Finset.range M, if i < j ∧ Touches (e i) (e j) then hsN (x (j + 1) - x j) else 0 := by
  have hb := hsNorm_le_sum_incr p p' α M e x hx i hi
  rw [← Finset.sum_filter] at hb ⊢
  set S := (Finset.range M).filter fun j => i < j ∧ Touches (e i) (e j) with hS
  rw [hsF_eq (isCondExp_gateCE p p' α (e i)), ← hsNorm_sq]
  have h1 : hsNorm (x M - gateCE p p' α (e i) (x M)) ^ 2 ≤ (∑ j ∈ S, hsNorm (x (j + 1) - x j)) ^ 2 :=
    pow_le_pow_left₀ (hsNorm_nonneg _) hb 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => hsNorm (x (j + 1) - x j))
  simp only [hsNorm_sq] at h2
  have h3 : 0 ≤ ∑ j ∈ S, hsN (x (j + 1) - x j) := Finset.sum_nonneg fun _ _ => hsN_nonneg _
  have h4 : (S.card : ℝ) ≤ g := by exact_mod_cast hc
  nlinarith only [h1, h2, h3, h4]

/-- The one-pass inequality for an `ℕ`-indexed sequence of gate twirls. -/
theorem sum_hsF_le_abstract (M g : ℕ) (e : ℕ → Edge n)
    (x : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ)
    (hx : ∀ j < M, x (j + 1) = gateCE p p' α (e j) (x j))
    (hlater : ∀ i < M, ((Finset.range M).filter fun j => i < j ∧ Touches (e i) (e j)).card ≤ g)
    (hearlier : ∀ j < M, ((Finset.range M).filter fun i => i < j ∧ Touches (e j) (e i)).card ≤ g) :
    ∑ i ∈ Finset.range M, hsF (gateCE p p' α (e i)) (x M) ≤ (g : ℝ) ^ 2 * (hsN (x 0) - hsN (x M)) := by
  have h1 := sum_hsN_incr p p' α M e x hx
  have hinner : ∀ j ∈ Finset.range M,
      ∑ i ∈ Finset.range M, (if i < j ∧ Touches (e i) (e j) then hsN (x (j + 1) - x j) else 0) ≤
        g * hsN (x (j + 1) - x j) := by
    intro j hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range M).filter fun i => i < j ∧ Touches (e i) (e j)).card ≤ g := by
      have : ((Finset.range M).filter fun i => i < j ∧ Touches (e i) (e j)) =
          ((Finset.range M).filter fun i => i < j ∧ Touches (e j) (e i)) :=
        Finset.filter_congr fun i _ => and_congr_right fun _ => touches_comm
      rw [this]
      exact hearlier j (Finset.mem_range.1 hj)
    have : ((Finset.filter (fun i => i < j ∧ Touches (e i) (e j)) (Finset.range M)).card : ℝ) ≤ g := by
      exact_mod_cast hcard
    exact mul_le_mul_of_nonneg_right this (hsN_nonneg _)
  calc ∑ i ∈ Finset.range M, hsF (gateCE p p' α (e i)) (x M)
      ≤ ∑ i ∈ Finset.range M, (g : ℝ) * ∑ j ∈ Finset.range M,
          (if i < j ∧ Touches (e i) (e j) then hsN (x (j + 1) - x j) else 0) :=
        Finset.sum_le_sum fun i hi =>
          hsF_le_card_mul p p' α M g e x hx i (Finset.mem_range.1 hi) (hlater i (Finset.mem_range.1 hi))
    _ = (g : ℝ) * ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range M,
          (if i < j ∧ Touches (e i) (e j) then hsN (x (j + 1) - x j) else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (g : ℝ) * ∑ j ∈ Finset.range M, (g : ℝ) * hsN (x (j + 1) - x j) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (Nat.cast_nonneg _)
    _ = (g : ℝ) ^ 2 * (hsN (x 0) - hsN (x M)) := by
        rw [← Finset.mul_sum, h1]
        ring

/-- **One pass of a sweep.** If every gate of `l` touches at most `g` later and at most `g` earlier gates of `l`, then
`Σ_i hsF P_{l_i} y ≤ g² (‖X‖² − ‖y‖²)` for `y = chanList l X`. -/
theorem sum_hsF_chanList_le_aux (e0 : Edge n) {g : ℕ} {l : List (Edge n)}
    (hl : ∀ i : Fin l.length,
      (Finset.univ.filter fun j : Fin l.length => i < j ∧ Touches (l.get i) (l.get j)).card ≤ g ∧
      (Finset.univ.filter fun j : Fin l.length => j < i ∧ Touches (l.get i) (l.get j)).card ≤ g)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∑ i : Fin l.length, hsF (gateCE p p' α (l.get i)) (chanList p p' α l X) ≤
      (g : ℝ) ^ 2 * (hsN X - hsN (chanList p p' α l X)) := by
  let e : ℕ → Edge n := fun j => l.getD j e0
  let x : ℕ → Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ := fun j => chanList p p' α (l.take j) X
  have he : ∀ j (hj : j < l.length), e j = l.get ⟨j, hj⟩ := by
    intro j hj
    simp [e, hj]
  have hx : ∀ j < l.length, x (j + 1) = gateCE p p' α (e j) (x j) := by
    intro j hj
    simp only [x]
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, chanList_append, he j hj]
    simp
  have hxM : x l.length = chanList p p' α l X := by simp [x]
  have hx0 : x 0 = X := by simp [x]
  have hlater : ∀ i < l.length,
      ((Finset.range l.length).filter fun j => i < j ∧ Touches (e i) (e j)).card ≤ g := by
    intro i hi
    calc _ = (Finset.univ.filter fun j : Fin l.length => (fun j' => i < j' ∧ Touches (e i) (e j')) j.val).card :=
          (card_filter_fin_eq _ _).symm
      _ = (Finset.univ.filter fun j : Fin l.length =>
            (⟨i, hi⟩ : Fin l.length) < j ∧ Touches (l.get ⟨i, hi⟩) (l.get j)).card := by
          refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
          simp only [Fin.lt_def, he i hi, he j.val j.2]
      _ ≤ g := (hl ⟨i, hi⟩).1
  have hearlier : ∀ j < l.length,
      ((Finset.range l.length).filter fun i => i < j ∧ Touches (e j) (e i)).card ≤ g := by
    intro j hj
    calc _ = (Finset.univ.filter fun i : Fin l.length => (fun i' => i' < j ∧ Touches (e j) (e i')) i.val).card :=
          (card_filter_fin_eq _ _).symm
      _ = (Finset.univ.filter fun i : Fin l.length =>
            i < (⟨j, hj⟩ : Fin l.length) ∧ Touches (l.get ⟨j, hj⟩) (l.get i)).card := by
          refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
          simp only [Fin.lt_def, he j hj, he i.val i.2]
      _ ≤ g := (hl ⟨j, hj⟩).2
  have hsum : ∑ i : Fin l.length, hsF (gateCE p p' α (l.get i)) (chanList p p' α l X) =
      ∑ i ∈ Finset.range l.length, hsF (gateCE p p' α (e i)) (x l.length) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => hsF (gateCE p p' α (e i)) (x l.length))]
    exact Finset.sum_congr rfl fun i _ => by rw [he i.val i.2, hxM]
  have := sum_hsF_le_abstract p p' α l.length g e x hx hlater hearlier
  rw [hsum, hxM]
  rw [hx0, hxM] at this
  exact this

/-- **One pass of a sweep.** If every gate of `l` touches at most `g` later and at most `g` earlier gates of `l`, then
`Σ_i hsF P_{l_i} y ≤ g² (‖X‖² − ‖y‖²)` for `y = chanList l X`. -/
theorem sum_hsF_chanList_le {g : ℕ} {l : List (Edge n)}
    (hl : ∀ i : Fin l.length,
      (Finset.univ.filter fun j : Fin l.length => i < j ∧ Touches (l.get i) (l.get j)).card ≤ g ∧
      (Finset.univ.filter fun j : Fin l.length => j < i ∧ Touches (l.get i) (l.get j)).card ≤ g)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    ∑ i : Fin l.length, hsF (gateCE p p' α (l.get i)) (chanList p p' α l X) ≤
      (g : ℝ) ^ 2 * (hsN X - hsN (chanList p p' α l X)) := by
  cases l with
  | nil => simp
  | cons e0 l' => exact sum_hsF_chanList_le_aux p p' α e0 hl X

/-- **One pass of a `g`-sweep on `ker E`**: `‖chanList T X‖² ≤ sweepRate g Δ ‖X‖²` when `E X = 0`. -/
theorem hsN_chanList_le_of_haarCE_eq_zero {k g : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hg : 1 ≤ g) (hn : 2 ≤ n) {T : List (Edge n)} (hT : IsGSweep g T)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    hsN (chanList p p' α T X) ≤ sweepRate g Δ * hsN X := by
  have hy : haarCE p p' α (chanList p p' α T X) = 0 := by rw [haarCE_chanList, hX]
  have hF : hsF (haarCE p p' α) (chanList p p' α T X) = hsN (chanList p p' α T X) := by
    rw [hsF_eq (isCondExp_haarCE p p' α), hy, sub_zero]
  have h1 := treeGap_haarCE p p' α hΔ hgap hr hpk hn hT.1 (chanList p p' α T X)
  have h2 := sum_hsF_chanList_le p p' α hT.2 X
  rw [hF] at h1
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hG : (0 : ℝ) < (g : ℝ) ^ 2 := by positivity
  have hrate : sweepRate g Δ = (g : ℝ) ^ 2 / (Δ ^ 2 / 2 + (g : ℝ) ^ 2) := by
    unfold sweepRate
    field_simp
    ring
  have hD : (0 : ℝ) < Δ ^ 2 / 2 + (g : ℝ) ^ 2 := by positivity
  rw [hrate, div_mul_eq_mul_div, le_div_iff₀ hD]
  nlinarith only [h1, h2]

/-- **`s` passes of a `g`-sweep**: `‖chanList (T^s) X − E X‖² ≤ sweepRate g Δ ^ s ‖X‖²` for every `X`. -/
theorem hsN_sweeps_sub_haarCE_le {k g : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ)
    (hr : 1 ≤ p + p') (hpk : p + p' ≤ k) (hg : 1 ≤ g) (hn : 2 ≤ n) {T : List (Edge n)} (hT : IsGSweep g T)
    (s : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α (List.replicate s T).flatten X - haarCE p p' α X) ≤ sweepRate g Δ ^ s * hsN X := by
  have hr0 : 0 ≤ sweepRate g Δ := by unfold sweepRate; positivity
  induction s generalizing X with
  | zero =>
    simpa using hsN_sub_map_le (isCondExp_haarCE p p' α) X
  | succ s ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, chanList_append]
    set Y := chanList p p' α (List.replicate s T).flatten X with hY
    have hE : haarCE p p' α Y = haarCE p p' α X := by rw [hY, haarCE_chanList]
    have hW : haarCE p p' α (Y - haarCE p p' α Y) = 0 := by
      rw [map_sub, (isCondExp_haarCE (q := q) p p' α).idem, sub_self]
    have h1 := hsN_chanList_le_of_haarCE_eq_zero p p' α hΔ hgap hr hpk hg hn hT hW
    have h2 := ih X
    rw [← hE] at h2
    have h3 : chanList p p' α T Y - haarCE p p' α X =
        chanList p p' α T (Y - haarCE p p' α Y) := by
      rw [map_sub, chanList_haarCE, hE]
    rw [h3, pow_succ, mul_comm (sweepRate g Δ ^ s)]
    calc _ ≤ sweepRate g Δ * hsN (Y - haarCE p p' α Y) := h1
      _ ≤ sweepRate g Δ * (sweepRate g Δ ^ s * hsN X) := mul_le_mul_of_nonneg_left h2 hr0
      _ = _ := by ring

end StrongKDesign
