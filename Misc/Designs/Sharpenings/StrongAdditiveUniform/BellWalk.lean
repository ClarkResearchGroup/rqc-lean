import Misc.Designs.Sharpenings.MatchingStrongAdditive.BellCap
import Misc.Designs.Sharpenings.MatchingsHoles.Layer
import Misc.Designs.Sharpenings.StrongAdditiveUniform.PairOneGate
import Misc.Designs.Sharpenings.StrongAdditiveUniform.SiteLaw

/-!
# Bell weights under many steps of a random circuit

`P(S)` is the weight of the maximally entangled state of one pair of copies on the sites of `S`. Suppose that `P(S) ≤ β^|S|`
at the start, with `1/2 ≤ β < 1`, and that in one step some gate has exactly one end in `S` with probability at least `c₀`
whenever `1 ≤ |S| ≤ n/2`.

## Main results

* **`bell_iterate_le`**: after `a` steps `P(S) ≤ q^(-2|S|) + (1 - (1 - β) c₀ / 5)^a + β^(n/2)` (in units of the trace);
* `split_matchSL`: for one random perfect matching `c₀ = 1/2`;
* `split_pairSL`: for one gate on a random pair `c₀ = 1/n`;
* `iterate_matchSL`, `iterate_pairSL`: the iterated channels are `matchOut` and `annChanW`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.UnifAdd

open StrongDesign MatchWeak MatchAdd

variable {n q r r' p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Some gate of the list has exactly one end in `S`. -/
def Splits (l : List (Edge n)) (S : Finset (Fin n)) : Prop := ∃ e ∈ l, ¬ (e.1.1 ∈ S ↔ e.1.2 ∈ S)

/-! ## The excess over the maximally mixed state -/

/-- The excess of the start bound `β^|S|` over the value `q^(-2|S|)` of the maximally mixed state. -/
def bellExcess (q : ℕ) (β : ℝ) (S : Finset (Fin n)) : ℝ := β ^ S.card - bellU q S

theorem bellU_nonneg' (q : ℕ) (S : Finset (Fin n)) : 0 ≤ bellU q S := by
  unfold bellU
  positivity

theorem bellExcess_nonneg (hq : 2 ≤ q) {β : ℝ} (hβ : 1 / 2 ≤ β) (S : Finset (Fin n)) : 0 ≤ bellExcess q β S := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (((q : ℝ)) ^ 2)⁻¹ ≤ β := by
    have h4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq' 2
      norm_num at h
      exact h
    have h5 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    norm_num at h5
    linarith only [h5, hβ]
  have h2 : bellU q S = ((((q : ℝ)) ^ 2)⁻¹) ^ S.card := by
    unfold bellU
    rw [inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [bellExcess, h2, sub_nonneg]
  exact pow_le_pow_left₀ (inv_nonneg.2 (sq_nonneg _)) h1 _

theorem bellExcess_le_pow (q : ℕ) (β : ℝ) (S : Finset (Fin n)) : bellExcess q β S ≤ β ^ S.card :=
  sub_le_self _ (bellU_nonneg' q S)

theorem bellExcess_of_card_eq_zero (q : ℕ) (β : ℝ) {S : Finset (Fin n)} (h : S.card = 0) : bellExcess q β S = 0 := by
  rw [bellExcess, bellU, h]
  simp

/-- The scalar inequality behind one gate. -/
theorem splitScalar_le {Q β : ℝ} (hQ : 4 ≤ Q) (hβ : 1 / 2 ≤ β) (hβ1 : β ≤ 1) :
    1 + Q * β ^ 2 ≤ (Q + 1) * (1 - (1 - β) / 5) * β := by
  have h1 : 4 * (1 / 2) ≤ Q * β := mul_le_mul hQ hβ (by norm_num) (by linarith only [hQ])
  have h2 : 0 ≤ (1 - β) * (4 * (Q * β) - β - 5) :=
    mul_nonneg (by linarith only [hβ1]) (by linarith only [h1, hβ1])
  linear_combination h2 / 5

/-- **One gate that splits `A`** contracts the excess. -/
theorem bellExcess_split_le (hq : 2 ≤ q) {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) {Am Ap A : Finset (Fin n)}
    (ham : Am.card + 1 = A.card) (hap : Ap.card = A.card + 1) :
    ((q : ℝ) ^ 2 + 1)⁻¹ * bellExcess q β Am + (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * bellExcess q β Ap ≤
      (1 - (1 - β) / 5) * bellExcess q β A := by
  have hu := bellU_eq_of_card (by omega : 1 ≤ q) ham hap
  have hQ : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast hq : (2 : ℝ) ≤ q) 2
    norm_num at h
    exact h
  have h0 : 0 ≤ (1 - β) / 5 := by linarith only [hβ1]
  have hb : 0 ≤ (1 - β) / 5 * bellU q A := mul_nonneg h0 (bellU_nonneg' q A)
  have hs := splitScalar_le hQ hβ hβ1.le
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have key : ((q : ℝ) ^ 2 + 1)⁻¹ * β ^ Am.card + (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) * β ^ Ap.card ≤
      (1 - (1 - β) / 5) * β ^ A.card := by
    have hQ0 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
    rw [hap, ← ham]
    have h := mul_le_mul_of_nonneg_left hs (mul_nonneg (inv_nonneg.2 hQ0.le) (pow_nonneg hβ0 Am.card))
    have ht : ((q : ℝ) ^ 2 + 1)⁻¹ * ((q : ℝ) ^ 2 + 1) = 1 := inv_mul_cancel₀ hQ0.ne'
    rw [div_eq_mul_inv]
    refine le_of_eq_of_le ?_ (h.trans_eq ?_)
    · ring
    · linear_combination (β ^ Am.card * (1 - (1 - β) / 5) * β) * ht
  unfold bellExcess
  linear_combination key + hb - hu

/-! ## A list of gates -/

/-- The bound `P(A) ≤ q^(-2|A|) + lam · excess + μ`, for all sets `A`. -/
def BellBound (lam μ β : ℝ) (i : Fin (r + 1)) (j : Fin (r' + 1)) (y : SecOp n q (r + 1) (r' + 1) Unit) : Prop :=
  ∀ A : Finset (Fin n), (latPair Unit A i j * y).trace.re ≤ (bellU q A + (lam * bellExcess q β A + μ)) * y.trace.re

open Classical in
/-- A list of gates keeps the bound, and a gate that splits `S` improves it at `S`. -/
theorem bell_chanList_le (hq : 2 ≤ q) {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) {lam μ : ℝ} (hlam : 0 ≤ lam)
    {y : SecOp n q (r + 1) (r' + 1) Unit} (hy : 0 ≤ y.trace.re) {i : Fin (r + 1)} {j : Fin (r' + 1)}
    (h : BellBound lam μ β i j y) (l : List (Edge n)) (S : Finset (Fin n)) :
    (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit l y).trace.re ≤
      (bellU q S + ((if Splits l S then 1 - (1 - β) / 5 else 1) * (lam * bellExcess q β S) + μ)) * y.trace.re := by
  have hc : 0 ≤ (1 - β) / 5 := by linarith only [hβ1]
  induction l using List.reverseRecOn generalizing S with
  | nil =>
    have hn : ¬ Splits ([] : List (Edge n)) S := by simp [Splits]
    rw [ite_eq_right hn, one_mul]
    exact h S
  | append_singleton l f ih =>
    have weak : ∀ A : Finset (Fin n), (latPair Unit A i j * chanList (r + 1) (r' + 1) Unit l y).trace.re ≤
        (bellU q A + (lam * bellExcess q β A + μ)) * y.trace.re := by
      intro A
      refine (ih A).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (add_le_add ?_ le_rfl)) hy)
      refine mul_le_of_le_one_left (mul_nonneg hlam (bellExcess_nonneg hq hβ A)) ?_
      split_ifs
      · linarith only [hc]
      · exact le_rfl
    have hl : chanList (r + 1) (r' + 1) Unit (l ++ [f]) y =
        gateCE (r + 1) (r' + 1) Unit f (chanList (r + 1) (r' + 1) Unit l y) := by
      rw [chanList_append, chanList_cons, chanList_nil]
    rw [hl]
    by_cases hm : f.1.1 ∈ S ↔ f.1.2 ∈ S
    · have hs : Splits (l ++ [f]) S ↔ Splits l S := by
        unfold Splits
        constructor
        · rintro ⟨e, he, h'⟩
          rcases List.mem_append.1 he with he | he
          · exact ⟨e, he, h'⟩
          · rw [List.mem_singleton.1 he] at h'
            exact absurd hm h'
        · rintro ⟨e, he, h'⟩
          exact ⟨e, List.mem_append_left _ he, h'⟩
      rw [re_trace_latPair_gate_same hq f hm]
      simp only [hs]
      exact ih S
    · have hs : Splits (l ++ [f]) S := ⟨f, List.mem_append_right _ (List.mem_singleton_self f), hm⟩
      rw [ite_eq_left hs]
      obtain ⟨Am, Ap, ham, hap, -, hv⟩ :=
        re_trace_latPair_gate_cross hq f hm i j (chanList (r + 1) (r' + 1) Unit l y)
      have q0 : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
      have c1 := mul_le_mul_of_nonneg_left (weak Am) (inv_nonneg.2 q0.le)
      have c2 := mul_le_mul_of_nonneg_left (weak Ap) (div_nonneg (sq_nonneg (q : ℝ)) q0.le)
      have ht : ((q : ℝ) ^ 2 + 1)⁻¹ * ((q : ℝ) ^ 2 + 1) = 1 := inv_mul_cancel₀ q0.ne'
      have hu := bellU_eq_of_card (by omega : 1 ≤ q) ham hap
      have he := mul_le_mul_of_nonneg_left (bellExcess_split_le hq hβ hβ1 ham hap) hlam
      have he' := mul_le_mul_of_nonneg_right he hy
      rw [hv]
      refine (add_le_add c1 c2).trans ?_
      rw [div_eq_mul_inv] at hu he' ⊢
      linear_combination he' + y.trace.re * hu + μ * y.trace.re * ht

/-! ## One step of the law -/

open Classical in
/-- One step improves the bound at a set that is split with probability at least `c₀`. -/
theorem bell_step_le (hq : 2 ≤ q) {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) {lam μ : ℝ} (hlam : 0 ≤ lam) (L : SiteLaw n)
    {y : SecOp n q (r + 1) (r' + 1) Unit} (hy : 0 ≤ y.trace.re) {i : Fin (r + 1)} {j : Fin (r' + 1)}
    (h : BellBound lam μ β i j y) (S : Finset (Fin n)) {c₀ : ℝ}
    (hS : c₀ ≤ ∑ ω, L.wt ω * (if Splits (L.gates ω) S then 1 else 0)) :
    (latPair Unit S i j * L.ch q (r + 1) (r' + 1) Unit y).trace.re ≤
      (bellU q S + ((1 - (1 - β) / 5 * c₀) * (lam * bellExcess q β S) + μ)) * y.trace.re := by
  have hc : 0 ≤ (1 - β) / 5 := by linarith only [hβ1]
  have hE : 0 ≤ lam * bellExcess q β S := mul_nonneg hlam (bellExcess_nonneg hq hβ S)
  obtain ⟨E, hEdef⟩ : ∃ E, E = lam * bellExcess q β S := ⟨_, rfl⟩
  rw [← hEdef] at hE ⊢
  have h1 : ∀ ω, L.wt ω * (latPair Unit S i j * chanList (r + 1) (r' + 1) Unit (L.gates ω) y).trace.re ≤
      L.wt ω * ((bellU q S + (E + μ)) * y.trace.re) -
        L.wt ω * (if Splits (L.gates ω) S then 1 else 0) * ((1 - β) / 5 * E * y.trace.re) := by
    intro ω
    refine (mul_le_mul_of_nonneg_left (bell_chanList_le hq hβ hβ1 hlam hy h (L.gates ω) S)
      (L.wt_nonneg ω)).trans (le_of_eq ?_)
    rw [← hEdef]
    split_ifs <;> ring
  rw [SiteLaw.re_trace_mul_ch]
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, L.wt_sum, one_mul]
  have h2 := mul_le_mul_of_nonneg_right hS (mul_nonneg (mul_nonneg hc hE) hy)
  linear_combination h2

open Classical in
/-- **The Bell weights after `a` steps.** -/
theorem bell_iterate_le {q r r' : ℕ} (hq : 2 ≤ q) {L : SiteLaw n} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hsplit : ∀ S : Finset (Fin n), 1 ≤ S.card → 2 * S.card ≤ n →
      c₀ ≤ ∑ ω, L.wt ω * (if Splits (L.gates ω) S then 1 else 0))
    {β : ℝ} (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) {y : SecOp n q (r + 1) (r' + 1) Unit} (hy : 0 ≤ y.trace.re)
    (i : Fin (r + 1)) (j : Fin (r' + 1))
    (h : ∀ S : Finset (Fin n), (latPair Unit S i j * y).trace.re ≤ β ^ S.card * y.trace.re) (a : ℕ)
    (S : Finset (Fin n)) :
    (latPair Unit S i j * (L.ch q (r + 1) (r' + 1) Unit)^[a] y).trace.re ≤
      (bellU q S + (1 - (1 - β) / 5 * c₀) ^ a + β ^ (n / 2)) * y.trace.re := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 - (1 - β) / 5 * c₀ := ⟨_, rfl⟩
  rw [← hρ]
  have hc : 0 ≤ (1 - β) / 5 := by linarith only [hβ1]
  have hc' : (1 - β) / 5 ≤ 1 := by linarith only [hβ]
  have hρ1 : ρ ≤ 1 := by
    have := mul_nonneg hc hc₀
    linarith only [this, hρ]
  have hρ0 : 0 ≤ ρ := by
    have := (mul_le_mul hc' hc₁ hc₀ zero_le_one).trans_eq (one_mul 1)
    linarith only [this, hρ]
  have hβ0 : 0 ≤ β := by linarith only [hβ]
  have hB : 0 ≤ β ^ (n / 2) := pow_nonneg hβ0 _
  have htr : ∀ a : ℕ, ((L.ch q (r + 1) (r' + 1) Unit)^[a] y).trace = y.trace := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => rw [Function.iterate_succ_apply', L.trace_ch, ih]
  have main : ∀ a : ℕ, BellBound (ρ ^ a) (β ^ (n / 2) * (1 - ρ ^ a)) β i j
      ((L.ch q (r + 1) (r' + 1) Unit)^[a] y) := by
    intro a
    induction a with
    | zero =>
      intro A
      refine (h A).trans_eq ?_
      rw [Function.iterate_zero_apply, pow_zero, bellExcess]
      ring
    | succ a ih =>
      intro A
      have ha : 0 ≤ ρ ^ a := pow_nonneg hρ0 a
      have hZ : 0 ≤ ((L.ch q (r + 1) (r' + 1) Unit)^[a] y).trace.re := by
        rw [htr]
        exact hy
      have hE := bellExcess_nonneg hq hβ A
      have hμ : β ^ (n / 2) * (1 - ρ ^ a) ≤ β ^ (n / 2) * (1 - ρ ^ (a + 1)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_of_le_one hρ0 hρ1 a.le_succ) 1) hB
      rw [Function.iterate_succ_apply', L.trace_ch]
      by_cases hsm : 1 ≤ A.card ∧ 2 * A.card ≤ n
      · have s := bell_step_le hq hβ hβ1 ha L hZ ih A (hsplit A hsm.1 hsm.2)
        rw [← hρ] at s
        refine s.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl (add_le_add (le_of_eq ?_) hμ)) hZ)
        rw [pow_succ]
        ring
      · have s := bell_step_le hq hβ hβ1 ha L hZ ih A (c₀ := 0) (Finset.sum_nonneg fun ω _ =>
          mul_nonneg (L.wt_nonneg ω) (by split_ifs <;> norm_num))
        rw [mul_zero, sub_zero, one_mul] at s
        refine s.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) hZ)
        have hbig : bellExcess q β A ≤ β ^ (n / 2) := by
          by_cases h0 : A.card = 0
          · rw [bellExcess_of_card_eq_zero q β h0]
            exact hB
          · exact (bellExcess_le_pow q β A).trans (pow_le_pow_of_le_one hβ0 hβ1.le (by omega))
        have hd : 0 ≤ ρ ^ a * (1 - ρ) * (β ^ (n / 2) - bellExcess q β A) :=
          mul_nonneg (mul_nonneg ha (sub_nonneg.2 hρ1)) (sub_nonneg.2 hbig)
        rw [pow_succ]
        linear_combination hd
  have hm := main a S
  rw [htr] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ hy)
  have ha : 0 ≤ ρ ^ a := pow_nonneg hρ0 a
  have h1 : bellExcess q β S ≤ 1 := (bellExcess_le_pow q β S).trans (pow_le_one₀ hβ0 hβ1.le)
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have h3 := mul_nonneg hB ha
  linear_combination h2 + h3

/-! ## The two circuits -/

open Classical in
/-- A random perfect matching splits a set of at most half of the sites with probability at least `1/2`. -/
theorem split_matchSL (hn : Even n) (S : Finset (Fin n)) (h1 : 1 ≤ S.card) (h2 : 2 * S.card ≤ n) :
    1 / 2 ≤ ∑ ω, (matchSL n 1).wt ω * (if Splits ((matchSL n 1).gates ω) S then 1 else 0) := by
  show 1 / 2 ≤ matchAvg n 1 fun l => if Splits l S then (1 : ℝ) else 0
  rw [matchAvg_one]
  have hn2 : 2 ≤ n := by omega
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith only [this]
  obtain ⟨x, hx⟩ := Finset.card_pos.1 h1
  have key : ∀ σ : Equiv.Perm (Fin n), 1 - ∑ y ∈ S.erase x, (if half (σ.symm x) = half (σ.symm y) then (1 : ℝ) else 0) ≤
      if Splits (matchLayer σ) S then 1 else 0 := by
    intro σ
    have h0 : ∀ y : Fin n, 0 ≤ if half (σ.symm x) = half (σ.symm y) then (1 : ℝ) else 0 := fun y => by
      split_ifs <;> norm_num
    by_cases hs : Splits (matchLayer σ) S
    · rw [ite_eq_left hs]
      exact sub_le_self _ (Finset.sum_nonneg fun y _ => h0 y)
    · rw [ite_eq_right hs, sub_nonpos]
      obtain ⟨e, he, hex⟩ := exists_mem_matchLayer hn σ x
      have hh : half (σ.symm e.1.1) = half (σ.symm e.1.2) := by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
        simp only [half, Equiv.symm_apply_apply]
        omega
      have hiff : e.1.1 ∈ S ↔ e.1.2 ∈ S := by
        by_contra hc
        exact hs ⟨e, he, hc⟩
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S.erase x, half (σ.symm x) = half (σ.symm y) := by
        rcases hex with hex | hex
        · rw [hex] at hh hiff
          exact ⟨_, Finset.mem_erase.2 ⟨fun h => e.2 (hex.trans h.symm), hiff.1 hx⟩, hh⟩
        · rw [hex] at hh hiff
          exact ⟨_, Finset.mem_erase.2 ⟨fun h => e.2 (h.trans hex.symm), hiff.2 hx⟩, hh.symm⟩
      refine le_trans ?_ (Finset.single_le_sum (fun z _ => h0 z) hy)
      rw [ite_eq_left hxy]
  refine le_trans ?_ (permAvg_mono key)
  rw [permAvg_sub, permAvg_const, permAvg_sum]
  have h3 : ∑ y ∈ S.erase x, permAvg n (fun σ => if half (σ.symm x) = half (σ.symm y) then (1 : ℝ) else 0) ≤
      ∑ _y ∈ S.erase x, 1 / ((n : ℝ) - 1) :=
    Finset.sum_le_sum fun y hy => permAvg_matched_le hn2 (Finset.mem_erase.1 hy).1
  have h4 : ((S.erase x).card : ℝ) * (1 / ((n : ℝ) - 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hn', Finset.card_erase_of_mem hx, Nat.cast_sub h1, Nat.cast_one]
    have : ((2 * S.card : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
    push_cast at this
    linarith only [this]
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  linarith only [h3, h4]

open Classical in
/-- One gate on a random pair splits a set of at most half of the sites with probability at least `1/n`. -/
theorem split_pairSL (hn : 2 ≤ n) (S : Finset (Fin n)) (h1 : 1 ≤ S.card) (h2 : 2 * S.card ≤ n) :
    1 / n ≤ ∑ ω, (pairSL hn 1).wt ω * (if Splits ((pairSL hn 1).gates ω) S then 1 else 0) := by
  have e : ∑ ω, (pairSL hn 1).wt ω * (if Splits ((pairSL hn 1).gates ω) S then (1 : ℝ) else 0) =
      pairOne n S.card * 1 := by
    rw [← sum_unifW_one S 1]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Edge n)) _ _ fun ω => ?_
    show (∏ t : Fin 1, unifW n (ω t)) * (if Splits (List.ofFn ω) S then (1 : ℝ) else 0) = unifW n (ω 0) *
      (if ((ω 0).1.1 ∈ S ∧ (ω 0).1.2 ∉ S) ∨ ((ω 0).1.1 ∉ S ∧ (ω 0).1.2 ∈ S) then 1 else 0)
    rw [Fin.prod_univ_one]
    refine congrArg _ (if_congr ?_ rfl rfl)
    have h : List.ofFn ω = [ω 0] := by simp
    rw [h]
    simp only [Splits, List.mem_singleton, exists_eq_left]
    tauto
  rw [e, mul_one, pairOne]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw : (1 : ℝ) ≤ S.card := by exact_mod_cast h1
  have hw2 : 2 * (S.card : ℝ) ≤ n := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by linarith only [hn']) (mul_pos (by linarith only [hn']) (by linarith only [hn']))]
  have h3 : (n : ℝ) ≤ S.card * (2 * ((n : ℝ) - S.card)) := by
    have h4 : 1 * (n : ℝ) ≤ S.card * (2 * ((n : ℝ) - S.card)) :=
      mul_le_mul hw (by linarith only [hw2]) (by linarith only [hn']) (by linarith only [hw])
    linarith only [h4]
  have h5 := mul_le_mul_of_nonneg_right h3 (by linarith only [hn'] : (0 : ℝ) ≤ n)
  have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linear_combination h5 + h6

theorem iterate_matchSL (a : ℕ) (X : SecOp n q p p' α) :
    ((matchSL n 1).ch q p p' α)^[a] X = matchOut p p' α n a X := by
  induction a with
  | zero => exact (matchOut_zero p p' α X).symm
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, ch_matchSL, matchOut_succ p p' α 0, matchOut_zero, matchOut_succ p p' α a]

theorem iterate_pairSL (hn : 2 ≤ n) (a : ℕ) (X : SecOp n q p p' α) :
    ((pairSL hn 1).ch q p p' α)^[a] X = annChanW p p' α (unifW n) a X := by
  induction a with
  | zero => rw [Function.iterate_zero_apply, annChanW_zero]
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, ch_pairSL, annChanW_succ, annChanW_succ, annChanW_zero]

end StrongKDesign.UnifAdd

end
