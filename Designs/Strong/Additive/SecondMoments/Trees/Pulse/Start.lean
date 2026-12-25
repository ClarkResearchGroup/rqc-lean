import Designs.Strong.Additive.SecondMoments.Trees.Active.SeedAct

/-!
# A pulse starts: second-moment bound

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Active/Act.lean`; step 2 of the seeding lemma
(`Notes/13_12_tree_upper_bound_proof.tex`, Lemma 9 and Section 10, item "Seeding through a path"). The ambient
chain is the chain of a site `r` (own-gate words of `r`, `E_r = #(ownEdges root par r) = 2 K`). A weakly good site
`w ∈ darySub par r` of height `j ≥ 1` is active at each step `t ≥ (j + 1) E_r` with probability at least
`12/25 - exp (-d / 2)` (`IsDaryTree.seed_act_off_le`). Over the `K` steps after `t₀ = (j + 1) E_r`, let `X` count
the steps at which `w` is active and the next gate is a `true` gate on the edge owned by `o` (an edge at `w`). Then
`E X ≥ (12/25 - exp (-d / 2)) p` (the next gate is independent of the past), `X ≤ S` with `S` the number of such
gates, `E S² ≤ p + p²`, and `(E X)² ≤ E X² · P (X ≠ 0)`; so `P (X ≠ 0) ≥ 1/10` for `p ≥ 4/5`.

## Main definitions (namespace `StrongDesign`)

* `seedStartAt root par r w o D t₀ t ω`: `t₀ ≤ t`, `w` is active after the first `t` gates of `ω` from `D`, and
  gate `t` is in `seedTrueOn root par r o`.

## Main results

* `seedStartAt_congr`: `seedStartAt … t` depends only on the gates at positions `≤ t`.
* `IsDaryTree.seed_start_ge` (**a pulse starts**): under `ActBig n d (t₀ + K)`, the probability over own-gate words
  of `r` of length `t₀ + K` that some `t < t₀ + K` satisfies `seedStartAt … t₀ t` is at least `1 / 10`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- A pulse start at step `t`: `t₀ ≤ t`, `w` is active after the first `t` gates of `ω` from `D`, and gate `t` is
a `true` gate on the edge owned by `o`. -/
def seedStartAt (root : Fin n) (par : Fin n → Fin n) (r w o : Fin n) (D : Finset (Fin n)) (t₀ : ℕ) {L : ℕ}
    (t : ℕ) (ω : Fin L → OwnGate root par r) : Prop :=
  ∃ h : t < L, t₀ ≤ t ∧ w ∈ localRun root par r (wordTake ω t h.le) D ∧ ω ⟨t, h⟩ ∈ seedTrueOn root par r o

theorem seedStartAt_congr (r w o : Fin n) (D : Finset (Fin n)) (t₀ : ℕ) {L : ℕ} (t : ℕ)
    (ω ω' : Fin L → OwnGate root par r) (h : ∀ s : Fin L, (s : ℕ) ≤ t → ω s = ω' s) :
    seedStartAt root par r w o D t₀ t ω ↔ seedStartAt root par r w o D t₀ t ω' := by
  have hw : ∀ h' : t < L, wordTake ω t h'.le = wordTake ω' t h'.le :=
    fun h' => funext fun j => h _ (by simp only [Fin.val_castLE]; exact j.2.le)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, hw h1 ▸ h3, h ⟨t, h1⟩ le_rfl ▸ h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, (hw h1).symm ▸ h3, (h ⟨t, h1⟩ le_rfl).symm ▸ h4⟩

theorem seed_exp_neg_half_le {d : ℝ} (hd : 1000 ≤ d) : Real.exp (-(d / 2)) ≤ 1 / 500 := by
  have h1 : d / 2 + 1 ≤ Real.exp (d / 2) := Real.add_one_le_exp _
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- The numerics of the second-moment bound. -/
theorem seed_start_numerics {p ε μ s P : ℝ} (hp : 4 / 5 ≤ p) (hε : ε ≤ 1 / 500)
    (hμ : p * (12 / 25 - ε) ≤ μ) (hs : s ≤ p + p ^ 2) (hP0 : 0 ≤ P) (h : μ ^ 2 ≤ s * P) : 1 / 10 ≤ P := by
  have hx : (239 / 500 : ℝ) ≤ 12 / 25 - ε := by linarith
  have hμ' : p * (239 / 500) ≤ μ := le_trans (mul_le_mul_of_nonneg_left hx (by linarith)) hμ
  have hμ0 : 0 ≤ p * (239 / 500) := by positivity
  have h2 : (p * (239 / 500)) ^ 2 ≤ (p + p ^ 2) * P :=
    le_trans (pow_le_pow_left₀ hμ0 hμ' 2) (le_trans h (mul_le_mul_of_nonneg_right hs hP0))
  have hp0 : 0 < p := by linarith
  have h3 : p * (239 / 500) ^ 2 ≤ (1 + p) * P := by
    have : p * ((p * (239 / 500) ^ 2) - (1 + p) * P) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- **A pulse starts.** Let `w ∈ darySub par r` have height `j ≥ 1` and be weakly good at `D`, let `o ≠ root` lie in
`darySub par r` (the edge owned by `o` is the edge of the pulse), `E_r = 2 K` and `t₀ = (j + 1) E_r`. Under
`ActBig n d (t₀ + K)`, with probability at least `1 / 10` over own-gate words of `r` of length `t₀ + K`, some step
`t < t₀ + K` is a pulse start (`seedStartAt … t₀ t`). -/
theorem IsDaryTree.seed_start_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r w o : Fin n} (hw : w ∈ darySub par r) {j : ℕ} (hj : 1 ≤ j) (hwj : ht w = j) (D : Finset (Fin n))
    (hwk : wkAt root par d 1 2 j w D) (ho : o ∈ darySub par r) (hor : o ≠ root) {K : ℕ}
    (hK : #(ownEdges root par r) = 2 * K) (hB : ActBig n d ((j + 1) * #(ownEdges root par r) + K)) :
    1 / 10 ≤ Rqc.wordProb (ownW q root par r) ((j + 1) * #(ownEdges root par r) + K)
      {ω | ∃ t, t < (j + 1) * #(ownEdges root par r) + K ∧
        seedStartAt root par r w o D ((j + 1) * #(ownEdges root par r)) t ω} := by
  have htE : ∀ i : ℕ, (j + 1) * #(ownEdges root par r) ≤ (j + 1) * #(ownEdges root par r) + i :=
    fun i => Nat.le_add_right _ _
  generalize ht₀ : (j + 1) * #(ownEdges root par r) = t₀ at hB htE ⊢
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  have hd : (1000 : ℝ) ≤ d := by exact_mod_cast hB.1
  have hε := seed_exp_neg_half_le hd
  -- the mass of a pulse-start gate
  have hKpos : 0 < K := by have := (T.ownEdges_nonempty hn r).card_pos; omega
  have haK : (∑ x ∈ seedTrueOn root par r o, ownW q root par r x) * K = coefP q := by
    rw [T.seed_mass_trueOn q ho hor, hK]
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    push_cast
    field_simp
  set a := ∑ x ∈ seedTrueOn root par r o, ownW q root par r x with ha
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => hπ0 x
  -- the activity sets and the count `X`
  let Sa : Fin K → Set (Fin (t₀ + K) → OwnGate root par r) := fun i =>
    {ω | w ∈ localRun root par r (wordTake ω (t₀ + i) (by omega)) D}
  let g : Fin K → (Fin (t₀ + K) → OwnGate root par r) → ℝ := fun i ω =>
    if ω ⟨t₀ + i, by omega⟩ ∈ seedTrueOn root par r o then 1 else 0
  let X : (Fin (t₀ + K) → OwnGate root par r) → ℝ := fun ω =>
    ∑ i : Fin K, (Sa i).indicator (fun _ => (1 : ℝ)) ω * g i ω
  let S : (Fin (t₀ + K) → OwnGate root par r) → ℝ := fun ω =>
    (Rqc.letterCount (seedTrueOn root par r o) (Rqc.wordWindow (T := t₀) (m := K) t₀ le_rfl ω) : ℝ)
  have hg0 : ∀ i ω, 0 ≤ g i ω := fun i ω => by simp only [g]; split_ifs <;> norm_num
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω =>
    sum_nonneg fun i _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hg0 i ω)
  have hXS : ∀ ω, X ω ≤ S ω := by
    intro ω
    simp only [X, S, Rqc.letterCount_eq_sum]
    refine sum_le_sum fun i _ => ?_
    calc (Sa i).indicator (fun _ => (1 : ℝ)) ω * g i ω ≤ 1 * g i ω :=
          mul_le_mul_of_nonneg_right (Set.indicator_le_self' (fun _ _ => zero_le_one) _) (hg0 i ω)
      _ = _ := by rw [one_mul]; rfl
  -- first moment
  have hterm : ∀ i : Fin K, Rqc.wordEx (ownW q root par r) (t₀ + K)
      (fun ω => (Sa i).indicator (fun _ => (1 : ℝ)) ω * g i ω) =
        Rqc.wordProb (ownW q root par r) (t₀ + K) (Sa i) * a := by
    intro i
    have h := Rqc.wordEx_mul_of_dep hπ1 {s : Fin (t₀ + K) | (s : ℕ) < t₀ + i}
      (fun ω => (Sa i).indicator (fun _ => (1 : ℝ)) ω) ?_ (e := fun _ : Fin 1 => ⟨t₀ + i, by omega⟩)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => lt_irrefl (t₀ + (i : ℕ)))
      (fun η => if η 0 ∈ seedTrueOn root par r o then 1 else 0)
    · rw [show (fun ω => (Sa i).indicator (fun _ => (1 : ℝ)) ω * g i ω) = _ from rfl, h]
      congr 1
      rw [Rqc.wordEx_succ]
      simp only [Fin.cons_zero, Rqc.wordEx_const hπ1]
      rw [Rqc.sum_mul_ite_mem hπ1]
      ring
    · intro ω ω' hω
      have hwt : wordTake ω (t₀ + i) (by omega) = wordTake ω' (t₀ + i) (by omega) :=
        funext fun s => hω _ (by simp only [Set.mem_ofPred_eq, Fin.val_castLE]; exact s.2)
      simp only [Sa, Set.indicator_apply, Set.mem_ofPred_eq, hwt]
  have hact : ∀ i : Fin K, 1 - (13 / 25 + Real.exp (-((d : ℝ) / 2))) ≤
      Rqc.wordProb (ownW q root par r) (t₀ + K) (Sa i) := by
    intro i
    have h1 := T.seed_act_off_le hn hq hB hw hj hwj D hwk (t := t₀ + i) (by omega) (by rw [ht₀]; exact htE i)
    have h2 := Rqc.wordProb_compl hπ1 (Sa i)
    have h3 : (Sa i)ᶜ = {γ | w ∉ localRun root par r (wordTake γ (t₀ + i) (by omega)) D} := by
      ext γ
      simp [Sa]
    rw [h3] at h2
    linarith
  have hEX : coefP q * (12 / 25 - Real.exp (-((d : ℝ) / 2))) ≤ Rqc.wordEx (ownW q root par r) (t₀ + K) X := by
    simp only [X]
    rw [Rqc.wordEx_sum]
    simp only [hterm]
    calc coefP q * (12 / 25 - Real.exp (-((d : ℝ) / 2)))
        = ∑ _i : Fin K, (1 - (13 / 25 + Real.exp (-((d : ℝ) / 2)))) * a := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← haK]
          ring
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hact i) ha0
  -- second moment
  have hES : Rqc.wordEx (ownW q root par r) (t₀ + K) (fun ω => S ω ^ 2) ≤ coefP q + coefP q ^ 2 := by
    have h := Rqc.wordEx_comp_injective hπ1 (Rqc.winIdx_injective (T := t₀) (m := K) t₀ le_rfl)
      (fun η => (Rqc.letterCount (seedTrueOn root par r o) η : ℝ) ^ 2)
    have h' : Rqc.wordEx (ownW q root par r) (t₀ + K) (fun ω => S ω ^ 2) =
        Rqc.wordEx (ownW q root par r) K (fun η => (Rqc.letterCount (seedTrueOn root par r o) η : ℝ) ^ 2) :=
      h
    rw [h', Rqc.seed_wordEx_letterCount_sq hπ1, ← ha, ← haK]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith [mul_nonneg (mul_nonneg ha0 ha0) hK0]
  have hCS := Rqc.seed_wordEx_sq_le hπ0 X
  have hX2 : Rqc.wordEx (ownW q root par r) (t₀ + K) (fun ω => X ω ^ 2) ≤
      Rqc.wordEx (ownW q root par r) (t₀ + K) (fun ω => S ω ^ 2) :=
    Rqc.wordEx_mono hπ0 fun ω => pow_le_pow_left₀ (hX0 ω) (hXS ω) 2
  have hhit : Rqc.wordProb (ownW q root par r) (t₀ + K) {ω | X ω ≠ 0} ≤
      Rqc.wordProb (ownW q root par r) (t₀ + K)
        {ω | ∃ t, t < t₀ + K ∧ seedStartAt root par r w o D t₀ t ω} := by
    refine wordProb_mono_set hπ0 fun ω hω => ?_
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hω
    have hA : ω ∈ Sa i := by
      by_contra hc
      rw [Set.indicator_of_notMem hc, zero_mul] at hi
      exact hi rfl
    have hB' : ω ⟨t₀ + i, by omega⟩ ∈ seedTrueOn root par r o := by
      by_contra hc
      simp only [g, ite_eq_right hc, mul_zero] at hi
      exact hi rfl
    exact ⟨t₀ + i, by omega, by omega, Nat.le_add_right _ _, hA, hB'⟩
  have hP0 := Rqc.wordProb_nonneg hπ0 {ω : Fin (t₀ + K) → OwnGate root par r | X ω ≠ 0}
  have hEX0 : 0 ≤ coefP q * (12 / 25 - Real.exp (-((d : ℝ) / 2))) := mul_nonneg (by linarith) (by linarith)
  have hmain : 1 / 10 ≤ Rqc.wordProb (ownW q root par r) (t₀ + K) {ω | X ω ≠ 0} :=
    seed_start_numerics hp hε hEX (hX2.trans hES) hP0 hCS
  exact hmain.trans hhit

end StrongDesign
