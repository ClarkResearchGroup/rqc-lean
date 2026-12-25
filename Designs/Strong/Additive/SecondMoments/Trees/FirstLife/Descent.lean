import Designs.Strong.Additive.SecondMoments.Trees.FirstLife.DescentPath

/-!
# Descent: from established sites of height `h` up the tree

Setting: `T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`, `1000 ≤ d`. The chain of a site `z` runs along an
i.i.d. word of own gates of `z` (law `ownW q root par z`); `pathOf root par z γ {z}` is its path from `{z}`.

## Main definitions (namespace `StrongDesign`)

* `descentGood root par z ℓ h`: every child `c` of `z` has at least `ℓ` own gates in the window `[E_z, E_z + M')`
  of the word (`E_z = #(ownEdges root par z)`, `h : E_z + M' ≤ L`).

## Main results

* `IsDaryTree.firstLife_descent` (**first life in usable form**): if the attempts `S c` of the children succeed
  with probability `≥ 3/5`, then with probability at least `31/50 - d exp (-(δ² ρ M' / 2))` some child `c` has an
  attempt `γ' ∈ S c` whose own chain from `{c}` is contained, step by step, in the chain of `z` at times `≤ L`.
* `IsDaryTree.descent` (**descent**): if every site of height `h` is established (`estBy … h`) by step `b 0` on its
  own chain with probability `≥ 3/5`, and the budgets `b i` grow as in `hstep`, then a site `x` of height `h + i`
  has, with probability at least `31/50 - ε` (`3/5` for `i = 0`), a descendant `w` of height `h` (`par^[i] w = x`)
  established by step `b i` along the chain of `x`.

Proof of the first life: in the interleaved model (`IsDaryTree.sum_firstW_rt`), `FirstSucc S E_z` (probability
`≥ 31/50`, `IsDaryTree.firstLife_ge`) together with `descentGood` gives the event pathwise
(`IsDaryTree.firstSucc_good_descent`: the block of the seeded child is read completely by time `L`, and the restart
containment `IsDaryTree.localRun_childBlock_descent` applies); the complement of `descentGood` has probability at most
`d exp (-(δ² ρ M' / 2))` (Chernoff `IsDaryTree.wordProb_window_descent` and a union bound over the `d` children).
The descent is an induction on `i` that applies the first life at `x` with the attempts
`S c = {γ' | some w of height h below c is established by b i along the chain of c}` and transfers the
establishment with `estBy_emb_descent`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- Every child of `z` has at least `ℓ` own gates in the window `[E_z, E_z + M')` of the word. -/
def descentGood (root : Fin n) (par : Fin n → Fin n) (z : Fin n) {L M' : ℕ} (ℓ : ℕ)
    (h : #(ownEdges root par z) + M' ≤ L) : Set (Fin L → OwnGate root par z) :=
  {ω | ∀ c ∈ daryChildren root par z,
    ℓ ≤ Rqc.letterCount (descentGates root par z c) (Rqc.blockAt ω #(ownEdges root par z) h)}

/-- **Pathwise.** On `FirstSucc S E_z` and `descentGood`, some child `c` has an attempt in `S c` whose own chain
from `{c}` is contained, step by step, in the chain of `z` at times `≤ L`. -/
theorem IsDaryTree.firstSucc_good_descent (T : IsDaryTree d H root par ht) {z : Fin n} {L ℓ M' : ℕ}
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (hEL : #(ownEdges root par z) + M' ≤ L)
    (pat : Fin L → OwnClass root par z)
    (γ : ∀ i : OwnClass root par z, Fin (L + ℓ) → ClassGate root par z i.1)
    (hF : FirstSucc S #(ownEdges root par z) pat γ) (hG : rtOwn pat γ ∈ descentGood root par z ℓ hEL) :
    ∃ c ∈ daryChildren root par z, ∃ γ' ∈ S c, ∀ (u : ℕ) (hu : u ≤ ℓ), ∃ s ≤ L,
      localRun root par c (wordTake γ' u hu) {c} ⊆ pathOf root par z (rtOwn pat γ) {z} s := by
  obtain ⟨⟨c, hc⟩, t, htL, htE, hact, hS⟩ := hF
  refine ⟨c, hc, childBlock pat γ ⟨c, hc⟩ t, hS, fun u hu => ?_⟩
  have hg := hG c hc
  rw [T.letterCount_rtOwn_descent hc pat γ hEL] at hg
  have hadd := prefCount_add_descent pat ⟨some c, hc⟩ #(ownEdges root par z) M' hEL
  have hm1 := prefCount_mono_descent pat ⟨some c, hc⟩ htE
  have hm2 := prefCount_mono_descent pat ⟨some c, hc⟩ hEL
  exact T.localRun_childBlock_descent hc pat γ htL hu (by omega) hact

/-- The complement of `descentGood` has probability at most `d exp (-(δ² ρ M' / 2))`. -/
theorem IsDaryTree.wordProb_not_good_descent (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ)
    {z : Fin n} (hz : 1 ≤ ht z) {ℓ M' L : ℕ} (hL : #(ownEdges root par z) + M' ≤ L) {δ ρ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hℓ : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M') :
    Rqc.wordProb (ownW q root par z) L (descentGood root par z ℓ hL)ᶜ ≤ d * Real.exp (-(δ ^ 2 * ρ * M' / 2)) := by
  have hπ0 := ownW_nonneg q root par z
  have hsub : (descentGood root par z ℓ hL)ᶜ ⊆ ⋃ c ∈ daryChildren root par z,
      {ω | Rqc.letterCount (descentGates root par z c) (Rqc.blockAt ω #(ownEdges root par z) hL) < ℓ} := by
    intro ω hω
    simp only [descentGood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨c, hc, h⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨c, hc, h⟩
  refine (wordProb_mono_set hπ0 hsub).trans ((Rqc.wordProb_biUnion_le hπ0 _ _).trans ?_)
  have hbound : ∀ c ∈ daryChildren root par z,
      Rqc.wordProb (ownW q root par z) L
        {ω | Rqc.letterCount (descentGates root par z c) (Rqc.blockAt ω #(ownEdges root par z) hL) < ℓ} ≤
        Real.exp (-(δ ^ 2 * ρ * M' / 2)) := by
    intro c hc
    refine (T.wordProb_window_descent hn q hc hL hδ0 hδ1 (hℓ c hc)).trans (Real.exp_le_exp.2 ?_)
    have h1 : δ ^ 2 * ρ * M' ≤ δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ c hc) (sq_nonneg δ)) (Nat.cast_nonneg _)
    linarith
  refine (sum_le_sum hbound).trans (le_of_eq ?_)
  rw [sum_const, T.card_daryChildren hz, nsmul_eq_mul]

/-- **First life in usable form.** For `1 ≤ ht z`, attempts `S c` of probability `≥ 3/5` for every child `c`,
`E_z + M' ≤ L`, `0 ≤ δ ≤ 1` and, for every child `c`, `ρ ≤ E_c / E_z` and `ℓ ≤ (1 - δ) (E_c / E_z) M'`: with
probability at least `31/50 - d exp (-(δ² ρ M' / 2))` some child `c` has an attempt `γ' ∈ S c` whose own chain from
`{c}` is contained, after each of its first `u ≤ ℓ` steps, in the chain of `z` at some time `≤ L`. -/
theorem IsDaryTree.firstLife_descent (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 1000 ≤ d) {z : Fin n} (hz : 1 ≤ ht z) {ℓ M' L : ℕ} (hL : #(ownEdges root par z) + M' ≤ L)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c))
    (hπ : ∀ c ∈ daryChildren root par z, 3 / 5 ≤ Rqc.wordProb (ownW q root par c) ℓ (S c))
    {δ ρ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hρ : ∀ c ∈ daryChildren root par z, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par z))
    (hℓ : ∀ c ∈ daryChildren root par z,
      (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par z)) * M') :
    31 / 50 - d * Real.exp (-(δ ^ 2 * ρ * M' / 2)) ≤
      Rqc.wordProb (ownW q root par z) L
        {γ | ∃ c ∈ daryChildren root par z, ∃ γ' ∈ S c, ∀ (u : ℕ) (hu : u ≤ ℓ), ∃ s ≤ L,
          localRun root par c (wordTake γ' u hu) {c} ⊆ pathOf root par z γ {z} s} := by
  set Ev : Set (Fin L → OwnGate root par z) :=
    {γ | ∃ c ∈ daryChildren root par z, ∃ γ' ∈ S c, ∀ (u : ℕ) (hu : u ≤ ℓ), ∃ s ≤ L,
      localRun root par c (wordTake γ' u hu) {c} ⊆ pathOf root par z γ {z} s}
  set G := descentGood root par z ℓ hL
  have hfirst := T.firstLife_ge hn hq hd hz (le_trans (Nat.le_add_right _ M') hL) S hπ
  have hbad := T.wordProb_not_good_descent hn q hz hL hδ0 hδ1 hρ hℓ
  have hsplit : firstLifeProb (z := z) q S #(ownEdges root par z) L ≤
      Rqc.wordProb (ownW q root par z) L Ev + Rqc.wordProb (ownW q root par z) L Gᶜ := by
    have e := T.sum_firstW_rt q z L ℓ
      (fun ω => Ev.indicator (fun _ => (1 : ℝ)) ω + Gᶜ.indicator (fun _ => (1 : ℝ)) ω)
    rw [Rqc.wordEx_add] at e
    unfold Rqc.wordProb
    rw [← e]
    unfold firstLifeProb
    refine sum_le_sum fun pat _ => sum_le_sum fun γ _ =>
      mul_le_mul_of_nonneg_left ?_ (firstW_nonneg q pat γ)
    have h0 : ∀ (A : Set (Fin L → OwnGate root par z)) (ω : Fin L → OwnGate root par z),
        0 ≤ A.indicator (fun _ => (1 : ℝ)) ω := fun A ω => indicator_one_nonneg A ω
    split_ifs with hF
    · by_cases hg : rtOwn pat γ ∈ G
      · have e1 : Ev.indicator (fun _ => (1 : ℝ)) (rtOwn pat γ) = 1 :=
          Set.indicator_of_mem (show rtOwn pat γ ∈ Ev from T.firstSucc_good_descent S hL pat γ hF hg) _
        linarith [h0 Gᶜ (rtOwn pat γ)]
      · have e1 : Gᶜ.indicator (fun _ => (1 : ℝ)) (rtOwn pat γ) = 1 :=
          Set.indicator_of_mem (show rtOwn pat γ ∈ Gᶜ from hg) _
        linarith [h0 Ev (rtOwn pat γ)]
    · linarith [h0 Ev (rtOwn pat γ), h0 Gᶜ (rtOwn pat γ)]
  linarith

/-- **Descent.** Let every site of height `h` be established (`estBy … h`) by step `b 0` on its own chain from
`{w}` with probability at least `3/5`, let the budgets satisfy `hstep`, and `ε ≤ 1/50`. Then for every `i ≤ m` and
every site `x` of height `h + i`, with probability at least `31/50 - ε` (`3/5` for `i = 0`) the chain of `x` from
`{x}` has, by step `b i`, established a descendant `w` of height `h` with `par^[i] w = x`. -/
theorem IsDaryTree.descent (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    (hd : 1000 ≤ d) {h m : ℕ} {b : ℕ → ℕ} {ε : ℝ}
    (h0 : ∀ w, ht w = h → 3 / 5 ≤ Rqc.wordProb (ownW q root par w) (b 0)
      {γ | estBy root par d h w (pathOf root par w γ {w}) (b 0)})
    (hstep : ∀ i < m, ∀ x, ht x = h + i + 1 → ∃ (M' : ℕ) (δ ρ : ℝ), 0 ≤ δ ∧ δ ≤ 1 ∧
      (∀ c ∈ daryChildren root par x, ρ ≤ (#(ownEdges root par c) : ℝ) / #(ownEdges root par x) ∧
        (b i : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par x)) * M') ∧
      d * Real.exp (-(δ ^ 2 * ρ * M' / 2)) ≤ ε ∧ #(ownEdges root par x) + M' ≤ b (i + 1))
    (hε : ε ≤ 1 / 50) :
    ∀ i ≤ m, ∀ x, ht x = h + i →
      (if i = 0 then (3 / 5 : ℝ) else 31 / 50 - ε) ≤ Rqc.wordProb (ownW q root par x) (b i)
        {γ | ∃ w, ht w = h ∧ par^[i] w = x ∧ estBy root par d h w (pathOf root par x γ {x}) (b i)} := by
  intro i
  induction i with
  | zero =>
    intro _ x hx
    simp only [↓reduceIte]
    have hx' : ht x = h := by simpa using hx
    refine (h0 x hx').trans (wordProb_mono_set (ownW_nonneg q root par x) ?_)
    intro γ hγ
    exact ⟨x, hx', rfl, hγ⟩
  | succ i ih =>
    intro hi x hx
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    obtain ⟨M', δ, ρ, hδ0, hδ1, hc, hexp, hb⟩ := hstep i (by omega) x (by omega)
    have hz : 1 ≤ ht x := by omega
    have hS : ∀ c ∈ daryChildren root par x, 3 / 5 ≤ Rqc.wordProb (ownW q root par c) (b i)
        {γ' | ∃ w, ht w = h ∧ par^[i] w = c ∧ estBy root par d h w (pathOf root par c γ' {c}) (b i)} := by
      intro c hcx
      have hcht : ht c = h + i := by
        have h1 := T.ht_par c (mem_daryChildren.1 hcx).1
        rw [(mem_daryChildren.1 hcx).2] at h1
        omega
      have h2 := ih (by omega) c hcht
      split_ifs at h2
      · exact h2
      · linarith
    have hA := T.firstLife_descent hn hq hd hz hb
      (fun c => {γ' : Fin (b i) → OwnGate root par c |
        ∃ w, ht w = h ∧ par^[i] w = c ∧ estBy root par d h w (pathOf root par c γ' {c}) (b i)}) hS hδ0 hδ1 (fun c hc' => (hc c hc').1)
      (fun c hc' => (hc c hc').2)
    refine le_trans (by linarith) (hA.trans (wordProb_mono_set (ownW_nonneg q root par x) ?_))
    rintro γ ⟨c, hcx, γ', ⟨w, hw, hwc, hest⟩, hsub⟩
    refine ⟨w, hw, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hwc]
      exact (mem_daryChildren.1 hcx).2
    · refine estBy_emb_descent root par d (P₁ := pathOf root par c γ' {c}) (fun u hu => ?_) h w hest
      obtain ⟨s, hs, hsub'⟩ := hsub u hu
      exact ⟨s, hs, by rw [pathOf_eq γ' {c} hu]; exact hsub'⟩

end StrongDesign
