import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Path

/-!
# A weakly good descendant is active in the chain of an ancestor

Setting of `Act.lean`. Step 1 of the seeding lemma
(`Notes/13_12_tree_upper_bound_proof.tex`, Lemma 9 and Section 10, item "Seeding through a path"): inside the chain
of `z`, a descendant `w` runs on its own class word at its own clock
(`Designs/Strong/Additive/SecondMoments/Trees/Chain/WordSub.lean` with the family `SubFamily.single`), so the activity
lemma `IsDaryTree.act_off_le` for `w` transfers to the chain of `z` once the clock of `w` has reached `j E_w`
(Chernoff).

## Main results

* `IsDaryTree.seed_wordProb_subCount_lt_le` (Chernoff for the clock of a class of `TreeWordSub`): the probability that
  fewer than `N` of the first `t` pattern letters have the class of `F.x i` is at most
  `exp (-(δ² (E_{x i} / E_z) t / 2))` when `N ≤ (1 - δ) (E_{x i} / E_z) t`.
* `seed_sum_prod_marg`: a function of one coordinate under product weights.
* `seed_clock_arith`: the clock arithmetic with `δ = 1 / (j + 1)`.
* `IsDaryTree.seed_act_desc_off_le` (**activity of a descendant**): under `ActBig n d L`, for a descendant
  `w ≠ root` of `z` of height `j ≥ 1` that is weakly good at `D` and `(j + 1) E_z ≤ t ≤ L`, the probability over
  own-gate words of `z` of length `L` that `w` is inactive after `t` gates from `D` is at most
  `13 / 25 + exp (-d / 2)`; `IsDaryTree.seed_act_off_le`: the same for any `w ∈ darySub par z` (also `w = z`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The clock of a class (Chernoff).** -/
theorem IsDaryTree.seed_wordProb_subCount_lt_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {z : Fin n}
    (F : SubFamily par z I) (i : I) {L t : ℕ} (htL : t ≤ L) {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hN : (N : ℝ) ≤ (1 - δ) * ((#(ownEdges root par (F.x i)) : ℝ) / #(ownEdges root par z)) * t) :
    Rqc.wordProb (fun o : SubClass root par z F => subRho root par z F o.1) L
        {pat | prefCount pat (subSome F i) t < N} ≤
      Real.exp (-(δ ^ 2 * ((#(ownEdges root par (F.x i)) : ℝ) / #(ownEdges root par z)) * t / 2)) := by
  classical
  have hπ0 : ∀ o : SubClass root par z F, 0 ≤ subRho root par z F o.1 := fun o => subRho_nonneg F o.1
  have hπ1 := T.sum_subRho hn F
  have hA : ∑ x ∈ ({subSome F i} : Finset (SubClass root par z F)), subRho root par z F x.1 =
      (#(ownEdges root par (F.x i)) : ℝ) / #(ownEdges root par z) := by
    rw [sum_singleton]
    rfl
  have hset : {pat : Fin L → SubClass root par z F | prefCount pat (subSome F i) t < N} =
      {pat | Rqc.letterCount {subSome F i} (wordTake pat t htL) < N} := by
    ext pat
    simp only [Set.mem_ofPred_eq, prefCount_eq_letterCount pat _ htL]
  rw [hset]
  have h := wordProb_wordTake hπ1 htL (fun ω => Rqc.letterCount {subSome F i} ω < N)
  beta_reduce at h
  rw [h]
  refine (wordProb_mono_set hπ0 ?_).trans
    ((Rqc.wordProb_letterCount_le hπ0 hπ1 {subSome F i} t hδ0 hδ1).trans (le_of_eq ?_))
  · intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hA]
    have : (Rqc.letterCount {subSome F i} ω : ℝ) < N := by exact_mod_cast hω
    linarith
  · rw [hA]

/-- **One coordinate of a product.** -/
theorem seed_sum_prod_marg {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → Type*} [∀ p, Fintype (β p)]
    (w : ∀ p, β p → ℝ) (hw : ∀ p, ∑ x, w p x = 1) (p₀ : κ) (G : β p₀ → ℝ) :
    ∑ γ : (∀ p, β p), (∏ p, w p (γ p)) * G (γ p₀) = ∑ x, w p₀ x * G x := by
  have h := Rqc.sum_prod_comp_injective w hw (e := fun _ : Unit => p₀) (fun a b _ => Subsingleton.elim a b)
    (fun η => G (η ()))
  rw [h]
  refine Fintype.sum_equiv (Equiv.funUnique Unit (β p₀)) _ _ fun η => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]

/-- The clock arithmetic for a descendant of height `j`: with `(j + 1) E_z ≤ t` and `(j + 1) d ≤ E_w`, the Chernoff
bound with `δ = 1 / (j + 1)` covers `j E_w` gates of `w` and has exponent at least `d / 2`. -/
theorem seed_clock_arith {j Ew Ez t d : ℝ} (hj : 1 ≤ j) (hEw : 0 ≤ Ew) (hEz : 0 < Ez) (ht : (j + 1) * Ez ≤ t)
    (hd : (j + 1) * d ≤ Ew) :
    j * Ew ≤ (1 - 1 / (j + 1)) * (Ew / Ez) * t ∧ d / 2 ≤ (1 / (j + 1)) ^ 2 * (Ew / Ez) * t / 2 := by
  have hJ : 0 < j + 1 := by linarith
  have hx : (j + 1) * Ew ≤ Ew / Ez * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hEz]
    nlinarith [mul_le_mul_of_nonneg_left ht hEw]
  constructor
  · have h1 : (1 - 1 / (j + 1)) * (Ew / Ez) * t = j / (j + 1) * (Ew / Ez * t) := by
      field_simp
      ring
    rw [h1]
    calc j * Ew = j / (j + 1) * ((j + 1) * Ew) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  · have h1 : (1 / (j + 1)) ^ 2 * (Ew / Ez) * t / 2 = (Ew / Ez * t) / (2 * (j + 1) ^ 2) := by
      field_simp
    have h2 : d / 2 ≤ ((j + 1) * Ew) / (2 * (j + 1) ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd hJ.le]
    rw [h1]
    exact h2.trans (div_le_div_of_nonneg_right hx (by positivity))

/-- `E_w ≥ (j + 1) d` for `w ≠ root` of height `j ≥ 1`. -/
theorem IsDaryTree.seed_succ_mul_le_card_ownEdges (T : IsDaryTree d H root par ht) (hd : 1 ≤ d) {w : Fin n}
    (hwr : w ≠ root) {j : ℕ} (hj : 1 ≤ j) (hwj : ht w = j) : (j + 1) * d ≤ #(ownEdges root par w) := by
  show _ ≤ #(treeEdgesIn root par (darySub par w))
  rw [T.card_treeEdgesIn_darySub hwr, T.card_darySub w, hwj]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := sum_pow_ge d hd k
  nlinarith

/-- **Activity of a descendant.** Under `ActBig n d L`, let `w ≠ root` be a descendant of `z` of height `j ≥ 1`,
weakly good at `D`, and `(j + 1) E_z ≤ t ≤ L`. Over own-gate words of `z` of length `L`, `w` is inactive after
the first `t` gates from `D` with probability at most `13 / 25 + exp (-d / 2)`. -/
theorem IsDaryTree.seed_act_desc_off_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {L : ℕ}
    (hB : ActBig n d L) {z w : Fin n} (hw : w ∈ darySub par z) (hwr : w ≠ root) {j : ℕ} (hj : 1 ≤ j)
    (hwj : ht w = j) (D : Finset (Fin n)) (hwk : wkAt root par d 1 2 j w D) {t : ℕ} (htL : t ≤ L)
    (htE : (j + 1) * #(ownEdges root par z) ≤ t) :
    Rqc.wordProb (ownW q root par z) L {γ | w ∉ localRun root par z (wordTake γ t htL) D} ≤
      13 / 25 + Real.exp (-((d : ℝ) / 2)) := by
  have hd : 1000 ≤ d := hB.1
  set F := SubFamily.single hw with hF
  set s₀ : SubClass root par z F := subSome F () with hs₀
  set N := j * #(ownEdges root par w) with hN
  -- the clock of `w`
  have hpat : Rqc.wordProb (fun o : SubClass root par z F => subRho root par z F o.1) L
      {pat | prefCount pat s₀ t < N} ≤ Real.exp (-((d : ℝ) / 2)) := by
    have hEz : (0 : ℝ) < #(ownEdges root par z) := by exact_mod_cast (T.ownEdges_nonempty hn z).card_pos
    have hEw := T.seed_succ_mul_le_card_ownEdges (by omega) hwr hj hwj
    obtain ⟨ha, hb⟩ := seed_clock_arith (j := (j : ℝ)) (Ew := (#(ownEdges root par w) : ℝ))
      (Ez := (#(ownEdges root par z) : ℝ)) (t := (t : ℝ)) (d := (d : ℝ)) (by exact_mod_cast hj)
      (Nat.cast_nonneg _) hEz (by exact_mod_cast htE) (by exact_mod_cast hEw)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine (T.seed_wordProb_subCount_lt_le hn F () htL (N := N) (δ := 1 / ((j : ℝ) + 1)) (by positivity) ?_
      (by rw [hN]; push_cast; exact ha)).trans ?_
    · rw [div_le_one (by positivity)]
      linarith
    · have hb' : (d : ℝ) / 2 ≤ (1 / ((j : ℝ) + 1)) ^ 2 * ((#(ownEdges root par (F.x ())) : ℝ) /
          #(ownEdges root par z)) * t / 2 := hb
      exact Real.exp_le_exp.2 (by linarith)
  -- activity of `w` in its own chain
  have hIH : ∀ (k : ℕ) (hk : k ≤ L), N ≤ k →
      Rqc.wordProb (subW q root par z F s₀.1) L
        {x | w ∉ localRun root par w (wordTake x k hk) (D ∩ darySub par w)} ≤ 13 / 25 :=
    fun k hk hNk => T.act_off_le hn hq hB hj hwj (D ∩ darySub par w)
      (wkAt_inter root par d 1 2 j w hwk) hk hNk
  have hw0 : ∀ γ : (∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1),
      0 ≤ ∏ o, ∏ u, subW q root par z F o.1 (γ o u) :=
    fun γ => prod_nonneg fun o _ => prod_nonneg fun u _ => subW_nonneg q F _ _
  have hsumW : ∀ o : SubClass root par z F,
      ∑ x : Fin L → SubGate root par z F o.1, ∏ u, subW q root par z F o.1 (x u) = 1 :=
    fun o => Rqc.sum_wordW (T.sum_subW hn q F o) L
  -- the bound for one pattern
  have hone : ∀ pat : Fin L → SubClass root par z F,
      ∑ γ : (∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1),
          (∏ o, ∏ u, subW q root par z F o.1 (γ o u)) *
            ({γ | w ∉ localRun root par z (wordTake γ t htL) D} : Set (Fin L → OwnGate root par z)).indicator
              (fun _ => (1 : ℝ)) (fun u => subToOwn root par z F (Rqc.ilv pat γ u)) ≤
        ({pat | prefCount pat s₀ t < N} : Set (Fin L → SubClass root par z F)).indicator (fun _ => (1 : ℝ)) pat +
          13 / 25 := by
    intro pat
    by_cases hp : prefCount pat s₀ t < N
    · rw [Set.indicator_of_mem (show pat ∈ {pat | prefCount pat s₀ t < N} from hp)]
      calc _ ≤ ∑ γ : (∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1),
            (∏ o, ∏ u, subW q root par z F o.1 (γ o u)) * 1 :=
          sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
            (Set.indicator_le_self' (fun _ _ => zero_le_one) _) (hw0 γ)
        _ = 1 := by
          simp only [mul_one]
          exact Rqc.sum_pi_prod_eq_one (β := fun o : SubClass root par z F => Fin L → SubGate root par z F o.1)
            (fun o x => ∏ u, subW q root par z F o.1 (x u)) hsumW
        _ ≤ 1 + 13 / 25 := by norm_num
    · rw [Set.indicator_of_notMem (show pat ∉ {pat | prefCount pat s₀ t < N} from hp), zero_add]
      have hk : N ≤ prefCount pat s₀ t := not_lt.1 hp
      let Bw : Set (Fin L → SubGate root par z F s₀.1) :=
        {x | w ∉ localRun root par w (wordTake x (prefCount pat s₀ t) (prefCount_le pat _ t)) (D ∩ darySub par w)}
      have hmarg : ∑ γ : (∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1),
          (∏ o, ∏ u, subW q root par z F o.1 (γ o u)) * Bw.indicator (fun _ => (1 : ℝ)) (γ s₀) =
            ∑ x : Fin L → SubGate root par z F s₀.1, (∏ u, subW q root par z F s₀.1 (x u)) *
              Bw.indicator (fun _ => (1 : ℝ)) x :=
        seed_sum_prod_marg (β := fun o : SubClass root par z F => Fin L → SubGate root par z F o.1)
          (fun o x => ∏ u, subW q root par z F o.1 (x u)) hsumW s₀ (fun x => Bw.indicator (fun _ => (1 : ℝ)) x)
      calc _ ≤ ∑ γ : (∀ o : SubClass root par z F, Fin L → SubGate root par z F o.1),
            (∏ o, ∏ u, subW q root par z F o.1 (γ o u)) * Bw.indicator (fun _ => (1 : ℝ)) (γ s₀) := by
            refine sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left ?_ (hw0 γ)
            by_cases hγ : γ s₀ ∈ Bw
            · rw [Set.indicator_of_mem hγ]
              exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
            · have hγ' : w ∈ localRun root par w (wordTake (γ s₀) (prefCount pat s₀ t) (prefCount_le pat _ t))
                  (D ∩ darySub par w) := not_not.1 hγ
              have hz := T.localRun_single_mono_ilv hw pat γ htL inter_subset_right inter_subset_left
                (P := fun A => w ∈ A) (fun A B hAB h => hAB h) hγ'
              rw [Set.indicator_of_notMem (show (fun u => subToOwn root par z F (Rqc.ilv pat γ u)) ∉
                ({γ | w ∉ localRun root par z (wordTake γ t htL) D} : Set (Fin L → OwnGate root par z))
                  from fun h => h hz)]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        _ = _ := hmarg
        _ ≤ 13 / 25 := by
            have h := hIH (prefCount pat s₀ t) (prefCount_le pat _ t) hk
            unfold Rqc.wordProb Rqc.wordEx Rqc.wordW at h
            exact h
  have hA1 : ∑ pat : Fin L → SubClass root par z F, ∏ u, subRho root par z F (pat u).1 = 1 :=
    Rqc.sum_wordW (T.sum_subRho hn F) L
  unfold Rqc.wordProb
  rw [T.wordEx_ownW_sub_ilv hn q F L]
  calc _ ≤ ∑ pat : Fin L → SubClass root par z F, (∏ u, subRho root par z F (pat u).1) *
        (({pat | prefCount pat s₀ t < N} : Set (Fin L → SubClass root par z F)).indicator (fun _ => (1 : ℝ)) pat +
          13 / 25) := by
        refine sum_le_sum fun pat _ => ?_
        have h0 : 0 ≤ ∏ u, subRho root par z F (pat u).1 := prod_nonneg fun u _ => subRho_nonneg F _
        rw [sum_mul_mul_left]
        exact mul_le_mul_of_nonneg_left (hone pat) h0
    _ = Rqc.wordProb (fun o : SubClass root par z F => subRho root par z F o.1) L
          {pat | prefCount pat s₀ t < N} + 13 / 25 := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hA1, one_mul]
        rfl
    _ ≤ _ := by linarith

/-- **Activity of a weakly good site in the chain of an ancestor or of itself.** As
`IsDaryTree.seed_act_desc_off_le`, for any `w ∈ darySub par z` (including `w = z` and `w = root`). -/
theorem IsDaryTree.seed_act_off_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q) {L : ℕ}
    (hB : ActBig n d L) {z w : Fin n} (hw : w ∈ darySub par z) {j : ℕ} (hj : 1 ≤ j)
    (hwj : ht w = j) (D : Finset (Fin n)) (hwk : wkAt root par d 1 2 j w D) {t : ℕ} (htL : t ≤ L)
    (htE : (j + 1) * #(ownEdges root par z) ≤ t) :
    Rqc.wordProb (ownW q root par z) L {γ | w ∉ localRun root par z (wordTake γ t htL) D} ≤
      13 / 25 + Real.exp (-((d : ℝ) / 2)) := by
  by_cases hwz : w = z
  · subst hwz
    have h := T.act_off_le hn hq hB hj hwj D hwk htL (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ j)) htE)
    linarith [Real.exp_pos (-((d : ℝ) / 2))]
  · have hwr : w ≠ root := fun h => by
      by_cases hz : z = root
      · exact hwz (h.trans hz.symm)
      · exact T.root_not_mem_darySub hz (h ▸ hw)
    exact T.seed_act_desc_off_le hn hq hB hw hwr hj hwj D hwk htL htE

end StrongDesign
