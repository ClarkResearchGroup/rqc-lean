import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Window

/-!
# Seeding through a path

Lemma 9 ("pulses") of `Notes/13_12_tree_upper_bound_proof.tex` in the local clocks of its Section 10 (item
"Seeding through a path"). Setting of `Designs/Strong/Additive/SecondMoments/Trees/Active/Act.lean`:
`T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`, `p = coefP q ≥ 4/5`,
`σ = seedSigma q d = p / (p + (1 - p) (d + 1))`. The ambient chain is the chain of a site `r` (own-gate words of `r`,
law `ownW q root par r`, `E_r = #(ownEdges root par r)`); the path `w₀, par w₀, …, z = par^[m] w₀` (`m ≥ 0`,
`ht w₀ = j₀ ≥ 1`, `ht z = j₀ + m`) and the children of `z` lie in `darySub par r` (`SeedPath`, in `Window.lean`).
Windows have `Ω = (j₀ + 2) E_r` gates.

## Main definitions (namespace `StrongDesign`)

* `seedWindowEv root par r c Good Ω D₀ N`: the words along which, for every `i < N`, `Good` holds at the
  configuration at step `i Ω` and `c` is in none of the configurations at the steps of `[i Ω, (i + 1) Ω]` (chain
  of `r` from `D₀`).

## Main results

* `IsDaryTree.seed_window_ge` (`Window.lean`, **one window**, (SW)): for every `D` with
  `wkAt root par d 1 2 j₀ w₀ D`, `(9/100) σ ^ m ≤ P (∃ s ≤ Ω, c ∈ pathOf root par r γ D s)`.
* `IsDaryTree.seed_windows_le_of` (Markov property at the window boundaries): if one window from any `Good`
  configuration makes `c` active with probability at least `κ ≤ 1`, then
  `P (seedWindowEv … N) ≤ (1 - κ) ^ N` over words of length `N Ω`.
* `IsDaryTree.seed_windows_le` (**many windows**, (MW)): `P (seedWindowEv … (wkAt … j₀ w₀) Ω D₀ N) ≤
  (1 - (9/100) σ ^ m) ^ N` for every start `D₀`.
* `IsDaryTree.seed_count_le_of`, `IsDaryTree.seed_count_le` (**counting**, (CNT), Markov's inequality over the
  children): the probability that `w₀` is weakly good at every window start `i Ω`, `i < N`, and at least `d / 50`
  children of `z` are inactive at every step of `[0, N Ω]` window by window, is at most
  `50 (1 - (9/100) σ ^ m) ^ N`.
* `m = 0` (the weakly good site is `z`): `IsDaryTree.seed_window_ge_zero` (bound `9/100`),
  `IsDaryTree.seed_windows_le_zero` (bound `(1 - 9/100) ^ N`).

Side conditions: `ActBig n d Ω` and `m exp (-(1 - p) d / m) ≤ 1/20`. The second is not in the brief: a pulse
needs about `E_r / (2 p + 2 (1 - p) (d + 1))` gates per stage and the `m` stages must fit in `E_r / 2` gates,
which needs `(1 - p) d ≳ m ln m`; for `q` large compared with `d` this fails and (SW) with this window is false.
It holds when `d ≥ (q² + 1) H ln (20 d)` (`m ≤ H ≤ d`).
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-- For every `i < N`: `Good` at step `i Ω`, and `c` inactive at every step of `[i Ω, (i + 1) Ω]`. -/
def seedWindowEv (root : Fin n) (par : Fin n → Fin n) (r c : Fin n) (Good : Finset (Fin n) → Prop) (Ω : ℕ)
    (D₀ : Finset (Fin n)) (N : ℕ) {L : ℕ} : Set (Fin L → OwnGate root par r) :=
  {γ | ∀ i < N, Good (pathOf root par r γ D₀ (i * Ω)) ∧
    ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r γ D₀ s}

theorem seed_pathOf_append_left {r : Fin n} {M M' s : ℕ} (ω : Fin M → OwnGate root par r)
    (ω' : Fin M' → OwnGate root par r) (D : Finset (Fin n)) (hs : s ≤ M) :
    pathOf root par r (Fin.append ω ω') D s = pathOf root par r ω D s := by
  rw [pathOf_eq _ D (by omega), pathOf_eq _ D hs, seed_wordTake_append_left ω ω' hs]

theorem seed_pathOf_append_right {r : Fin n} {M M' k : ℕ} (ω : Fin M → OwnGate root par r)
    (ω' : Fin M' → OwnGate root par r) (D : Finset (Fin n)) (hk : k ≤ M') :
    pathOf root par r (Fin.append ω ω') D (M + k) = pathOf root par r ω' (localRun root par r ω D) k := by
  rw [pathOf_eq _ D (by omega), pathOf_eq _ _ hk, wordTake_append ω ω' hk, localRun_append]

theorem seed_pathOf_end {r : Fin n} {M : ℕ} (ω : Fin M → OwnGate root par r) (D : Finset (Fin n)) :
    pathOf root par r ω D M = localRun root par r ω D := by
  rw [pathOf_eq _ D le_rfl, seed_wordTake_self]

/-- **Many windows, abstract form.** If from every `Good` configuration one window of `Ω` gates makes `c` active
with probability at least `κ ≤ 1`, the probability of `seedWindowEv … N` over words of length `N Ω` is at most
`(1 - κ) ^ N`. -/
theorem IsDaryTree.seed_windows_le_of (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r c : Fin n}
    {Ω : ℕ} (Good : Finset (Fin n) → Prop) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hSW : ∀ D, Good D → κ ≤ Rqc.wordProb (ownW q root par r) Ω {γ | ∃ s ≤ Ω, c ∈ pathOf root par r γ D s})
    (D₀ : Finset (Fin n)) (N : ℕ) :
    Rqc.wordProb (ownW q root par r) (N * Ω) (seedWindowEv root par r c Good Ω D₀ N) ≤ (1 - κ) ^ N := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  suffices h : ∀ N L, L = N * Ω →
      Rqc.wordProb (ownW q root par r) L (seedWindowEv root par r c Good Ω D₀ N) ≤ (1 - κ) ^ N from
    h N _ rfl
  intro N
  induction N with
  | zero =>
    intro L _
    rw [pow_zero]
    exact Rqc.wordProb_le_one hπ0 hπ1 _
  | succ N ih =>
    intro L hL
    obtain rfl : L = N * Ω + Ω := by rw [hL, Nat.succ_mul]
    have hNi : ∀ i < N, (i + 1) * Ω ≤ N * Ω := fun i hi => Nat.mul_le_mul_right _ hi
    -- the windows before `N` see only the first `N Ω` gates
    have hA : ∀ (ω : Fin (N * Ω) → OwnGate root par r) (ω' : Fin Ω → OwnGate root par r),
        Fin.append ω ω' ∈ seedWindowEv root par r c Good Ω D₀ (N + 1) →
          ω ∈ seedWindowEv root par r c Good Ω D₀ N := by
      intro ω ω' h i hi
      obtain ⟨h1, h2⟩ := h i (by omega)
      refine ⟨?_, fun s hs1 hs2 => ?_⟩
      · rwa [seed_pathOf_append_left ω ω' D₀ (Nat.mul_le_mul_right Ω hi.le)] at h1
      · rw [← seed_pathOf_append_left ω ω' D₀ (hs2.trans (hNi i hi))]
        exact h2 s hs1 hs2
    -- the last window
    have hB : ∀ (ω : Fin (N * Ω) → OwnGate root par r) (ω' : Fin Ω → OwnGate root par r),
        Fin.append ω ω' ∈ seedWindowEv root par r c Good Ω D₀ (N + 1) →
          Good (localRun root par r ω D₀) ∧ ∀ s ≤ Ω, c ∉ pathOf root par r ω' (localRun root par r ω D₀) s := by
      intro ω ω' h
      obtain ⟨h1, h2⟩ := h N (Nat.lt_succ_self N)
      refine ⟨?_, fun s hs => ?_⟩
      · rwa [seed_pathOf_append_left ω ω' D₀ le_rfl, seed_pathOf_end] at h1
      · have := h2 (N * Ω + s) (Nat.le_add_right _ _) (by rw [Nat.succ_mul]; omega)
        rwa [seed_pathOf_append_right ω ω' D₀ hs] at this
    have hinner : ∀ ω : Fin (N * Ω) → OwnGate root par r,
        Rqc.wordEx (ownW q root par r) Ω (fun ω' =>
          (seedWindowEv root par r c Good Ω D₀ (N + 1)).indicator (fun _ => (1 : ℝ)) (Fin.append ω ω')) ≤
        (1 - κ) * (seedWindowEv root par r c Good Ω D₀ N).indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hN : ω ∈ seedWindowEv root par r c Good Ω D₀ N
      · rw [Set.indicator_of_mem hN, mul_one]
        by_cases hg : Good (localRun root par r ω D₀)
        · have hsub : ∀ ω' : Fin Ω → OwnGate root par r,
              (seedWindowEv root par r c Good Ω D₀ (N + 1)).indicator (fun _ => (1 : ℝ)) (Fin.append ω ω') ≤
                ({γ | ∃ s ≤ Ω, c ∈ pathOf root par r γ (localRun root par r ω D₀) s}ᶜ :
                  Set (Fin Ω → OwnGate root par r)).indicator (fun _ => (1 : ℝ)) ω' := by
            intro ω'
            by_cases h : Fin.append ω ω' ∈ seedWindowEv root par r c Good Ω D₀ (N + 1)
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
              rintro ⟨s, hs, hc⟩
              exact (hB ω ω' h).2 s hs hc
            · rw [Set.indicator_of_notMem h]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
          refine (Rqc.wordEx_mono hπ0 hsub).trans ?_
          have := Rqc.wordProb_compl hπ1
            {γ : Fin Ω → OwnGate root par r | ∃ s ≤ Ω, c ∈ pathOf root par r γ (localRun root par r ω D₀) s}
          unfold Rqc.wordProb at this
          have h2 := hSW _ hg
          unfold Rqc.wordProb at h2
          rw [this]
          linarith
        · have h0 : ∀ ω' : Fin Ω → OwnGate root par r,
              (seedWindowEv root par r c Good Ω D₀ (N + 1)).indicator (fun _ => (1 : ℝ)) (Fin.append ω ω') = 0 :=
            fun ω' => Set.indicator_of_notMem (fun h => hg (hB ω ω' h).1) _
          simp only [h0, Rqc.wordEx_const hπ1]
          linarith
      · have h0 : ∀ ω' : Fin Ω → OwnGate root par r,
            (seedWindowEv root par r c Good Ω D₀ (N + 1)).indicator (fun _ => (1 : ℝ)) (Fin.append ω ω') = 0 :=
          fun ω' => Set.indicator_of_notMem (fun h => hN (hA ω ω' h)) _
        simp only [h0, Rqc.wordEx_const hπ1, Set.indicator_of_notMem hN, mul_zero, le_refl]
    unfold Rqc.wordProb
    rw [Rqc.wordEx_append]
    calc _ ≤ Rqc.wordEx (ownW q root par r) (N * Ω) (fun ω =>
          (1 - κ) * (seedWindowEv root par r c Good Ω D₀ N).indicator (fun _ => (1 : ℝ)) ω) :=
          Rqc.wordEx_mono hπ0 hinner
      _ = (1 - κ) * Rqc.wordProb (ownW q root par r) (N * Ω) (seedWindowEv root par r c Good Ω D₀ N) :=
          Rqc.wordEx_const_mul _ _ _ _
      _ ≤ (1 - κ) * (1 - κ) ^ N := mul_le_mul_of_nonneg_left (ih _ rfl) (by linarith)
      _ = (1 - κ) ^ (N + 1) := by ring

theorem seedSigma_nonneg (q d : ℕ) (hq : 2 ≤ q) : 0 ≤ seedSigma q d := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  exact div_nonneg (by linarith) (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])

theorem seedSigma_le_one (q d : ℕ) (hq : 2 ≤ q) : seedSigma q d ≤ 1 := by
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  unfold seedSigma
  rw [div_le_one (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])]
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

theorem seed_kappa_le_one (q d m : ℕ) (hq : 2 ≤ q) : 9 / 100 * seedSigma q d ^ m ≤ 1 := by
  have := pow_le_one₀ (seedSigma_nonneg q d hq) (seedSigma_le_one q d hq) (n := m)
  linarith

/-- **Many windows** (MW). In the setting of `IsDaryTree.seed_window_ge`, for every start `D₀` and every `N`, over
own-gate words of `r` of length `N Ω`: the probability that for every `i < N`, `w₀` is weakly good at the
configuration at step `i Ω` and `c` is inactive at every step of `[i Ω, (i + 1) Ω]`, is at most
`(1 - (9/100) σ ^ m) ^ N`. -/
theorem IsDaryTree.seed_windows_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ c : Fin n} {m j₀ : ℕ} (P : SeedPath T r z w₀ c m j₀)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20) (D₀ : Finset (Fin n)) (N : ℕ) :
    Rqc.wordProb (ownW q root par r) (N * ((j₀ + 2) * #(ownEdges root par r)))
        (seedWindowEv root par r c (wkAt root par d 1 2 j₀ w₀) ((j₀ + 2) * #(ownEdges root par r)) D₀ N) ≤
      (1 - 9 / 100 * seedSigma q d ^ m) ^ N :=
  T.seed_windows_le_of hn q (wkAt root par d 1 2 j₀ w₀) (seed_kappa_le_one q d m hq)
    (fun D hD => T.seed_window_ge hn hq P hB hseed D hD) D₀ N

open Classical in
/-- **Counting, abstract form.** If every child `c` of `z` satisfies the bound of
`IsDaryTree.seed_windows_le_of` with the same `κ`, the probability that `Good` holds at every window start and at
least `d / 50` children of `z` are inactive throughout their windows is at most `50 (1 - κ) ^ N`. -/
theorem IsDaryTree.seed_count_le_of (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r z : Fin n}
    (hz : 1 ≤ ht z) (hd : 1 ≤ d) {Ω : ℕ} (Good : Finset (Fin n) → Prop) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hSW : ∀ c ∈ daryChildren root par z, ∀ D, Good D →
      κ ≤ Rqc.wordProb (ownW q root par r) Ω {γ | ∃ s ≤ Ω, c ∈ pathOf root par r γ D s})
    (D₀ : Finset (Fin n)) (N : ℕ) :
    Rqc.wordProb (ownW q root par r) (N * Ω)
        {γ | (∀ i < N, Good (pathOf root par r γ D₀ (i * Ω))) ∧
          d ≤ 50 * #((daryChildren root par z).filter fun c =>
            ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r γ D₀ s)} ≤
      50 * (1 - κ) ^ N := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  let Y : (Fin (N * Ω) → OwnGate root par r) → ℝ := fun γ =>
    ∑ c ∈ daryChildren root par z, (seedWindowEv root par r c Good Ω D₀ N).indicator (fun _ => (1 : ℝ)) γ
  have hY0 : ∀ γ, 0 ≤ Y γ := fun γ => sum_nonneg fun c _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hEY : Rqc.wordEx (ownW q root par r) (N * Ω) Y ≤ d * (1 - κ) ^ N := by
    simp only [Y]
    rw [Rqc.wordEx_sum]
    calc _ ≤ ∑ _c ∈ daryChildren root par z, (1 - κ) ^ N :=
          sum_le_sum fun c hc => T.seed_windows_le_of hn q Good hκ1 (hSW c hc) D₀ N
      _ = _ := by rw [sum_const, T.card_daryChildren hz, nsmul_eq_mul]
  have hdR : (0 : ℝ) < d / 50 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have hsub : {γ : Fin (N * Ω) → OwnGate root par r | (∀ i < N, Good (pathOf root par r γ D₀ (i * Ω))) ∧
      d ≤ 50 * #((daryChildren root par z).filter fun c =>
        ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r γ D₀ s)} ⊆
      {γ | (d : ℝ) / 50 ≤ Y γ} := by
    rintro γ ⟨hg, hcnt⟩
    simp only [Set.mem_ofPred_eq]
    have h1 : ((#((daryChildren root par z).filter fun c =>
        ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r γ D₀ s) : ℕ) : ℝ) ≤ Y γ := by
      rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
      refine sum_le_sum fun c _ => ?_
      split_ifs with hc
      · rw [Set.indicator_of_mem (show γ ∈ seedWindowEv root par r c Good Ω D₀ N from
          fun i hi => ⟨hg i hi, hc i hi⟩)]
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : (d : ℝ) ≤ 50 * ((#((daryChildren root par z).filter fun c =>
        ∀ i < N, ∀ s, i * Ω ≤ s → s ≤ (i + 1) * Ω → c ∉ pathOf root par r γ D₀ s) : ℕ) : ℝ) := by
      exact_mod_cast hcnt
    linarith
  refine (wordProb_mono_set hπ0 hsub).trans ((Rqc.wordProb_ge_le hπ0 hY0 hdR).trans ?_)
  rw [div_le_iff₀ hdR]
  calc _ ≤ (d : ℝ) * (1 - κ) ^ N := hEY
    _ = _ := by ring

open Classical in
/-- **Counting** (CNT). In the setting of `IsDaryTree.seed_window_ge` (for every child of `z`): the probability over
own-gate words of `r` of length `N Ω` that `w₀` is weakly good at the configuration at every step `i Ω`, `i < N`,
and at least `d / 50` children `c` of `z` are inactive at every step of every window `[i Ω, (i + 1) Ω]`, `i < N`,
is at most `50 (1 - (9/100) σ ^ m) ^ N`. -/
theorem IsDaryTree.seed_count_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ : Fin n} {m j₀ : ℕ} (hj : 1 ≤ j₀) (hw₀ : ht w₀ = j₀) (hz : par^[m] w₀ = z) (hzh : ht z = j₀ + m)
    (hzr : z ∈ darySub par r) (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20) (D₀ : Finset (Fin n)) (N : ℕ) :
    Rqc.wordProb (ownW q root par r) (N * ((j₀ + 2) * #(ownEdges root par r)))
        {γ | (∀ i < N, wkAt root par d 1 2 j₀ w₀
            (pathOf root par r γ D₀ (i * ((j₀ + 2) * #(ownEdges root par r))))) ∧
          d ≤ 50 * #((daryChildren root par z).filter fun c =>
            ∀ i < N, ∀ s, i * ((j₀ + 2) * #(ownEdges root par r)) ≤ s →
              s ≤ (i + 1) * ((j₀ + 2) * #(ownEdges root par r)) → c ∉ pathOf root par r γ D₀ s)} ≤
      50 * (1 - 9 / 100 * seedSigma q d ^ m) ^ N :=
  T.seed_count_le_of hn q (by omega) (by have := hB.1; omega) (wkAt root par d 1 2 j₀ w₀)
    (seed_kappa_le_one q d m hq)
    (fun c hc D hD => T.seed_window_ge hn hq ⟨hj, hw₀, hz, hzh, hzr, hc⟩ hB hseed D hD) D₀ N

/-! ## The case `m = 0`: the weakly good site is `z` itself -/

theorem IsDaryTree.seedPath_zero (T : IsDaryTree d H root par ht) {r z c : Fin n} (hz1 : 1 ≤ ht z)
    (hzr : z ∈ darySub par r) (hc : c ∈ daryChildren root par z) : SeedPath T r z z c 0 (ht z) :=
  ⟨hz1, rfl, rfl, rfl, hzr, hc⟩

/-- **One window, `m = 0`.** If `z ∈ darySub par r` of height `≥ 1` is weakly good at `D` and `c` is a child of `z`,
then under `ActBig n d Ω`, `Ω = (ht z + 2) E_r`, `c` is in the chain of `r` from `D` at some step `≤ Ω` with
probability at least `9/100`. -/
theorem IsDaryTree.seed_window_ge_zero (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z c : Fin n} (hz1 : 1 ≤ ht z) (hzr : z ∈ darySub par r) (hc : c ∈ daryChildren root par z)
    (hB : ActBig n d ((ht z + 2) * #(ownEdges root par r))) (D : Finset (Fin n))
    (hwk : wkAt root par d 1 2 (ht z) z D) :
    9 / 100 ≤ Rqc.wordProb (ownW q root par r) ((ht z + 2) * #(ownEdges root par r))
      {γ | ∃ s ≤ (ht z + 2) * #(ownEdges root par r), c ∈ pathOf root par r γ D s} := by
  have h := T.seed_window_ge hn hq (T.seedPath_zero hz1 hzr hc) hB (by simp) D hwk
  simpa using h

/-- **Many windows, `m = 0`.** -/
theorem IsDaryTree.seed_windows_le_zero (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z c : Fin n} (hz1 : 1 ≤ ht z) (hzr : z ∈ darySub par r) (hc : c ∈ daryChildren root par z)
    (hB : ActBig n d ((ht z + 2) * #(ownEdges root par r))) (D₀ : Finset (Fin n)) (N : ℕ) :
    Rqc.wordProb (ownW q root par r) (N * ((ht z + 2) * #(ownEdges root par r)))
        (seedWindowEv root par r c (wkAt root par d 1 2 (ht z) z) ((ht z + 2) * #(ownEdges root par r)) D₀ N) ≤
      (1 - 9 / 100) ^ N := by
  have h := T.seed_windows_le hn hq (T.seedPath_zero hz1 hzr hc) hB (by simp) D₀ N
  simpa using h

end StrongDesign
