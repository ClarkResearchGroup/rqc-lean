import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Main
import Designs.Strong.Additive.SecondMoments.Trees.Chain.Embed

/-!
# Completion: every site of the tree gets established

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Pulse/Main.lean` and
`Designs/Strong/Additive/SecondMoments/Trees/Chain/Embed.lean`: `T : IsDaryTree d H root par ht`, `2 ≤ n`, `2 ≤ q`. The
ambient chain is the chain of a site `r` (own-gate words of `r`, law `ownW q root par r`,
`E_r = #(ownEdges root par r)`). A seed budget `ℓ` for a child `c` is good when a seed of `c` (its own chain from `{c}`)
establishes `c` within `ℓ` own gates with probability at least `3/5`, and the clock of `c` inside the chain of `r`
reaches `ℓ` within `M` gates except with probability `1/25`.

## Main definitions (namespace `StrongDesign`)

* `complWinEv root par d r z c k j W D₀ R`: `z` is weakly good (height `k`) at every window start `i W`, `i < R`,
  and `c` is not established (level `j`) by step `R W` along the whole path.
* `complBadEv root par ht d r c a R W D₀`: the bad event of `c` after step `a`: `par c` is weakly good at the steps
  `a + i W`, `i < R`, and `c` is not established by step `a + R W`.

## Main results

* `IsDaryTree.compl_hit_le` (hitting, then seeding; induction on the gates, Markov property at the first gate):
  if from every configuration containing `c` the probability that `c` is established by step `L ≥ M` is at least
  `κ`, then `κ P(c is in the chain at some step ≤ t) ≤ P(c established by step L)` for `t + M ≤ L`.
* `IsDaryTree.compl_window_ge` (**(C1) one window**): for `z ∈ darySub par r` of height `≥ 1`, a child `c`,
  `wkAt root par d 1 2 (ht z) z D` and `W ≥ (ht z + 2) E_r + M`:
  `1/20 ≤ P(estBy j c (pathOf r γ D) W)`.
* `IsDaryTree.compl_windows_le` (**(C2) many windows**): `P(complWinEv … R) ≤ (19/20) ^ R` over words of length
  `R W`, from any start `D₀`.
* `IsDaryTree.compl_bad_le`: `P(complBadEv … a …) ≤ (19/20) ^ R` over words of any length `L ≥ a + R W`.
* `IsDaryTree.compl_all_le` (**(C3) all sites**): if `r` is established by `τ₁` and the path avoids `persistEv`,
  then except with probability `n (19/20) ^ R` every site of height `≥ 1` of the subtree of `r` is established by
  step `τ₁ + ht r R W`.
* Helpers: `wordProb_mono_compl`, `indicator_le_compl`, `wordProb_le_of_mid_compl` (marginal bound for the middle
  part of a word), `pathOf_zero_compl`, `actBig_mono_compl`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## Generic helpers -/

theorem wordProb_mono_compl {α : Type*} [Fintype α] {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x) {T : ℕ}
    {S S' : Set (Fin T → α)} (h : S ⊆ S') : Rqc.wordProb π T S ≤ Rqc.wordProb π T S' :=
  Rqc.wordEx_mono hπ0 fun ω => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) ω

theorem indicator_le_compl {β γ : Type*} {S : Set β} {S' : Set γ} {x : β} {y : γ} (h : x ∈ S → y ∈ S') :
    S.indicator (fun _ => (1 : ℝ)) x ≤ S'.indicator (fun _ => (1 : ℝ)) y := by
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h hx)]
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- **Marginal bound for the middle part.** On words `ω ++ (ω₂ ++ ω₃)` of length `a + (T + b)`: if membership in `S`
forces `ω₂ ∈ S' ω` and every `S' ω` has probability at most `p`, then `S` has probability at most `p`. -/
theorem wordProb_le_of_mid_compl {α : Type*} [Fintype α] {π : α → ℝ} (hπ0 : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) {a T b : ℕ} (S : Set (Fin (a + (T + b)) → α)) (S' : (Fin a → α) → Set (Fin T → α))
    {p : ℝ} (hS : ∀ ω ω₂ ω₃, Fin.append ω (Fin.append ω₂ ω₃) ∈ S → ω₂ ∈ S' ω)
    (hp : ∀ ω, Rqc.wordProb π T (S' ω) ≤ p) : Rqc.wordProb π (a + (T + b)) S ≤ p := by
  unfold Rqc.wordProb
  rw [Rqc.wordEx_append]
  calc _ ≤ Rqc.wordEx π a (fun _ => p) := by
        refine Rqc.wordEx_mono hπ0 fun ω => ?_
        rw [Rqc.wordEx_append]
        calc _ ≤ Rqc.wordEx π T (fun ω₂ => Rqc.wordEx π b (fun _ => (S' ω).indicator (fun _ => (1 : ℝ)) ω₂)) :=
              Rqc.wordEx_mono hπ0 fun ω₂ => Rqc.wordEx_mono hπ0 fun ω₃ => indicator_le_compl (hS ω ω₂ ω₃)
          _ = Rqc.wordProb π T (S' ω) := by
              simp only [Rqc.wordEx_const hπ1]
              rfl
          _ ≤ p := hp ω
    _ = p := Rqc.wordEx_const hπ1 a p

theorem pathOf_zero_compl {z : Fin n} {L : ℕ} (γ : Fin L → OwnGate root par z) (D : Finset (Fin n)) :
    pathOf root par z γ D 0 = D := by
  rw [pathOf_eq_take_emb]
  simp

theorem actBig_mono_compl {n d L L' : ℕ} (h : ActBig n d L) (hL : L' ≤ L) : ActBig n d L' :=
  ⟨h.1, h.2.1, hL.trans h.2.2⟩

/-! ## Hitting, then seeding -/

/-- **Hitting, then seeding.** If from every configuration containing `c` the chain of `r` establishes `c` (level
`j`) by step `L` with probability at least `κ` whenever `M ≤ L`, then for `t + M ≤ L`:
`κ P(c is in the chain at some step ≤ t) ≤ P(c established by step L)`. -/
theorem IsDaryTree.compl_hit_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {r c : Fin n} (j M : ℕ)
    {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ D : Finset (Fin n), c ∈ D → ∀ L, M ≤ L →
      κ ≤ Rqc.wordProb (ownW q root par r) L {γ | estBy root par d j c (pathOf root par r γ D) L}) :
    ∀ (t : ℕ) (D : Finset (Fin n)) (L : ℕ), t + M ≤ L →
      κ * Rqc.wordProb (ownW q root par r) t {γ | ∃ s ≤ t, c ∈ pathOf root par r γ D s} ≤
        Rqc.wordProb (ownW q root par r) L {γ | estBy root par d j c (pathOf root par r γ D) L} := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  intro t
  induction t with
  | zero =>
    intro D L hL
    by_cases hc : c ∈ D
    · exact (mul_le_of_le_one_right hκ0 (Rqc.wordProb_le_one hπ0 hπ1 _)).trans (hκ D hc L (by omega))
    · have he : {γ : Fin 0 → OwnGate root par r | ∃ s ≤ 0, c ∈ pathOf root par r γ D s} = ∅ := by
        ext γ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro s hs
        rw [Nat.le_zero.1 hs, pathOf_zero_compl]
        exact hc
      have h0 : Rqc.wordProb (ownW q root par r) 0
          {γ : Fin 0 → OwnGate root par r | ∃ s ≤ 0, c ∈ pathOf root par r γ D s} = 0 := by
        rw [he]
        unfold Rqc.wordProb Rqc.wordEx
        simp
      rw [h0, mul_zero]
      exact Rqc.wordProb_nonneg hπ0 _
  | succ t ih =>
    intro D L hL
    by_cases hc : c ∈ D
    · exact (mul_le_of_le_one_right hκ0 (Rqc.wordProb_le_one hπ0 hπ1 _)).trans (hκ D hc L (by omega))
    obtain ⟨L', rfl⟩ : ∃ L', L = 1 + L' := ⟨L - 1, by omega⟩
    rw [show t + 1 = 1 + t from Nat.add_comm t 1]
    unfold Rqc.wordProb
    rw [Rqc.wordEx_append, Rqc.wordEx_append, ← Rqc.wordEx_const_mul]
    refine Rqc.wordEx_mono hπ0 fun ω => ?_
    have h1 : ∀ ω' : Fin t → OwnGate root par r,
        {γ : Fin (1 + t) → OwnGate root par r | ∃ s ≤ 1 + t, c ∈ pathOf root par r γ D s}.indicator
            (fun _ => (1 : ℝ)) (Fin.append ω ω') ≤
          {γ : Fin t → OwnGate root par r |
              ∃ s ≤ t, c ∈ pathOf root par r γ (pathOf root par r ω D 1) s}.indicator (fun _ => (1 : ℝ)) ω' := by
      intro ω'
      refine indicator_le_compl ?_
      rintro ⟨s, hs, hcs⟩
      cases s with
      | zero =>
        rw [pathOf_zero_compl] at hcs
        exact absurd hcs hc
      | succ s' =>
        rw [Nat.add_comm s' 1, pathOf_append_suffix] at hcs
        exact ⟨s', by omega, hcs⟩
    have h2 : ∀ ω' : Fin L' → OwnGate root par r,
        {γ : Fin L' → OwnGate root par r |
            estBy root par d j c (pathOf root par r γ (pathOf root par r ω D 1)) L'}.indicator
            (fun _ => (1 : ℝ)) ω' ≤
          {γ : Fin (1 + L') → OwnGate root par r |
              estBy root par d j c (pathOf root par r γ D) (1 + L')}.indicator (fun _ => (1 : ℝ))
            (Fin.append ω ω') := by
      intro ω'
      refine indicator_le_compl fun h => ?_
      have hP : (fun u => pathOf root par r (Fin.append ω ω') D (1 + u)) =
          pathOf root par r ω' (pathOf root par r ω D 1) :=
        funext fun u => pathOf_append_suffix ω ω' D u
      have h' : estBy root par d j c (fun u => pathOf root par r (Fin.append ω ω') D (1 + u)) L' := by
        rw [hP]
        exact h
      exact estBy_shift root par d _ 1 L' j c h'
    calc _ ≤ κ * Rqc.wordProb (ownW q root par r) t
            {γ | ∃ s ≤ t, c ∈ pathOf root par r γ (pathOf root par r ω D 1) s} :=
          mul_le_mul_of_nonneg_left (Rqc.wordEx_mono hπ0 h1) hκ0
      _ ≤ Rqc.wordProb (ownW q root par r) L'
            {γ | estBy root par d j c (pathOf root par r γ (pathOf root par r ω D 1)) L'} :=
          ih _ L' (by omega)
      _ ≤ _ := Rqc.wordEx_mono hπ0 h2

/-! ## (C1) One window -/

/-- **(C1) One window.** For `z ∈ darySub par r` of height `≥ 1`, a child `c` of `z`, a seed budget `ℓ` of `c`
(establishes `c`, level `j`, with probability `≥ 3/5` in its own chain from `{c}`), `ℓ ≤ M`, a clock condition
`ℓ ≤ (1 - δ) ρ_c M` with failure probability `exp (-(δ² ρ_c M / 2)) ≤ 1/25` (`ρ_c = #(ownEdges c) / E_r`): from
every `D` at which `z` is weakly good, `c` is established by step `W ≥ (ht z + 2) E_r + M` with probability at least
`1/20`. -/
theorem IsDaryTree.compl_window_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z c : Fin n} (hz1 : 1 ≤ ht z) (hzr : z ∈ darySub par r) (hc : c ∈ daryChildren root par z)
    (hB : ActBig n d ((ht z + 2) * #(ownEdges root par r))) (j : ℕ) {ℓ M : ℕ} {δ : ℝ}
    (hE : 3 / 5 ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d j c (pathOf root par c γ' {c}) ℓ})
    (hℓM : ℓ ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M)
    (hexp : Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M / 2)) ≤ 1 / 25)
    (D : Finset (Fin n)) (hwk : wkAt root par d 1 2 (ht z) z D) {W : ℕ}
    (hW : (ht z + 2) * #(ownEdges root par r) + M ≤ W) :
    1 / 20 ≤ Rqc.wordProb (ownW q root par r) W {γ | estBy root par d j c (pathOf root par r γ D) W} := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hcr : c ∈ darySub par r := child_mem_darySub hzr hc
  have hκ : ∀ D' : Finset (Fin n), c ∈ D' → ∀ L, M ≤ L →
      (14 / 25 : ℝ) ≤
        Rqc.wordProb (ownW q root par r) L {γ | estBy root par d j c (pathOf root par r γ D') L} := by
    intro D' hD' L hL
    have h := T.wordProb_estBy_single_emb hn q hcr j hD' hℓM hL hδ0 hδ1 hℓ
    have hm := wordProb_mono_compl hπ0
      (S := {γ : Fin L → OwnGate root par r | estBy root par d j c (pathOf root par r γ D') M})
      (S' := {γ | estBy root par d j c (pathOf root par r γ D') L})
      fun γ hγ => estBy_mono root par d _ hL j c hγ
    linarith
  have hseed := T.seed_window_ge_zero hn hq hz1 hzr hc hB D hwk
  have hmain := T.compl_hit_le hn q j M (by norm_num : (0 : ℝ) ≤ 14 / 25) hκ _ D W hW
  have := mul_le_mul_of_nonneg_left hseed (by norm_num : (0 : ℝ) ≤ 14 / 25)
  linarith

/-! ## (C2) Many windows -/

/-- `z` is weakly good (height `k`) at every window start `i W`, `i < R`, and `c` is not established (level `j`) by
step `R W` along the path of the chain of `r` from `D₀`. -/
def complWinEv (root : Fin n) (par : Fin n → Fin n) (d : ℕ) (r z c : Fin n) (k j W : ℕ) (D₀ : Finset (Fin n))
    (R : ℕ) {L : ℕ} : Set (Fin L → OwnGate root par r) :=
  {γ | (∀ i < R, wkAt root par d 1 2 k z (pathOf root par r γ D₀ (i * W))) ∧
    ¬ estBy root par d j c (pathOf root par r γ D₀) (R * W)}

/-- **(C2) Many windows.** Setting of `IsDaryTree.compl_window_ge`: from any start `D₀`, over words of length `R W`,
`P(complWinEv … R) ≤ (19/20) ^ R`. -/
theorem IsDaryTree.compl_windows_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z c : Fin n} (hz1 : 1 ≤ ht z) (hzr : z ∈ darySub par r) (hc : c ∈ daryChildren root par z)
    (hB : ActBig n d ((ht z + 2) * #(ownEdges root par r))) (j : ℕ) {ℓ M : ℕ} {δ : ℝ}
    (hE : 3 / 5 ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d j c (pathOf root par c γ' {c}) ℓ})
    (hℓM : ℓ ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M)
    (hexp : Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M / 2)) ≤ 1 / 25)
    {W : ℕ} (hW : (ht z + 2) * #(ownEdges root par r) + M ≤ W) (D₀ : Finset (Fin n)) (R : ℕ) :
    Rqc.wordProb (ownW q root par r) (R * W) (complWinEv root par d r z c (ht z) j W D₀ R) ≤ (19 / 20) ^ R := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  suffices h : ∀ R L, L = R * W →
      Rqc.wordProb (ownW q root par r) L (complWinEv root par d r z c (ht z) j W D₀ R) ≤ (19 / 20) ^ R from
    h R _ rfl
  intro R
  induction R with
  | zero =>
    intro L _
    rw [pow_zero]
    exact Rqc.wordProb_le_one hπ0 hπ1 _
  | succ R ih =>
    intro L hL
    obtain rfl : L = R * W + W := by rw [hL, add_one_mul]
    -- the windows before `R` see only the first `R W` gates
    have hA : ∀ (ω : Fin (R * W) → OwnGate root par r) (ω' : Fin W → OwnGate root par r),
        Fin.append ω ω' ∈ complWinEv root par d r z c (ht z) j W D₀ (R + 1) →
          ω ∈ complWinEv root par d r z c (ht z) j W D₀ R := by
      intro ω ω' h
      obtain ⟨h1, h2⟩ := h
      refine ⟨fun i hi => ?_, fun he => h2 ?_⟩
      · have := h1 i (by omega)
        rwa [pathOf_append_le_suffix ω ω' D₀ (Nat.mul_le_mul_right W hi.le)] at this
      · have he' := estBy_emb root par d (P₂ := pathOf root par r (Fin.append ω ω') D₀)
          (fun u hu => ⟨u, hu, (pathOf_append_le_suffix ω ω' D₀ hu).symm.subset⟩) j c he
        exact estBy_mono root par d _ (Nat.mul_le_mul_right W (Nat.le_succ R)) j c he'
    -- the last window
    have hBw : ∀ (ω : Fin (R * W) → OwnGate root par r) (ω' : Fin W → OwnGate root par r),
        Fin.append ω ω' ∈ complWinEv root par d r z c (ht z) j W D₀ (R + 1) →
          wkAt root par d 1 2 (ht z) z (pathOf root par r ω D₀ (R * W)) ∧
            ¬ estBy root par d j c (pathOf root par r ω' (pathOf root par r ω D₀ (R * W))) W := by
      intro ω ω' h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, fun he => h2 ?_⟩
      · have := h1 R (Nat.lt_succ_self R)
        rwa [pathOf_append_le_suffix ω ω' D₀ le_rfl] at this
      · have hP : (fun u => pathOf root par r (Fin.append ω ω') D₀ (R * W + u)) =
            pathOf root par r ω' (pathOf root par r ω D₀ (R * W)) :=
          funext fun u => pathOf_append_suffix ω ω' D₀ u
        have he' : estBy root par d j c (fun u => pathOf root par r (Fin.append ω ω') D₀ (R * W + u)) W := by
          rw [hP]
          exact he
        have := estBy_shift root par d _ (R * W) W j c he'
        rwa [add_one_mul]
    have hinner : ∀ ω : Fin (R * W) → OwnGate root par r,
        Rqc.wordEx (ownW q root par r) W (fun ω' =>
          (complWinEv root par d r z c (ht z) j W D₀ (R + 1)).indicator (fun _ => (1 : ℝ)) (Fin.append ω ω')) ≤
        19 / 20 * (complWinEv root par d r z c (ht z) j W D₀ R).indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hN : ω ∈ complWinEv root par d r z c (ht z) j W D₀ R
      · rw [Set.indicator_of_mem hN, mul_one]
        by_cases hg : wkAt root par d 1 2 (ht z) z (pathOf root par r ω D₀ (R * W))
        · have h1 := T.compl_window_ge hn hq hz1 hzr hc hB j hE hℓM hδ0 hδ1 hℓ hexp _ hg hW
          have hc' := Rqc.wordProb_compl hπ1 {γ : Fin W → OwnGate root par r |
            estBy root par d j c (pathOf root par r γ (pathOf root par r ω D₀ (R * W))) W}
          calc _ ≤ Rqc.wordProb (ownW q root par r) W {γ : Fin W → OwnGate root par r |
                  estBy root par d j c (pathOf root par r γ (pathOf root par r ω D₀ (R * W))) W}ᶜ :=
                Rqc.wordEx_mono hπ0 fun ω' => indicator_le_compl fun h => (hBw ω ω' h).2
            _ ≤ 19 / 20 := by
                rw [hc']
                linarith
        · have h0 : ∀ ω' : Fin W → OwnGate root par r,
              (complWinEv root par d r z c (ht z) j W D₀ (R + 1)).indicator (fun _ => (1 : ℝ))
                (Fin.append ω ω') = 0 :=
            fun ω' => Set.indicator_of_notMem (fun h => hg (hBw ω ω' h).1) _
          simp only [h0, Rqc.wordEx_const hπ1]
          norm_num
      · have h0 : ∀ ω' : Fin W → OwnGate root par r,
            (complWinEv root par d r z c (ht z) j W D₀ (R + 1)).indicator (fun _ => (1 : ℝ))
              (Fin.append ω ω') = 0 :=
          fun ω' => Set.indicator_of_notMem (fun h => hN (hA ω ω' h)) _
        simp only [h0, Rqc.wordEx_const hπ1, Set.indicator_of_notMem hN, mul_zero, le_refl]
    unfold Rqc.wordProb
    rw [Rqc.wordEx_append]
    calc _ ≤ Rqc.wordEx (ownW q root par r) (R * W) (fun ω =>
          19 / 20 * (complWinEv root par d r z c (ht z) j W D₀ R).indicator (fun _ => (1 : ℝ)) ω) :=
          Rqc.wordEx_mono hπ0 hinner
      _ = 19 / 20 * Rqc.wordProb (ownW q root par r) (R * W) (complWinEv root par d r z c (ht z) j W D₀ R) :=
          Rqc.wordEx_const_mul _ _ _ _
      _ ≤ 19 / 20 * (19 / 20) ^ R := mul_le_mul_of_nonneg_left (ih _ rfl) (by norm_num)
      _ = (19 / 20) ^ (R + 1) := by ring

/-! ## (C3) All sites -/

/-- The bad event of `c` after step `a`: `par c` is weakly good at the steps `a + i W`, `i < R`, and `c` is not
established by step `a + R W` (chain of `r` from `D₀`). -/
def complBadEv (root : Fin n) (par : Fin n → Fin n) (ht : Fin n → ℕ) (d : ℕ) (r c : Fin n) (a R W : ℕ)
    (D₀ : Finset (Fin n)) {L : ℕ} : Set (Fin L → OwnGate root par r) :=
  {γ | (∀ i < R, wkAt root par d 1 2 (ht (par c)) (par c) (pathOf root par r γ D₀ (a + i * W))) ∧
    ¬ estBy root par d (ht c) c (pathOf root par r γ D₀) (a + R * W)}

theorem IsDaryTree.ne_root_compl (T : IsDaryTree d H root par ht) {r x : Fin n} (hx : x ∈ darySub par r)
    (hxr : x ≠ r) : x ≠ root := by
  rintro rfl
  obtain ⟨k, hk⟩ := mem_darySub.1 hx
  rw [T.iterate_root] at hk
  exact hxr hk

/-- **Bad event of one site.** For `c ∈ darySub par r`, `c ≠ r`, `1 ≤ ht c`, with a seed budget as in
`IsDaryTree.compl_window_ge` and `W ≥ (ht (par c) + 2) E_r + M`: over words of any length `L ≥ a + R W`,
`P(complBadEv … a R W D₀) ≤ (19/20) ^ R`. -/
theorem IsDaryTree.compl_bad_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r c : Fin n} (hcr : c ∈ darySub par r) (hcr' : c ≠ r) (hc1 : 1 ≤ ht c)
    (hB : ActBig n d ((ht (par c) + 2) * #(ownEdges root par r))) {ℓ M : ℕ} {δ : ℝ}
    (hE : 3 / 5 ≤ Rqc.wordProb (ownW q root par c) ℓ
      {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) ℓ})
    (hℓM : ℓ ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hℓ : (ℓ : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M)
    (hexp : Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M / 2)) ≤ 1 / 25)
    {W : ℕ} (hW : (ht (par c) + 2) * #(ownEdges root par r) + M ≤ W) (D₀ : Finset (Fin n)) (a R L : ℕ)
    (hL : a + R * W ≤ L) :
    Rqc.wordProb (ownW q root par r) L (complBadEv root par ht d r c a R W D₀) ≤ (19 / 20) ^ R := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  have hc : c ∈ daryChildren root par (par c) := mem_daryChildren.2 ⟨T.ne_root_compl hcr hcr', rfl⟩
  have hz1 : 1 ≤ ht (par c) := by
    have := T.ht_child hc
    omega
  have hzr : par c ∈ darySub par r := par_mem_darySub hcr hcr'
  obtain ⟨b, rfl⟩ : ∃ b, L = a + (R * W + b) := ⟨L - (a + R * W), by omega⟩
  refine wordProb_le_of_mid_compl hπ0 hπ1 _
    (fun ω => complWinEv root par d r (par c) c (ht (par c)) (ht c) W (pathOf root par r ω D₀ a) R) ?_
    (fun ω => T.compl_windows_le hn hq hz1 hzr hc hB (ht c) hE hℓM hδ0 hδ1 hℓ hexp hW _ R)
  intro ω ω₂ ω₃ h
  obtain ⟨h1, h2⟩ := h
  have hsuf : ∀ s, pathOf root par r (Fin.append ω (Fin.append ω₂ ω₃)) D₀ (a + s) =
      pathOf root par r (Fin.append ω₂ ω₃) (pathOf root par r ω D₀ a) s :=
    fun s => pathOf_append_suffix ω _ D₀ s
  refine ⟨fun i hi => ?_, fun he => h2 ?_⟩
  · have := h1 i hi
    rwa [hsuf, pathOf_append_le_suffix ω₂ ω₃ _ (Nat.mul_le_mul_right W hi.le)] at this
  · have he' : estBy root par d (ht c) c
        (fun u => pathOf root par r (Fin.append ω (Fin.append ω₂ ω₃)) D₀ (a + u)) (R * W) := by
      simp only [hsuf]
      exact estBy_emb root par d
        (fun u hu => ⟨u, hu, (pathOf_append_le_suffix ω₂ ω₃ _ hu).symm.subset⟩) _ c he
    exact estBy_shift root par d _ a (R * W) (ht c) c he'

/-- **(C3) All sites.** Let `W ≥ (H + 2) E_r + M`, `ActBig n d ((H + 2) E_r)`, `0 ≤ δ ≤ 1`, and for every site
`c ≠ r` of height `≥ 1` of the subtree of `r` a seed budget `ℓ (ht c) ≤ M` as in `IsDaryTree.compl_window_ge`. Then
for every start `D₀`, `τ₁`, `R` and `L ≥ τ₁ + ht r R W`: the probability that `r` is established by `τ₁`, the path
avoids `persistEv`, and some site of height `≥ 1` of the subtree of `r` is not established by step `τ₁ + ht r R W`
is at most `n (19/20) ^ R`. -/
theorem IsDaryTree.compl_all_le (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r : Fin n} {ℓ : ℕ → ℕ} {M W : ℕ} {δ : ℝ} (hB : ActBig n d ((H + 2) * #(ownEdges root par r)))
    (hW : (H + 2) * #(ownEdges root par r) + M ≤ W) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hseed : ∀ c ∈ darySub par r, c ≠ r → 1 ≤ ht c →
      3 / 5 ≤ Rqc.wordProb (ownW q root par c) (ℓ (ht c))
          {γ' | estBy root par d (ht c) c (pathOf root par c γ' {c}) (ℓ (ht c))} ∧
        ℓ (ht c) ≤ M ∧
        (ℓ (ht c) : ℝ) ≤ (1 - δ) * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M ∧
        Real.exp (-(δ ^ 2 * ((#(ownEdges root par c) : ℝ) / #(ownEdges root par r)) * M / 2)) ≤ 1 / 25)
    (D₀ : Finset (Fin n)) (τ₁ R L : ℕ) (hL : τ₁ + ht r * R * W ≤ L) :
    Rqc.wordProb (ownW q root par r) L
      {γ | estBy root par d (ht r) r (pathOf root par r γ D₀) τ₁ ∧ γ ∉ persistEv root par ht d r D₀ L ∧
        ∃ x ∈ darySub par r, 1 ≤ ht x ∧
          ¬ estBy root par d (ht x) x (pathOf root par r γ D₀) (τ₁ + ht r * R * W)} ≤
      n * (19 / 20) ^ R := by
  classical
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  set S : Finset (Fin n) := (darySub par r).filter fun c => c ≠ r ∧ 1 ≤ ht c with hS
  have hmemS : ∀ {c}, c ∈ S ↔ c ∈ darySub par r ∧ c ≠ r ∧ 1 ≤ ht c := by
    intro c
    rw [hS, mem_filter]
  -- arithmetic of the steps
  have hstep : ∀ y, y ∈ darySub par r → y ≠ r →
      τ₁ + (ht r - ht (par y)) * R * W + R * W = τ₁ + (ht r - ht y) * R * W := by
    intro y hy hyr
    have hc : y ∈ daryChildren root par (par y) := mem_daryChildren.2 ⟨T.ne_root_compl hy hyr, rfl⟩
    have h1 := T.ht_child hc
    have h2 := T.ht_le_of_mem_darySub (par_mem_darySub hy hyr)
    have e : ht r - ht y = ht r - ht (par y) + 1 := by omega
    rw [e]
    ring
  have hle : ∀ y, τ₁ + (ht r - ht y) * R * W ≤ L := fun y =>
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.mul_le_mul_right R (Nat.sub_le _ _))) τ₁) hL
  have hsub : {γ : Fin L → OwnGate root par r |
      estBy root par d (ht r) r (pathOf root par r γ D₀) τ₁ ∧ γ ∉ persistEv root par ht d r D₀ L ∧
        ∃ x ∈ darySub par r, 1 ≤ ht x ∧
          ¬ estBy root par d (ht x) x (pathOf root par r γ D₀) (τ₁ + ht r * R * W)} ⊆
      ⋃ c ∈ S, complBadEv root par ht d r c (τ₁ + (ht r - ht (par c)) * R * W) R W D₀ := by
    rintro γ ⟨hr, hp, x, hx, hx1, hnx⟩
    by_contra hcon
    simp only [Set.mem_iUnion, not_exists] at hcon
    have key : ∀ k, ∀ y ∈ darySub par r, ht r - ht y = k → 1 ≤ ht y →
        estBy root par d (ht y) y (pathOf root par r γ D₀) (τ₁ + (ht r - ht y) * R * W) := by
      intro k
      induction k with
      | zero =>
        intro y hy hk _
        by_cases hyr : y = r
        · subst hyr
          simpa using hr
        · exfalso
          have hc : y ∈ daryChildren root par (par y) := mem_daryChildren.2 ⟨T.ne_root_compl hy hyr, rfl⟩
          have h1 := T.ht_child hc
          have h2 := T.ht_le_of_mem_darySub (par_mem_darySub hy hyr)
          omega
      | succ k ih =>
        intro y hy hk hy1
        by_cases hyr : y = r
        · subst hyr
          omega
        · have hc : y ∈ daryChildren root par (par y) := mem_daryChildren.2 ⟨T.ne_root_compl hy hyr, rfl⟩
          have h1 := T.ht_child hc
          have hzr : par y ∈ darySub par r := par_mem_darySub hy hyr
          have h2 := T.ht_le_of_mem_darySub hzr
          have hz := ih (par y) hzr (by omega) (by omega)
          have hwk : ∀ i < R, wkAt root par d 1 2 (ht (par y)) (par y)
              (pathOf root par r γ D₀ (τ₁ + (ht r - ht (par y)) * R * W + i * W)) := by
            intro i hi
            refine T.wkAt_of_estBy hp (Nat.le_add_right _ _) ?_ (ht (par y)) (par y) hzr rfl hz
            have := hle y
            rw [← hstep y hy hyr] at this
            have := Nat.mul_le_mul_right W hi.le
            omega
          have hnb := hcon y (hmemS.2 ⟨hy, hyr, hy1⟩)
          rw [← hstep y hy hyr]
          by_contra hne
          exact hnb ⟨hwk, hne⟩
    have hxe := key _ x hx rfl hx1
    refine hnx (estBy_mono root par d _ ?_ (ht x) x hxe)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.mul_le_mul_right R (Nat.sub_le _ _))) τ₁
  calc _ ≤ Rqc.wordProb (ownW q root par r) L
          (⋃ c ∈ S, complBadEv root par ht d r c (τ₁ + (ht r - ht (par c)) * R * W) R W D₀) :=
        wordProb_mono_compl hπ0 hsub
    _ ≤ ∑ c ∈ S, Rqc.wordProb (ownW q root par r) L
          (complBadEv root par ht d r c (τ₁ + (ht r - ht (par c)) * R * W) R W D₀) :=
        Rqc.wordProb_biUnion_le hπ0 S _
    _ ≤ ∑ _c ∈ S, (19 / 20 : ℝ) ^ R := by
        refine sum_le_sum fun c hc => ?_
        obtain ⟨hcr, hcr', hc1⟩ := hmemS.1 hc
        obtain ⟨hE, hℓM, hℓ, hexp⟩ := hseed c hcr hcr' hc1
        have hzH : ht (par c) ≤ H := T.ht_le _
        have hWc : (ht (par c) + 2) * #(ownEdges root par r) + M ≤ W :=
          le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) M) hW
        refine T.compl_bad_le hn hq hcr hcr' hc1
          (actBig_mono_compl hB (Nat.mul_le_mul_right _ (by omega))) hE hℓM hδ0 hδ1 hℓ hexp hWc D₀ _ R L ?_
        rw [hstep c hcr hcr']
        exact hle c
    _ = #S * (19 / 20 : ℝ) ^ R := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * (19 / 20 : ℝ) ^ R := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_le_univ S
        rw [Fintype.card_fin] at this
        exact_mod_cast this

end StrongDesign
