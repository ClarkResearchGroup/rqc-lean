import Designs.Strong.Additive.SecondMoments.Trees.Pulse.Start

/-!
# Seeding through a path: one window

Setting of `Designs/Strong/Additive/SecondMoments/Trees/Active/Act.lean`; Lemma 9 ("pulses") of
`Notes/13_12_tree_upper_bound_proof.tex` in the local clocks of its Section 10 (item "Seeding through a path"), for one
window.

The ambient chain is the chain of a site `r` (own-gate words of `r`, `E_r = #(ownEdges root par r) = 2 W`). Let
`z ∈ darySub par r`, `w₀` a descendant of `z` at depth `m ≥ 0` (`par^[m] w₀ = z`, `ht w₀ = j₀ ≥ 1`,
`ht z = j₀ + m`), and `c` a child of `z`. The path is `v k = par^[k] w₀` for `k ≤ m` and `v (m + 1) = c`; the edge
`{v k, v (k + 1)}` is owned by `o k` (`par^[k] w₀` for `k < m`, `c` for `k = m`). In a window of
`Ω = (j₀ + 2) E_r` gates: a pulse starts at some step `t < (j₀ + 1) E_r + W` with probability at least `1/10`
(`IsDaryTree.seed_start_ge`): `w₀` active and a `true` gate on `{v 0, v 1}`; then in the remaining `W` gates the
pulse passes `v 1, …, v m` (each within `W / m` gates, with probability at least
`σ (1 - 2 exp (-(1 - p) d / m))` each, `σ = seedSigma q d`) and makes `c` active. The two parts are combined by the
strong Markov property at the pulse start (`Rqc.wordEx_stopping`).

## Main results

* `pulse_factor_ge`: one stage of the pulse passes with probability at least `σ (1 - 2 exp (-(1 - p) d / m))`.
* `IsDaryTree.seed_pulse_ge`: the pulse passes all `m` stages within `W` gates with probability at least
  `(9/10) σ ^ m` when `m exp (-(1 - p) d / m) ≤ 1/20`.
* `IsDaryTree.seed_window_ge` (**one window**, (SW)): under `ActBig n d Ω` and `m exp (-(1 - p) d / m) ≤ 1/20`, for
  every `D` at which `w₀` is weakly good (`wkAt root par d 1 2 j₀ w₀ D`),
  `(9/100) σ ^ m ≤ P (c is in the chain of r at some step s ≤ Ω)`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

/-! ## One stage of the pulse -/

theorem seed_exp_fifth_le_two : Real.exp (1 / 5) ≤ 2 := by
  have h1 : 1 - 1 / 5 ≤ Real.exp (-(1 / 5)) := by linarith [Real.add_one_le_exp (-(1 / 5))]
  have h2 : Real.exp (1 / 5) * Real.exp (-(1 / 5)) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (1 / 5)]

/-- **One stage.** With `a = 2 p / E`, `b = (1 - p) c / E`, `2 d ≤ c ≤ 2 (d + 1)`, `E = 2 W ≥ 2 (d + 1)` and
`R ≥ W / m - 1`: `σ (1 - 2 exp (-(1 - p) d / m)) ≤ pulseStageF a (1 - a - b) R`. -/
theorem pulse_factor_ge {p d c E W m : ℝ} {R : ℕ} (hp : 4 / 5 ≤ p) (hp1 : p ≤ 1) (hd : 1 ≤ d) (hE : E = 2 * W)
    (hWd : d + 1 ≤ W) (hc1 : 2 * d ≤ c) (hc2 : c ≤ 2 * (d + 1)) (hab : p * 2 / E + (1 - p) * c / E ≤ 1)
    (hm : 1 ≤ m) (hR : W / m - 1 ≤ R) :
    p / (p + (1 - p) * (d + 1)) * (1 - 2 * Real.exp (-((1 - p) * d / m))) ≤
      Rqc.pulseStageF (p * 2 / E) (1 - p * 2 / E - (1 - p) * c / E) R := by
  have hE0 : 0 < E := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : 0 ≤ 1 - p := by linarith
  have ha0 : 0 < p * 2 / E := by positivity
  have hb0 : 0 ≤ (1 - p) * c / E := div_nonneg (mul_nonneg hq0 (by linarith)) hE0.le
  rw [Rqc.pulseStageF_eq (by linarith)]
  set a := p * 2 / E with ha
  set b := (1 - p) * c / E with hb
  -- the ratio
  have h1 : p / (p + (1 - p) * (d + 1)) ≤ a / (a + b) := by
    have hr : a / (a + b) = 2 * p / (2 * p + (1 - p) * c) := by
      rw [ha, hb]
      field_simp
    rw [hr, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hc2 (mul_nonneg (by linarith : (0 : ℝ) ≤ p) hq0)]
  -- the resolution
  have h2 : (1 - a - b) ^ R ≤ 2 * Real.exp (-((1 - p) * d / m)) := by
    have hc0 : 0 ≤ 1 - a - b := by linarith
    have hce : 1 - a - b ≤ Real.exp (-(a + b)) := by linarith [Real.add_one_le_exp (-(a + b))]
    have hpow : (1 - a - b) ^ R ≤ Real.exp (-((a + b) * R)) := by
      calc (1 - a - b) ^ R ≤ Real.exp (-(a + b)) ^ R := pow_le_pow_left₀ hc0 hce R
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have hbd : (1 - p) * d / W ≤ b := by
      rw [hb, hE, div_le_div_iff₀ hW0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hc1 hq0]
    have hsmall : (1 - p) * d / W ≤ 1 / 5 := by
      rw [div_le_iff₀ hW0]
      nlinarith
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hb0' : 0 ≤ (1 - p) * d / W := by positivity
    have hkey : (1 - p) * d / m - 1 / 5 ≤ (a + b) * R := by
      have e1 : (1 - p) * d / W * (W / m - 1) = (1 - p) * d / m - (1 - p) * d / W := by
        field_simp
      calc (1 - p) * d / m - 1 / 5 ≤ (1 - p) * d / W * (W / m - 1) := by rw [e1]; linarith
        _ ≤ (1 - p) * d / W * R := mul_le_mul_of_nonneg_left hR hb0'
        _ ≤ (a + b) * R := mul_le_mul_of_nonneg_right (by linarith) hR0
    calc (1 - a - b) ^ R ≤ Real.exp (-((a + b) * R)) := hpow
      _ ≤ Real.exp (1 / 5 + -((1 - p) * d / m)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (1 / 5) * Real.exp (-((1 - p) * d / m)) := Real.exp_add _ _
      _ ≤ 2 * Real.exp (-((1 - p) * d / m)) :=
        mul_le_mul_of_nonneg_right seed_exp_fifth_le_two (Real.exp_pos _).le
  have hσ0 : 0 ≤ p / (p + (1 - p) * (d + 1)) := div_nonneg (by linarith) (by nlinarith)
  have hR1 : (1 - a - b) ^ R ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hab0 : 0 ≤ a / (a + b) := div_nonneg ha0.le (by linarith)
  by_cases hε : 0 ≤ 1 - 2 * Real.exp (-((1 - p) * d / m))
  · exact mul_le_mul h1 (by linarith) hε hab0
  · push Not at hε
    calc p / (p + (1 - p) * (d + 1)) * (1 - 2 * Real.exp (-((1 - p) * d / m))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hσ0 hε.le
      _ ≤ _ := mul_nonneg hab0 (by linarith)

/-! ## The path -/

/-- The path of the pulse: `par^[k] w₀` for `k ≤ m`, then `c`. -/
def seedPathV (par : Fin n → Fin n) (w₀ c : Fin n) (m k : ℕ) : Fin n := if k ≤ m then par^[k] w₀ else c

/-- The owner of the edge `{seedPathV k, seedPathV (k + 1)}`. -/
def seedPathO (par : Fin n → Fin n) (w₀ c : Fin n) (m k : ℕ) : Fin n := if k < m then par^[k] w₀ else c

/-- The hypotheses on the path, collected. -/
structure SeedPath (T : IsDaryTree d H root par ht) (r z w₀ c : Fin n) (m j₀ : ℕ) : Prop where
  hj : 1 ≤ j₀
  hw₀ : ht w₀ = j₀
  hz : par^[m] w₀ = z
  hzh : ht z = j₀ + m
  hzr : z ∈ darySub par r
  hc : c ∈ daryChildren root par z

namespace SeedPath

variable {T : IsDaryTree d H root par ht} {r z w₀ c : Fin n} {m j₀ : ℕ}

theorem hzh' (P : SeedPath T r z w₀ c m j₀) : ht (par^[m] w₀) = ht w₀ + m := by
  rw [P.hz, P.hzh, P.hw₀]

theorem vo (P : SeedPath T r z w₀ c m j₀) : ∀ k < m + 1,
    (seedPathV par w₀ c m k = seedPathO par w₀ c m k ∧
        seedPathV par w₀ c m (k + 1) = par (seedPathO par w₀ c m k)) ∨
      (seedPathV par w₀ c m k = par (seedPathO par w₀ c m k) ∧
        seedPathV par w₀ c m (k + 1) = seedPathO par w₀ c m k) := by
  intro k hk
  unfold seedPathV seedPathO
  by_cases hkm : k < m
  · left
    rw [ite_eq_left hkm.le, ite_eq_left hkm, ite_eq_left (show k + 1 ≤ m by omega), Function.iterate_succ_apply']
    exact ⟨rfl, rfl⟩
  · right
    have hk' : k = m := by omega
    subst hk'
    rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl k), ite_eq_right (by omega), P.hz, (mem_daryChildren.1 P.hc).2]
    exact ⟨rfl, rfl⟩

theorem sub_z (P : SeedPath T r z w₀ c m j₀) : darySub par z ⊆ darySub par r := darySub_subset_of_mem P.hzr

theorem v_mem (P : SeedPath T r z w₀ c m j₀) : ∀ k ≤ m + 1, seedPathV par w₀ c m k ∈ darySub par r := by
  intro k hk
  unfold seedPathV
  split_ifs with h
  · apply P.sub_z
    rw [← P.hz]
    exact seed_iterate_mem_darySub h
  · exact P.sub_z (child_mem_darySub (mem_darySub_self z) P.hc)

theorem o_mem (P : SeedPath T r z w₀ c m j₀) (k : ℕ) : seedPathO par w₀ c m k ∈ darySub par r := by
  unfold seedPathO
  split_ifs with h
  · apply P.sub_z
    rw [← P.hz]
    exact seed_iterate_mem_darySub h.le
  · exact P.sub_z (child_mem_darySub (mem_darySub_self z) P.hc)

theorem o_ne_root (P : SeedPath T r z w₀ c m j₀) (k : ℕ) : seedPathO par w₀ c m k ≠ root := by
  unfold seedPathO
  split_ifs with h
  · exact T.seed_iterate_ne_root P.hzh' h
  · exact (mem_daryChildren.1 P.hc).1

theorem ht_v (P : SeedPath T r z w₀ c m j₀) {k : ℕ} (hk : k ≤ m) : ht (seedPathV par w₀ c m k) = j₀ + k := by
  unfold seedPathV
  rw [ite_eq_left hk, T.seed_ht_iterate_eq P.hzh' hk, P.hw₀]

theorem w₀_mem (P : SeedPath T r z w₀ c m j₀) : w₀ ∈ darySub par r := by
  have h := P.v_mem 0 (Nat.zero_le _)
  simpa [seedPathV] using h

theorem two_le_ht_r (P : SeedPath T r z w₀ c m j₀) (hm : 1 ≤ m) : 2 ≤ ht r := by
  have h1 := T.ht_le_of_mem_darySub P.hzr
  have h2 := P.hzh
  have h3 := P.hj
  omega

end SeedPath

/-- The pulse automaton of the path. -/
abbrev seedPulseA (root : Fin n) (par : Fin n → Fin n) (r w₀ c : Fin n) (m : ℕ) (k : ℕ) :
    Finset (OwnGate root par r) :=
  seedTrueOn root par r (seedPathO par w₀ c m k)

abbrev seedPulseB (root : Fin n) (par : Fin n → Fin n) (r w₀ c : Fin n) (m : ℕ) (k : ℕ) :
    Finset (OwnGate root par r) :=
  seedFalseAt root par r (seedPathV par w₀ c m k)

/-- **The pulse passes.** With `E_r = 2 W` and `m exp (-(1 - p) d / m) ≤ 1/20`, the pulse automaton of the path,
started at `v 1`, reaches `c` within `W` own gates of `r` with probability at least `(9/10) σ ^ m`. -/
theorem IsDaryTree.seed_pulse_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ c : Fin n} {m j₀ : ℕ} (P : SeedPath T r z w₀ c m j₀) (hd : 1 ≤ d) {W : ℕ}
    (hW : #(ownEdges root par r) = 2 * W)
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20) :
    9 / 10 * seedSigma q d ^ m ≤
      Rqc.pulseProb (ownW q root par r) (seedPulseA root par r w₀ c m) (seedPulseB root par r w₀ c m) (m + 1) 1 W := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  have hAB : ∀ k, Disjoint (seedPulseA root par r w₀ c m k) (seedPulseB root par r w₀ c m k) :=
    fun k => seed_disjoint_trueOn_falseAt r _ _
  have hp := coefP_ge q hq
  have hp1 := Coins.coefP_le_one q
  set ε := 2 * Real.exp (-((1 - coefP q) * d / m)) with hεdef
  set σ := seedSigma q d with hσdef
  have hσ0 : 0 ≤ σ := div_nonneg (by linarith) (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hε2 : ε ≤ 2 := by
    have : Real.exp (-((1 - coefP q) * d / m)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have : 0 ≤ (1 - coefP q) * d / m := by
          apply div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d)) (Nat.cast_nonneg m)
        linarith)
    linarith
  have hmε : (m : ℝ) * ε ≤ 1 / 10 := by rw [hεdef]; nlinarith
  set R := W / m with hRdef
  -- each stage
  have hfac : ∀ i ∈ Ico 1 (m + 1), σ * (1 - ε) ≤
      Rqc.pulseStageF (∑ x ∈ seedPulseA root par r w₀ c m i, ownW q root par r x)
        (1 - ∑ x ∈ seedPulseA root par r w₀ c m i, ownW q root par r x -
          ∑ x ∈ seedPulseB root par r w₀ c m i, ownW q root par r x) R := by
    intro i hi
    rw [mem_Ico] at hi
    have hm1 : 1 ≤ m := by omega
    have hEge := T.card_ownEdges_ge (P.two_le_ht_r hm1) hd
    rw [T.seed_mass_trueOn q (P.o_mem i) (P.o_ne_root i), seed_mass_falseAt]
    have hvi := P.v_mem i (by omega)
    have hhti : 1 ≤ ht (seedPathV par w₀ c m i) := by rw [P.ht_v (by omega)]; omega
    have hc1 := T.seed_card_incE_ge hvi hhti
    have hc2 := T.seed_card_incE_le (z := r) hhti
    have hab := Rqc.pulse_mass_add_le_one hπ0 hπ1 (hAB i)
    rw [T.seed_mass_trueOn q (P.o_mem i) (P.o_ne_root i), seed_mass_falseAt] at hab
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hR : (W : ℝ) / m - 1 ≤ R := by
      have h1 := Nat.lt_div_mul_add (a := W) (b := m) (by omega)
      have h2 : (W : ℝ) < R * m + m := by rw [hRdef]; exact_mod_cast h1
      rw [div_sub_one hmpos.ne', div_le_iff₀ hmpos]
      linarith
    exact pulse_factor_ge hp hp1 (by exact_mod_cast hd) (by rw [hW]; push_cast; ring)
      (by have : 2 * (d + 1) ≤ 2 * W := hW ▸ hEge; exact_mod_cast (by omega : d + 1 ≤ W))
      (by exact_mod_cast hc1) (by exact_mod_cast hc2) hab (by exact_mod_cast hm1) hR
  have hprod : (σ * (1 - ε)) ^ m ≤ Rqc.pulseProb (ownW q root par r) (seedPulseA root par r w₀ c m)
      (seedPulseB root par r w₀ c m) (m + 1) 1 W := by
    have h1 : ∏ _i ∈ Ico 1 (m + 1), σ * (1 - ε) ≤ ∏ i ∈ Ico 1 (m + 1),
        Rqc.pulseStageF (∑ x ∈ seedPulseA root par r w₀ c m i, ownW q root par r x)
          (1 - ∑ x ∈ seedPulseA root par r w₀ c m i, ownW q root par r x -
            ∑ x ∈ seedPulseB root par r w₀ c m i, ownW q root par r x) R := by
      refine prod_le_prod₀ (fun i hi => ?_) hfac
      have hm1 : 1 ≤ m := by rw [mem_Ico] at hi; omega
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      exact mul_nonneg hσ0 (by nlinarith)
    rw [prod_const, Nat.card_Ico, Nat.add_sub_cancel] at h1
    refine h1.trans ((Rqc.pulseProb_chain hπ0 hπ1 _ _ (m + 1) hAB R m 1 (by omega)).trans ?_)
    exact Rqc.pulseProb_mono hπ0 hπ1 _ _ _ hAB 1 (Nat.div_mul_le_self W m |>.trans' (by rw [mul_comm]))
  have hbern : 1 - (m : ℝ) * ε ≤ (1 - ε) ^ m := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) m
    rw [← sub_eq_add_neg] at this
    linarith
  calc 9 / 10 * σ ^ m ≤ σ ^ m * (1 - (m : ℝ) * ε) := by
        have := pow_nonneg hσ0 m
        nlinarith
    _ ≤ σ ^ m * (1 - ε) ^ m := mul_le_mul_of_nonneg_left hbern (pow_nonneg hσ0 m)
    _ = (σ * (1 - ε)) ^ m := (mul_pow σ (1 - ε) m).symm
    _ ≤ _ := hprod

/-! ## One window -/

theorem seedPathV_zero (par : Fin n → Fin n) (w₀ c : Fin n) (m : ℕ) : seedPathV par w₀ c m 0 = w₀ := by
  simp [seedPathV]

theorem seedPathV_last (par : Fin n → Fin n) (w₀ c : Fin n) (m : ℕ) : seedPathV par w₀ c m (m + 1) = c := by
  simp [seedPathV]

/-- **One window** (SW). The ambient chain is the chain of `r`, `Ω = (j₀ + 2) E_r`. Let `P : SeedPath T r z w₀ c m j₀`
(`z ∈ darySub par r`, `par^[m] w₀ = z`, `ht w₀ = j₀ ≥ 1`, `ht z = j₀ + m`, `c` a child of `z`; `m = 0` allowed),
`ActBig n d Ω` and `m exp (-(1 - p) d / m) ≤ 1/20`. For every `D` at which `w₀` is weakly good, the probability
that `c` is in the chain of `r` from `D` at some step `s ≤ Ω` is at least `(9/100) σ ^ m`. -/
theorem IsDaryTree.seed_window_ge (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) {q : ℕ} (hq : 2 ≤ q)
    {r z w₀ c : Fin n} {m j₀ : ℕ} (P : SeedPath T r z w₀ c m j₀)
    (hB : ActBig n d ((j₀ + 2) * #(ownEdges root par r)))
    (hseed : (m : ℝ) * Real.exp (-((1 - coefP q) * d / m)) ≤ 1 / 20)
    (D : Finset (Fin n)) (hwk : wkAt root par d 1 2 j₀ w₀ D) :
    9 / 100 * seedSigma q d ^ m ≤ Rqc.wordProb (ownW q root par r) ((j₀ + 2) * #(ownEdges root par r))
      {γ | ∃ s ≤ (j₀ + 2) * #(ownEdges root par r), c ∈ pathOf root par r γ D s} := by
  have hπ0 : ∀ x, 0 ≤ ownW q root par r x := ownW_nonneg q root par r
  have hπ1 : ∑ x, ownW q root par r x = 1 := T.sum_ownW hn q r
  obtain ⟨W, hW⟩ : ∃ W, #(ownEdges root par r) = 2 * W := ⟨_, T.card_treeEdgesIn _⟩
  have hL : (j₀ + 2) * #(ownEdges root par r) = ((j₀ + 1) * #(ownEdges root par r) + W) + W := by
    rw [hW]; ring
  have hB1 : ActBig n d ((j₀ + 1) * #(ownEdges root par r) + W) :=
    ⟨hB.1, hB.2.1, le_trans (by rw [hL]; omega) hB.2.2⟩
  have hstart := T.seed_start_ge hn hq P.w₀_mem P.hj P.hw₀ D hwk (P.o_mem 0) (P.o_ne_root 0) hW hB1
  have hpulse := T.seed_pulse_ge hn hq P (by have := hB.1; omega) hW hseed
  rw [hL]
  generalize (j₀ + 1) * #(ownEdges root par r) = t₀ at hstart ⊢
  generalize hL₁ : t₀ + W = L₁ at hstart ⊢
  -- the stopping index and the two factors
  let Pst : ℕ → (Fin L₁ → OwnGate root par r) → Prop := fun t ω =>
    seedStartAt root par r w₀ (seedPathO par w₀ c m 0) D t₀ t ω
  have hP : ∀ t ω ω', (∀ s : Fin L₁, (s : ℕ) ≤ t → ω s = ω' s) → (Pst t ω ↔ Pst t ω') :=
    fun t ω ω' h => seedStartAt_congr r w₀ _ D t₀ t ω ω' h
  let Fh : (Fin L₁ → OwnGate root par r) → ℝ := fun ω =>
    ({ω | ∃ t, t < L₁ ∧ Pst t ω} : Set (Fin L₁ → OwnGate root par r)).indicator (fun _ => (1 : ℝ)) ω
  let Gp : (Fin W → OwnGate root par r) → ℝ := fun η =>
    ({η | Rqc.wordRun (Rqc.pulseStep (seedPulseA root par r w₀ c m) (seedPulseB root par r w₀ c m) (m + 1))
      (some 1) η = some (m + 1)} : Set (Fin W → OwnGate root par r)).indicator (fun _ => (1 : ℝ)) η
  have hstop := Rqc.wordEx_stopping (π := ownW q root par r) (m := W) hπ1 (Rqc.seedHitIdx Pst)
    (Rqc.seedHitIdx_le Pst) (fun ω ω' h => (Rqc.seedHitIdx_stop Pst hP ω ω' h).1) Fh
    (fun ω ω' h => indicator_one_congr (Rqc.seedHitIdx_stop Pst hP ω ω' h).2) Gp
  -- the pathwise step
  have hpt : ∀ γ : Fin (L₁ + W) → OwnGate root par r,
      Fh (Rqc.wordInit γ) * Gp (Rqc.wordWindow (Rqc.seedHitIdx Pst (Rqc.wordInit γ))
        (Rqc.seedHitIdx_le Pst _) γ) ≤
      ({γ | ∃ s ≤ L₁ + W, c ∈ pathOf root par r γ D s} : Set (Fin (L₁ + W) → OwnGate root par r)).indicator
        (fun _ => (1 : ℝ)) γ := by
    intro γ
    have hnn := Set.indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1))
      (s := ({γ | ∃ s ≤ L₁ + W, c ∈ pathOf root par r γ D s} : Set (Fin (L₁ + W) → OwnGate root par r))) γ
    by_cases hF : ∃ t, t < L₁ ∧ Pst t (Rqc.wordInit γ)
    swap
    · simp only [Fh, Set.indicator_of_notMem (show Rqc.wordInit γ ∉ {ω | ∃ t, t < L₁ ∧ Pst t ω} from hF),
        zero_mul]
      exact hnn
    by_cases hG : Rqc.wordRun (Rqc.pulseStep (seedPulseA root par r w₀ c m) (seedPulseB root par r w₀ c m)
      (m + 1)) (some 1) (Rqc.wordWindow (Rqc.seedHitIdx Pst (Rqc.wordInit γ)) (Rqc.seedHitIdx_le Pst _) γ) =
        some (m + 1)
    swap
    · simp only [Gp, Set.indicator_of_notMem (show _ ∉ {η : Fin W → OwnGate root par r | Rqc.wordRun
        (Rqc.pulseStep (seedPulseA root par r w₀ c m) (seedPulseB root par r w₀ c m) (m + 1)) (some 1) η =
          some (m + 1)} from hG), mul_zero]
      exact hnn
    obtain ⟨t, htL, ⟨h1, -, h3, h4⟩, hτeq⟩ := Rqc.seed_hit_of_hitIdx Pst (Rqc.wordInit γ) hF
    rw [seed_wordTake_wordInit γ h1.le (by omega)] at h3
    have hv1 : seedPathV par w₀ c m 1 ∈ localRun root par r (wordTake γ (t + 1) (by omega)) D := by
      rw [seed_localRun_wordTake_succ]
      have h4' : γ ⟨t, by omega⟩ ∈ seedTrueOn root par r (seedPathO par w₀ c m 0) := h4
      rw [seedTrueOn, mem_filter] at h4'
      obtain ⟨-, hβ, he⟩ := h4'
      obtain ⟨x, hx, hxo⟩ := mem_treeEdgesIn.1 he
      rw [mem_singleton] at hx
      subst hx
      show _ ∈ stepIn (darySub par r) _ (γ ⟨t, by omega⟩).1.1 (γ ⟨t, by omega⟩).1.2
      rw [hβ]
      refine seed_mem_stepIn_of_owner_true hxo (P.vo 0 (by omega)) ?_ (P.v_mem 1 (by omega))
      rw [seedPathV_zero]
      exact h3
    have hC : seedPathV par w₀ c m 1 ∈
        localRun root par r (wordTake γ (Rqc.seedHitIdx Pst (Rqc.wordInit γ)) (by
          have := Rqc.seedHitIdx_le Pst (Rqc.wordInit γ); omega)) D := by
      rw [localRun_wordTake_congr γ D hτeq _ (by omega)]
      exact hv1
    have hvis := visits_of_pulse (seedPathV par w₀ c m) (seedPathO par w₀ c m) (m + 1) P.vo P.v_mem _ 1 _ hC hG
    rw [wordVisits_ownStep_iff] at hvis
    obtain ⟨k, hk, hck⟩ := hvis
    rw [localRun_wordWindow γ (Rqc.seedHitIdx_le Pst _) hk D] at hck
    have hck' : c ∈ localRun root par r (wordTake γ (Rqc.seedHitIdx Pst (Rqc.wordInit γ) + k) (by
        have := Rqc.seedHitIdx_le Pst (Rqc.wordInit γ); omega)) D := by
      have := hck
      simp only [Set.mem_ofPred_eq, seedPathV_last] at this
      exact this
    have hle : Rqc.seedHitIdx Pst (Rqc.wordInit γ) + k ≤ L₁ + W := by
      have := Rqc.seedHitIdx_le Pst (Rqc.wordInit γ); omega
    rw [Set.indicator_of_mem (show γ ∈ {γ | ∃ s ≤ L₁ + W, c ∈ pathOf root par r γ D s} from
      ⟨_, hle, by rw [pathOf_eq γ D hle]; exact hck'⟩)]
    simp only [Fh, Gp, Set.indicator_of_mem (show Rqc.wordInit γ ∈ {ω | ∃ t, t < L₁ ∧ Pst t ω} from hF),
      Set.indicator_of_mem (show _ ∈ {η : Fin W → OwnGate root par r | Rqc.wordRun
        (Rqc.pulseStep (seedPulseA root par r w₀ c m) (seedPulseB root par r w₀ c m) (m + 1)) (some 1) η =
          some (m + 1)} from hG), mul_one, le_refl]
  have hσ0 : 0 ≤ 9 / 10 * seedSigma q d ^ m := by
    have hp := coefP_ge q hq
    have hp1 := Coins.coefP_le_one q
    have : 0 ≤ seedSigma q d := div_nonneg (by linarith) (by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    positivity
  calc 9 / 100 * seedSigma q d ^ m = 1 / 10 * (9 / 10 * seedSigma q d ^ m) := by ring
    _ ≤ Rqc.wordEx (ownW q root par r) L₁ Fh * Rqc.wordEx (ownW q root par r) W Gp :=
        mul_le_mul hstart hpulse hσ0 (Rqc.wordProb_nonneg hπ0 _)
    _ = _ := hstop.symm
    _ ≤ _ := Rqc.wordEx_mono hπ0 hpt

end StrongDesign
