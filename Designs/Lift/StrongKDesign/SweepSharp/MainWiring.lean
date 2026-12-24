import StrongKDesign.SweepSharp.Small
import StrongKDesign.SweepSharp.Reassemble
import StrongKDesign.Mono

/-!
# Consecutive sweeps: from the decay of the harmonic sectors to the middle conclusion

The part of the sharp middle theorem that does not depend on how the harmonic sectors decay. A circuit is a seed `W`,
arbitrary gates `x`, a block `B` of consecutive sweeps and arbitrary gates `y`. Split `B = B₁ B₂`. If after `W x B₁`
every harmonic sector `a + b ≤ k` is within relative entropy `θ²/4` of Haar (`HarmLe`), then `B₂`, of `mwN2`
sweeps, finishes by Hilbert–Schmidt contraction. `mwN2` is of order `log (k/θ)`.

## Main results

* `middleWinAt_of_forward`: both orders of `MiddleWinAt` follow from the forward errors of `W x B y`;
* `aFwdLe_of_harm`: harmonic decay after a prefix and a contracting block give the forward errors;
* `harmLe_of_ordinary_mixed`: the harmonic hypothesis from the ordinary sectors and the `Q` sectors;
* **`middleWinAt_sweeps_of_harm`**: the middle conclusion from the harmonic decay along `N₁` sweeps;
* `middleWinAt_smallN_sweeps`: the middle conclusion for `n ≤ C_b log (2nk/θ)`, with `O(k log (2nk/θ))` sweeps.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k g : ℕ} {γ θ η : ℝ}

/-- The averaged law depends only on the list of gates. -/
theorem lawAvg_eq_of_ofFn_eq {L L' : ℕ} {S : Fin L → Edge n} {S' : Fin L' → Edge n}
    (h : List.ofFn S = List.ofFn S') : lawAvg (q := q) S = lawAvg S' := by
  cases List.ofFn_inj'.1 h
  rfl

/-- **Both orders from the forward one.** If the window class is closed under reversal, `MiddleWinAt` follows from the
forward errors of every list `W x B y`, with `W` a seed of `(1,1)` error `η` and `B` in the class. -/
theorem middleWinAt_of_forward {Pw : List (Edge n) → Prop} (hrev : ∀ B, Pw B → Pw B.reverse)
    (h : ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W η → ∀ x B y : List (Edge n), Pw B →
      AFwdLe (lawAvg (q := q) (List.ofFn W ++ (x ++ (B ++ y))).get) k θ) :
    MiddleWinAt n q k Pw θ 1 η := by
  intro a b W T hW hT
  obtain ⟨x, B, y, hB, -, hl⟩ := hasWindowsL_succ.1 ((hasWindows_iff T 1 _).1 hT)
  constructor
  · have e : lawAvg (q := q) (cat W T) = lawAvg (List.ofFn W ++ (x ++ (B ++ y))).get := by
      refine lawAvg_eq_of_ofFn_eq ?_
      rw [List.ofFn_get, ← hl]
      exact List.ofFn_fin_append W T
    rw [e]
    exact h a W hW x B y hB
  · have hrevW : MErrLe (q := q) (rev W) η := by
      refine ⟨?_, ?_⟩
      · rw [← lawInvAvg_eq_lawAvg_rev]
        exact hW.2
      · have e : rev (rev W) = W := funext fun i => congrArg W (Fin.rev_rev i)
        rw [lawInvAvg_eq_lawAvg_rev, e]
        exact hW.1
    have e : lawInvAvg (q := q) (cat T W) =
        lawAvg (List.ofFn (rev W) ++ (y.reverse ++ (B.reverse ++ x.reverse))).get := by
      rw [lawInvAvg_eq_lawAvg_rev]
      refine lawAvg_eq_of_ofFn_eq ?_
      have h1 : ∀ {m : ℕ} (V : Fin m → Edge n), List.ofFn (rev V) = (List.ofFn V).reverse :=
        fun V => ofFn_comp_rev' V
      rw [List.ofFn_get, h1, h1, show List.ofFn (cat T W) = List.ofFn T ++ List.ofFn W from
        List.ofFn_fin_append T W, hl]
      simp only [List.reverse_append, List.append_assoc]
    rw [e]
    exact h a (rev W) hrevW _ _ _ (hrev B hB)

/-- **The forward errors from the harmonic sectors.** `pre` brings the harmonic sectors `a + b ≤ k` within relative
entropy `t`, then `B` contracts the squared Hilbert–Schmidt norm off Haar by `c`; gates `y` may follow. -/
theorem aFwdLe_of_harm (hq : 1 ≤ q) (pre B y : List (Edge n)) {t c : ℝ} (ht : 0 ≤ t) (hc0 : 0 ≤ c)
    (hharm : ∀ a b : ℕ, a + b ≤ k → HarmLe n q a b (fun _ : Unit => 1) (fun _ => pre) t)
    (hc : ∀ p r : ℕ, 1 ≤ p + r → p + r ≤ k → HsContr n q p r (fun _ : Unit => 1) (fun _ => B) c)
    (hθ : Real.sqrt t + Real.sqrt (c * k) / 2 ≤ θ) :
    AFwdLe (lawAvg (q := q) (pre ++ (B ++ y)).get) k θ := by
  intro p r hpr
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  rcases Nat.eq_zero_or_pos (p + r) with h0 | hr
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ r = 0 := by omega
    exact parErrLe_lawAvg_of_Drel _ 0 0 hθ0 (secLe_two_sq_iff.mp (secLe_zero_zero hq _ (by positivity)))
  · have hmin : Real.sqrt (c * (min p r : ℕ)) ≤ Real.sqrt (c * k) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hc0)
      exact_mod_cast (by omega : min p r ≤ k)
    have h := parErrLe_cat_of_harm (q := q) (p := p) (r := r) (t := t) (c := c) (θ := θ) hq pre.get B.get ht hc0
      (fun j a b ha hb => by rw [List.ofFn_get]; exact hharm a b (by omega))
      (by rw [List.ofFn_get]; exact hc p r hr hpr) (by linarith)
    have h' := parErrLe_cat_right (cat pre.get B.get) y.get h
    have e : lawAvg (q := q) (cat (cat pre.get B.get) y.get) = lawAvg (pre ++ (B ++ y)).get := by
      refine lawAvg_eq_of_ofFn_eq ?_
      have h2 : ∀ {a b : ℕ} (S : Fin a → Edge n) (T : Fin b → Edge n),
          List.ofFn (cat S T) = List.ofFn S ++ List.ofFn T := fun S T => List.ofFn_fin_append S T
      rw [h2, h2, List.ofFn_get, List.ofFn_get, List.ofFn_get, List.ofFn_get, List.append_assoc]
    rwa [e] at h'

/-- **The harmonic hypothesis from the sector bounds**: the sectors with `p = 0` or `p' = 0` and the `Q` sectors. -/
theorem harmLe_of_ordinary_mixed (hq : 1 ≤ q) {t : ℝ} (ht : 0 ≤ t) (l : List (Edge n))
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → 1 ≤ p + p' → p + p' ≤ k → SecLe n q p p' l t)
    (hQ : ∀ r r', r + r' + 2 ≤ k → QSecLe n q r r' l t) (a b : ℕ) (hab : a + b ≤ k) :
    HarmLe n q a b (fun _ : Unit => 1) (fun _ => l) t := by
  by_cases h : a = 0 ∨ b = 0
  · refine harmLe_of_secLe ht ?_
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hr
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      exact secLe_zero_zero hq l ht
    · exact hord a b h hr hab
  · obtain ⟨r, rfl⟩ : ∃ r, a = r + 1 := ⟨a - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', b = r' + 1 := ⟨b - 1, by omega⟩
    exact harmLe_of_qsecLe (hQ r r' (by omega))

/-! ## The contracting block -/

/-- The number of sweeps of the contracting block, `⌈log (k/θ²) / log (1 + γ²/(2g²))⌉`. -/
def mwN2 (k g : ℕ) (γ θ : ℝ) : ℕ := ⌈Real.log (k / θ ^ 2) / Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2))⌉₊

theorem sweepRate_pow_mul_le (hg : 1 ≤ g) (hγ : 0 < γ) (hk : 1 ≤ k) (hθ : 0 < θ) {M : ℕ}
    (hM : mwN2 k g γ θ ≤ M) : sweepRate g γ ^ M * k ≤ θ ^ 2 := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : 0 < γ ^ 2 / (2 * (g : ℝ) ^ 2) := by positivity
  set r : ℝ := Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) with hr
  have hr0 : 0 < r := Real.log_pos (by linarith)
  have h1 : Real.log (k / θ ^ 2) ≤ M * r := by
    rw [← div_le_iff₀ hr0]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hM)
  have h2 : (k : ℝ) / θ ^ 2 ≤ (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) ^ M := by
    have h := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by positivity), Real.exp_nat_mul, hr, Real.exp_log (by linarith)] at h
  unfold sweepRate
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

/-- `log (2nk/θ) ≥ 1`, `log (2k) ≥ 1`, `log (2k) ≤ log (2nk/θ)` and `log (2nk/(θ²/4)) ≤ 2 log (2nk/θ)`. -/
theorem mw_logs (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    1 ≤ Real.log (2 * n * k / θ) ∧ 1 ≤ Real.log (2 * k) ∧ Real.log (2 * k) ≤ Real.log (2 * n * k / θ) ∧
      Real.log (2 * n * k / (θ ^ 2 / 4)) ≤ 2 * Real.log (2 * n * k / θ) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_two_gt_d9
  have h4 : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have hL : 1 ≤ Real.log (2 * k) := h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have h2k : (2 * k : ℝ) ≤ 2 * n * k / θ := by
    rw [le_div_iff₀ hθ]
    nlinarith
  have hLΛ := Real.log_le_log (by positivity) h2k
  refine ⟨hL.trans hLΛ, hL, hLΛ, ?_⟩
  have hX : (0 : ℝ) < 2 * n * k / θ := by positivity
  have h8 : 4 / θ ≤ 2 * n * k / θ := div_le_div_of_nonneg_right (by nlinarith) hθ.le
  have e : (2 * n * k / (θ ^ 2 / 4) : ℝ) = (2 * n * k / θ) * (4 / θ) := by
    field_simp
  rw [e, Real.log_mul hX.ne' (by positivity)]
  linarith [Real.log_le_log (by positivity) h8]

/-- The contracting block is short: `mwN2 ≤ (2 / log (1 + γ²/(2g²)) + 1) log (2nk/θ)`. -/
theorem mwN2_le (hg : 1 ≤ g) (hγ : 0 < γ) (hk : 2 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) :
    (mwN2 k g γ θ : ℝ) ≤ (2 / Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) + 1) * Real.log (2 * n * k / θ) := by
  obtain ⟨hΛ1, -, -, -⟩ := mw_logs hk hn hθ hθ2
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 < γ ^ 2 / (2 * (g : ℝ) ^ 2) := by positivity
  set r : ℝ := Real.log (1 + γ ^ 2 / (2 * (g : ℝ) ^ 2)) with hr
  have hr0 : 0 < r := Real.log_pos (by linarith)
  set Λ := Real.log (2 * n * k / θ) with hΛ
  have h1 : Real.log (k / θ ^ 2) ≤ 2 * Λ := by
    have h : (k : ℝ) / θ ^ 2 ≤ (2 * n * k / θ) ^ 2 := by
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (k : ℝ) ≤ 2 * n * k := by nlinarith
      nlinarith
    have h' := Real.log_le_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at h'
  have h2 : (mwN2 k g γ θ : ℝ) ≤ 2 * Λ / r + 1 := by
    refine (Nat.cast_le.2 (Nat.ceil_mono (div_le_div_of_nonneg_right h1 hr0.le))).trans ?_
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have e : (2 / r + 1) * Λ = 2 * Λ / r + Λ := by ring
  linarith

/-- **The middle conclusion from the decay of the harmonic sectors.** Suppose that after a seed, any gates and `N₁`
consecutive sweeps every harmonic sector `a + b ≤ k` is within relative entropy `θ²/4` of Haar. Then every
`N ≥ N₁ + mwN2 k g γ θ` consecutive sweeps give `MiddleWinAt` with error `θ`. -/
theorem middleWinAt_sweeps_of_harm (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hg : 1 ≤ g)
    (hk : 1 ≤ k) (hn : 2 ≤ n) (hθ : 0 < θ) {G : SimpleGraph (Fin n)} {N₁ N : ℕ} (hN : N₁ + mwN2 k g γ θ ≤ N)
    (hharm : ∀ (a : ℕ) (W : Fin a → Edge n), MErrLe (q := q) W η → ∀ x B₁ : List (Edge n),
      Tiled N₁ (GraphSweep G g) B₁ → ∀ a b : ℕ, a + b ≤ k →
        HarmLe n q a b (fun _ : Unit => 1) (fun _ => List.ofFn W ++ (x ++ B₁)) (θ ^ 2 / 4)) :
    MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 η := by
  refine middleWinAt_of_forward
    (fun B hB => tiled_reverse (Pw := GraphSweep G g) (fun _ h => graphSweep_reverse h) hB) ?_
  intro a W hW x B y hB
  obtain ⟨M, rfl⟩ : ∃ M, N = N₁ + M := ⟨N - N₁, by omega⟩
  obtain ⟨B₁, B₂, rfl, hB₁, hB₂⟩ := tiled_split hB
  have e : List.ofFn W ++ (x ++ (B₁ ++ B₂ ++ y)) = (List.ofFn W ++ (x ++ B₁)) ++ (B₂ ++ y) := by
    simp only [List.append_assoc]
  rw [e]
  have hr0 : 0 ≤ sweepRate g γ := sweepRate_nonneg g γ
  refine aFwdLe_of_harm hq _ B₂ y (c := sweepRate g γ ^ M) (by positivity) (pow_nonneg hr0 _)
    (hharm a W hW x B₁ hB₁) ?_ ?_
  · intro p r hr hpr
    obtain ⟨Ts, hlen, hTs, rfl⟩ := tiled_iff.1 hB₂
    have h := hsContr_sweeps (q := q) (k := k) hγ hgap hr hpr hg hn Ts fun T hT => (hTs T hT).1.1
    rwa [hlen] at h
  · have h1 : Real.sqrt (θ ^ 2 / 4) = θ / 2 := by
      rw [show θ ^ 2 / 4 = (θ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (sweepRate g γ ^ M * k) ≤ θ := by
      refine (Real.sqrt_le_sqrt (sweepRate_pow_mul_le hg hγ hk hθ (by omega))).trans_eq ?_
      exact Real.sqrt_sq hθ.le
    rw [h1]
    linarith

/-- **Small systems**: for `n ≤ C_b log (2nk/θ)`, `C k log(2k) log (2nk/θ)` consecutive sweeps suffice, with any seed
accuracy. -/
theorem middleWinAt_smallN_sweeps (q g : ℕ) (γ Cb : ℝ) (hq : 2 ≤ q) (hg : 1 ≤ g) (hγ : 0 < γ) (hCb : 0 ≤ Cb) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)), 2 ≤ k → 2 ≤ n → 0 < θ → θ ≤ 1 / 2 →
      PathGapGe q k γ → (n : ℝ) ≤ Cb * Real.log (2 * n * k / θ) →
      ∃ N₀ : ℕ, (N₀ : ℝ) ≤ C * k * Real.log (2 * k) * Real.log (2 * n * k / θ) ∧
        ∀ N, N₀ ≤ N → ∀ η : ℝ, MiddleWinAt n q k (Tiled N (GraphSweep G g)) θ 1 η := by
  obtain ⟨Cs, hCs, H⟩ := middleWinAt_small_sweeps q g γ hq hg hγ
  refine ⟨Cs * (Cb + 1), by positivity, fun k n θ G hk hn hθ hθ2 hgap hsmall => ?_⟩
  obtain ⟨N₀, hN₀, h⟩ := H k n θ G hk hn hθ (by linarith) hgap
  obtain ⟨hΛ1, hL1, -, -⟩ := mw_logs hk hn hθ hθ2
  refine ⟨N₀, hN₀.trans ?_, h⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set Λ := Real.log (2 * n * k / θ) with hΛ
  set L := Real.log (2 * k) with hL
  have h1 : Real.log (1 / θ) ≤ Λ := by
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hθ.le)
    nlinarith
  have h2 : (k : ℝ) * n + Real.log (1 / θ) ≤ (Cb + 1) * k * Λ := by
    have h3 : (k : ℝ) * n ≤ k * (Cb * Λ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    have h4 : Λ ≤ k * Λ := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith
  calc Cs * ((k : ℝ) * n + Real.log (1 / θ)) ≤ Cs * ((Cb + 1) * k * Λ) := mul_le_mul_of_nonneg_left h2 hCs.le
    _ = Cs * (Cb + 1) * k * 1 * Λ := by ring
    _ ≤ Cs * (Cb + 1) * k * L * Λ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by positivity)) (by linarith)

end StrongKDesign

end
