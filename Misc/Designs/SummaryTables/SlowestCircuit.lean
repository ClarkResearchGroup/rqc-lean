import Designs.LowerBounds.ChainDepth.Additive
import Designs.LowerBounds.ChainDepth.Relative
import Designs.LowerBounds.MirroredBrickwork.Law
import Designs.LowerBounds.MirroredBrickwork.Proof
import Designs.Model.TwoQueries.WindowLists
import Designs.Model.Windows
import Designs.Operational.Relative
import Designs.Operational.Strong
import Designs.Operational.TwoQuery
import Designs.TwoCopies.ConflictCounts.WallCost
import Designs.Weak.ConnectedBlocks.Additive
import Designs.Weak.Relative.SecondMoments.SharpWindows.Design
import Misc.Designs.Sharpenings.GridStrongRel.Sector
import Misc.Designs.Sharpenings.Universal

/-!
# The slowest circuit, counted in connected blocks

A *connected block* is a run of consecutive gates whose graph connects all sites (`IsWindow`). `HasWindows S R IsWindow`
says that the fixed circuit `S` contains `R` disjoint connected blocks; the gates between them are arbitrary. How many
connected blocks make every circuit a 2-design? The upper bounds hold for every circuit. The lower bounds are for one
circuit, mirrored brickwork (`mirroredBrickwork`), which fires the two layers of one-dimensional brickwork in the order
`AB|BA|AB|⋯`. It has one connected block per pair of layers, but every second layer repeats the one before and changes
nothing. Write `ℓ = log ((q² + 1)/(2q))`. For qubits, to leading order in `n`:

| error | enough for every circuit | needed by mirrored brickwork |
|---|---|---|
| weak additive | `log n/(2ℓ)`, `2.24 log n` | the same |
| weak relative | `log n/ℓ`, `4.48 log n` | the same |
| strong additive | `3.11 n` | `(q² + 1)/(q² - 1) n`, `1.67 n` |
| strong relative | `2 n log q/ℓ`, `6.21 n` | the same |

## Main results

* **`slowestCircuitStrongRelUpper : SlowestCircuitStrongRelUpper`** and
  **`mirroredBrickworkStrongRelLower : MirroredBrickworkStrongRelLower`**: strong relative error, sharp leading term.
* **`slowestCircuitStrongAddUpper : SlowestCircuitStrongAddUpper`** and
  **`mirroredBrickworkStrongAddLower : MirroredBrickworkStrongAddLower`**: strong additive error. The constants differ.
* **`slowestCircuitWeak : SlowestCircuitWeak`**: weak error, both kinds, from `Designs/Weak/ConnectedBlocks/`.

## Proof of the strong relative upper bound

Follow a set of sites `A` through the circuit (`schedAct`). A gate with exactly one end in `A` costs the factor
`2q/(q² + 1)`. If `A` is neither empty nor the set of all sites, then every connected block contains such a gate
(`minConf_pos`). So `R` blocks leave at most the weight `(2q/(q² + 1))^R` on the other sets (`rowLe_connectedBlocks`),
and `isStrongRelativeDesign_of_rowLe` turns this into a strong 2-design with relative error `2 q^(2n) (2q/(q² + 1))^R`.
-/

noncomputable section

namespace StrongKDesign

open StrongDesign
open ApproxDesign (IsStrongDesign IsStrongRelativeDesign circuitLaw)
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridSharp (RowLe nontriv_le_one schedAct_le_minConf schedAct_nontriv_le schedAct_nontriv_of_trivial
  isStrongRelativeDesign_of_rowLe)

/-! ## Statements -/

/-- **Every circuit, strong relative error.** A fixed circuit with
`R ≥ (2 n log q + log (2/ε)) / log ((q² + 1)/(2q))` disjoint connected blocks is a strong 2-design with relative error
`ε ≤ 1`. The gates between the blocks are arbitrary. For qubits this is about
`6.21 n + 4.48 log (2/ε)`. -/
def SlowestCircuitStrongRelUpper : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    (2 * (n : ℝ) * Real.log q + Real.log (2 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ R →
    IsStrongRelativeDesign (circuitLaw q S) 2 ε

/-- **Mirrored brickwork, strong relative error.** For all `q ≥ 2`, `ε > 0` and `δ > 0`, once `n` is large: mirrored
brickwork with `R ≤ (1 - δ) 2 n log q / log ((q² + 1)/(2q))` pairs of layers has `R` connected blocks, and it is not a
strong `k`-design with relative error `ε`, for any `k ≥ 2`. For qubits the count is `6.21 n`. So the leading term of
`SlowestCircuitStrongRelUpper` cannot be lowered. -/
def MirroredBrickworkStrongRelLower : Prop :=
  ∀ (q : ℕ) (ε δ : ℝ), 2 ≤ q → 0 < ε → 0 < δ → ∃ n₀ : ℕ, ∀ n s k R : ℕ, n₀ ≤ n → 2 ≤ k →
    HasWindows (mirroredBrickwork n s R).get R IsWindow ∧
      ((R : ℝ) ≤ (1 - δ) * (2 * (n : ℝ) * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) →
        ¬ IsStrongRelativeDesign (circuitLaw q (mirroredBrickwork n s R).get) k ε)

/-- **Mirrored brickwork, strong additive error.** It has `R` connected blocks, and if it is a strong `k`-design with
additive error `ε < 3/4`, `k ≥ 2`, then `v (R + 1) ≥ (n - 1) - √(2 (n - 1) log (1/(3/4 - ε)) / v)`, where
`v = (q² - 1)/(q² + 1)`. For qubits this is `R ≥ 1.67 n - O(√n)`. -/
def MirroredBrickworkStrongAddLower : Prop :=
  ∀ (n q k s R : ℕ) (ε : ℝ), 2 ≤ n → 2 ≤ q → 2 ≤ k → 0 ≤ ε → ε < 3 / 4 →
    HasWindows (mirroredBrickwork n s R).get R IsWindow ∧
      (IsStrongDesign (circuitLaw q (mirroredBrickwork n s R).get) k ε →
        ((n : ℝ) - 1) - Real.sqrt (2 * ((n : ℝ) - 1) * Real.log (1 / (3 / 4 - ε)) *
            (((q : ℝ) ^ 2 + 1) / ((q : ℝ) ^ 2 - 1))) ≤
          ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) * ((R : ℝ) + 1))

/-- **Every circuit, strong additive error.** A fixed circuit with
`R ≥ max (3.11 (n - 2) + 4.49 log (n/ε), 17 log (n/ε))` disjoint connected blocks is a strong 2-design with additive
error `ε ≤ 1`. The numbers are those for qubits; the statement holds with the same numbers for every `q ≥ 2`. The second
term of the maximum is the larger one only if `log (n/ε)` is at least about `n/4`. -/
def SlowestCircuitStrongAddUpper : Prop :=
  ∀ (n q L R : ℕ) (S : Fin L → Edge n) (ε : ℝ), 2 ≤ q → 2 ≤ n → 0 < ε → ε ≤ 1 → HasWindows S R IsWindow →
    max (3.11 * ((n : ℝ) - 2) + 4.49 * Real.log (n / ε)) (17 * Real.log (n / ε)) ≤ R →
    IsStrongDesign (circuitLaw q S) 2 ε

/-- **Weak error: every circuit, and mirrored brickwork.** With `ℓ = log ((q² + 1)/(2q))`, the number of connected
blocks that is enough for every circuit is `log n/ℓ` for relative error and `log n/(2ℓ)` for additive error with two
parallel queries, up to terms of order `log log n` and `log (1/ε)`. Mirrored brickwork needs as many, up to a constant.
The four statements, with explicit constants, are those of `Designs/Weak/ConnectedBlocks/Statement.lean`. -/
def SlowestCircuitWeak : Prop :=
  (RelativeDesignSharpWindows ∧ MirroredBrickworkRelativeLower) ∧
    (AdditiveDesignConnectedBlocks ∧ MirroredBrickworkAdditiveLower)

variable {n q : ℕ}

/-! ## Strong relative error: every circuit -/

/-- Any list of gates keeps at most the weight `1`. -/
private theorem rowLe_one {r : ℝ} (hr : 1 < r) (S : List (Edge n)) : RowLe r S 1 := by
  intro A
  exact (schedAct_nontriv_le hr S A).trans (nontriv_le_one A)

/-- One connected block costs a factor `2q/(q² + 1)`. -/
private theorem rowLe_connectedBlock {r : ℝ} (hr : 1 < r) {B : List (Edge n)} (hB : IsWindow B) :
    RowLe r B (eta r) := by
  intro A
  have h0 : 0 ≤ eta r := (zero_lt_eta hr).le
  by_cases hA : A = ∅ ∨ A = Finset.univ
  · rw [schedAct_nontriv_of_trivial r B hA]
    exact h0
  · have h1 : 1 ≤ minConf B A := minConf_pos hB hA
    have h2 := schedAct_le_minConf hr B zero_le_one nontriv_le_one A
    rw [mul_one] at h2
    have h3 := pow_le_pow_of_le_one h0 (eta_le_one hr) h1
    rw [pow_one] at h3
    exact h2.trans h3

/-- `R` connected blocks cost a factor `(2q/(q² + 1))^R`. -/
theorem rowLe_connectedBlocks {r : ℝ} (hr : 1 < r) (R : ℕ) :
    ∀ l : List (Edge n), HasWindowsL l R IsWindow → RowLe r l (eta r ^ R) := by
  have h0 : 0 ≤ eta r := (zero_lt_eta hr).le
  induction R with
  | zero =>
    intro l _
    rw [pow_zero]
    exact rowLe_one hr l
  | succ R ih =>
    intro l h
    obtain ⟨x, B, y, hB, hy, rfl⟩ := hasWindowsL_succ.1 h
    have h1 : RowLe r (B ++ y) (eta r * eta r ^ R) :=
      (rowLe_connectedBlock hr hB).append hr (ih y hy) (pow_nonneg h0 R)
    have h2 : RowLe r (x ++ (B ++ y)) (1 * (eta r * eta r ^ R)) :=
      (rowLe_one hr x).append hr h1 (mul_nonneg h0 (pow_nonneg h0 R))
    rw [one_mul, ← pow_succ'] at h2
    exact h2

/-- The number of blocks in `SlowestCircuitStrongRelUpper` makes the error at most `ε`. -/
private theorem error_of_count_le (hq : 2 ≤ q) {R : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hR : (2 * (n : ℝ) * Real.log q + Real.log (2 / ε)) / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ R) :
    2 * (q : ℝ) ^ (2 * n) * eta (q : ℝ) ^ R ≤ ε := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hℓ0 := log_ratio_pos hq
  have hη : eta (q : ℝ) = Real.exp (-Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) := by
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
    rfl
  generalize Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) = ℓ at hR hℓ0 hη
  rw [div_le_iff₀ hℓ0] at hR
  have h1 : (q : ℝ) ^ (2 * n) = Real.exp (2 * (n : ℝ) * Real.log q) := by
    have h := Real.exp_nat_mul (Real.log q) (2 * n)
    rw [Real.exp_log hq0] at h
    rw [← h, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : eta (q : ℝ) ^ R = Real.exp (-(R * ℓ)) := by
    rw [hη, ← Real.exp_nat_mul, mul_neg]
  have h3 : Real.exp (-Real.log (2 / ε)) = ε / 2 := by
    rw [← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  calc 2 * (q : ℝ) ^ (2 * n) * eta (q : ℝ) ^ R
      = 2 * Real.exp (2 * (n : ℝ) * Real.log q + -(R * ℓ)) := by
        rw [h1, h2, Real.exp_add]
        ring
    _ ≤ 2 * Real.exp (-Real.log (2 / ε)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
        linarith only [hR]
    _ = ε := by
        rw [h3]
        ring

/-- **`SlowestCircuitStrongRelUpper` holds.** -/
theorem slowestCircuitStrongRelUpper : SlowestCircuitStrongRelUpper := by
  intro n q L R S ε hq hn hε hε1 hW hR
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : HasWindowsL (List.ofFn S) R IsWindow := (hasWindows_iff S R IsWindow).1 hW
  have hR0 : (0 : ℝ) < R := by
    refine lt_of_lt_of_le (div_pos ?_ (log_ratio_pos hq)) hR
    have h1 : 0 < 2 * (n : ℝ) * Real.log q := mul_pos (mul_pos two_pos hn0) (Real.log_pos hq1)
    have h2 : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((one_le_div hε).2 (by linarith only [hε1]))
    exact add_pos_of_pos_of_nonneg h1 h2
  have hR1 : 1 ≤ R := Nat.succ_le_of_lt (Nat.cast_pos.1 hR0)
  have hT : EveryTouched (List.ofFn S).get :=
    Grid.everyTouched_of hn (List.ofFn S).get hR1 ((hasWindows_get_iff (List.ofFn S) R IsWindow).2 hL)
  rw [← ApproxDesign.circuitLaw_get_ofFn S]
  exact isStrongRelativeDesign_of_rowLe hq (by omega) hT (rowLe_connectedBlocks hq1 R _ hL)
    (error_of_count_le hq hε hR)

/-! ## Mirrored brickwork -/

/-- `R` pairs of layers of mirrored brickwork have the law of at most `R + 1` layers of brickwork. -/
private theorem exists_law_mirroredBrickwork (hq : 1 ≤ q) (n s R : ℕ) : ∃ T : ℕ, T ≤ R + 1 ∧
    circuitLaw q (mirroredBrickwork n s R).get = circuitLaw q (chainBrickwork n s T).get := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have h : mirroredBrickwork n s 0 = chainBrickwork n s 0 := rfl
    exact ⟨0, Nat.zero_le _, congrArg (fun l : List (Edge n) => circuitLaw q l.get) h⟩
  · exact ⟨R + 1, le_rfl, circuitLaw_mirroredBrickwork hq s hR⟩

/-- `BrickworkRelDepthLower` for every relative error `ε ≥ 0`. How large `n` must be depends on `q`, `ε` and `δ`. -/
theorem chainBrickwork_relDepth_ge (hq : 2 ≤ q) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n k s T : ℕ, n₀ ≤ n → 2 ≤ k →
      IsStrongRelativeDesign (circuitLaw q (chainBrickwork n s T).get) k ε →
        (1 - δ) * (2 * (n : ℝ) * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q))) ≤ T := by
  obtain ⟨η, rfl⟩ : ∃ η : ℝ, δ = 2 * η := ⟨δ / 2, by ring⟩
  have hη : 0 < η := by linarith only [hδ]
  have hC : 0 < 1 + ε := by linarith only [hε]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  have hlq : 0 < Real.log q := Real.log_pos (by linarith only [hq'])
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    exact log_ratio_pos hq
  have hr : 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) = Real.exp (-ℓ) := by
    rw [hℓ, ← Real.log_inv, inv_div, Real.exp_log (by positivity)]
  -- an angle whose cosine is at least `exp (-η ℓ)`
  have hc : 0 < 1 - Real.exp (-(η * ℓ)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hη hℓ0)))
  obtain ⟨N, hN, hsin, hcos⟩ := ChainWall.exists_cos_ge hc
  rw [sub_sub_cancel] at hcos
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge
    ((N * Real.log q + Real.log (1 + ε) - Real.log (Real.sin (Real.pi / N))) / (η * (2 * Real.log q)))
  refine ⟨n₁ + 1, fun n k s T hn hk hdes => ?_⟩
  rw [← hℓ]
  have hlaw : IsStrongRelativeDesign
      (ApproxDesign.scheduleLaw q (RandomSchedule.fixed (chainBrickwork n s T))) k ε := by
    rw [ApproxDesign.scheduleLaw_fixed_list]
    exact hdes
  have hrel : SecRelUpper (randLaw q (RandomSchedule.fixed (chainBrickwork n s T))) 1 1 (1 + ε) :=
    ((isStrongRelativeDesign_scheduleLaw_iff (by omega) _ k ε).1 hlaw 1 1 (by omega)).2
  have h := chainRelLower n q T N (RandomSchedule.fixed (chainBrickwork n s T)) (1 + ε) (by omega) hq hN hC.le
    (fun _ => ⟨isLayered_chainBrickwork n s T, ChainWall.onChain_chainBrickwork n s T⟩) hrel
  -- replace the factor of one layer by `exp (-(1 + η) ℓ)`
  have hfac : Real.exp (-((1 + η) * ℓ)) ≤ 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) * Real.cos (Real.pi / N) := by
    have e1 : Real.exp (-((1 + η) * ℓ)) = Real.exp (-ℓ) * Real.exp (-(η * ℓ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hr, e1]
    exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
  have hpre : 0 < (q : ℝ) ^ (2 * n) * Real.sin (Real.pi / N) := mul_pos (pow_pos hq0 _) hsin
  have hqN : (0 : ℝ) < (q : ℝ) ^ N := pow_pos hq0 N
  have h' : (q : ℝ) ^ (2 * n) * Real.sin (Real.pi / N) * Real.exp (-((1 + η) * ℓ)) ^ T ≤ (1 + ε) * (q : ℝ) ^ N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hfac T) hpre.le).trans h
  -- take logarithms
  have hpT : 0 < Real.exp (-((1 + η) * ℓ)) ^ T := pow_pos (Real.exp_pos _) T
  have hlog := Real.log_le_log (mul_pos hpre hpT) h'
  rw [Real.log_mul hpre.ne' hpT.ne', Real.log_mul (pow_pos hq0 _).ne' hsin.ne', Real.log_pow, Real.log_pow,
    Real.log_exp, Real.log_mul hC.ne' hqN.ne', Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  -- the constant is at most `η` times the main term
  have hn' : (n₁ : ℝ) ≤ n := by exact_mod_cast (by omega : n₁ ≤ n)
  have hK : N * Real.log q + Real.log (1 + ε) - Real.log (Real.sin (Real.pi / N)) ≤ n * (η * (2 * Real.log q)) := by
    have h1 := hn₁.trans hn'
    rwa [div_le_iff₀ (mul_pos hη (mul_pos two_pos hlq))] at h1
  have hM : 0 ≤ 2 * (n : ℝ) * Real.log q := mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg n)) hlq.le
  have h1 : (1 - η) * (2 * (n : ℝ) * Real.log q) ≤ T * ℓ * (1 + η) := by linarith only [hlog, hK]
  generalize 2 * (n : ℝ) * Real.log q = M at hM h1 ⊢
  have h2 : 0 ≤ η ^ 2 * M := mul_nonneg (sq_nonneg η) hM
  rw [← mul_div_assoc, div_le_iff₀ hℓ0]
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 + η by linarith only [hη])
  refine le_trans ?_ h1
  linarith only [h2]

/-- `log ((q² + 1)/(2q)) ≤ log q`. -/
private theorem log_ratio_le (hq : 2 ≤ q) : Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) ≤ Real.log q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq']
  refine Real.log_le_log (by positivity) ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hq']

/-- **`MirroredBrickworkStrongRelLower` holds.** -/
theorem mirroredBrickworkStrongRelLower : MirroredBrickworkStrongRelLower := by
  intro q ε δ hq hε hδ
  obtain ⟨n₁, h₁⟩ := chainBrickwork_relDepth_ge hq hε.le (half_pos hδ)
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / δ)
  refine ⟨n₁ + n₂ + 2, fun n s k R hn hk => ⟨hasWindows_mirroredBrickwork (by omega) s R, fun hR hdes => ?_⟩⟩
  obtain ⟨T, hT, hlaw⟩ := exists_law_mirroredBrickwork (q := q) (by omega) n s R
  rw [hlaw] at hdes
  have h := h₁ n k s T (by omega) hk hdes
  have hT' : (T : ℝ) ≤ R + 1 := by exact_mod_cast hT
  have hℓ0 := log_ratio_pos hq
  have hZ : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) := by
    rw [le_div_iff₀ hℓ0]
    exact mul_le_mul_of_nonneg_left (log_ratio_le hq) (mul_nonneg zero_le_two (Nat.cast_nonneg n))
  generalize 2 * (n : ℝ) * Real.log q / Real.log (((q : ℝ) ^ 2 + 1) / (2 * q)) = Z at h hR hZ
  have hn' : (n₂ : ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
  have h2 : 1 < (n₂ : ℝ) * δ := (div_lt_iff₀ hδ).1 hn₂
  have h3 : (n₂ : ℝ) * δ ≤ n * δ := mul_le_mul_of_nonneg_right hn' hδ.le
  have h4 : 2 * (n : ℝ) * δ ≤ Z * δ := mul_le_mul_of_nonneg_right hZ hδ.le
  have h5 : (1 - δ / 2) * Z = Z - Z * δ / 2 := by ring
  have h6 : (1 - δ) * Z = Z - Z * δ := by ring
  rw [h5] at h
  rw [h6] at hR
  linarith only [h, hT', hR, h2, h3, h4]

/-- **`MirroredBrickworkStrongAddLower` holds.** -/
theorem mirroredBrickworkStrongAddLower : MirroredBrickworkStrongAddLower := by
  intro n q k s R ε hn hq hk hε0 hε
  refine ⟨hasWindows_mirroredBrickwork hn s R, fun hdes => ?_⟩
  obtain ⟨T, hT, hlaw⟩ := exists_law_mirroredBrickwork (q := q) (by omega) n s R
  rw [hlaw] at hdes
  have h := brickworkDepthLower n q k s T ε hn hq hk hε0 hε hdes
  have hT' : (T : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast hT
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hv : 0 ≤ ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) :=
    div_nonneg (by nlinarith only [hq']) (by positivity)
  exact h.trans (mul_le_mul_of_nonneg_left hT' hv)

/-! ## Strong additive error: every circuit -/

/-- `17 log (n/ε)` connected blocks are enough for two queries of the same type. -/
private theorem sameTypeCount_le_seventeen (hq : 2 ≤ q) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sameTypeCount n q ε ≤ 17 * Real.log (n / ε) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hlog : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith only [hε1, hn'])
  have hx : 1 + 1 / 8 ≤ ((q : ℝ) + 1) ^ 2 / (4 * q) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hq']
  have h4 : 2 / 17 ≤ Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hx)
    have := Real.le_log_one_add_of_nonneg (x := 1 / 8) (by norm_num)
    norm_num at this ⊢
    exact this
  have e : Real.log n + Real.log (1 / ε) = Real.log (n / ε) := by
    rw [← Real.log_mul hn0.ne' (one_div_pos.2 hε).ne', mul_one_div]
  unfold sameTypeCount
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hlog
  rw [div_le_iff₀ (by linarith only [h4])]
  linarith only [h4]

/-- **`SlowestCircuitStrongAddUpper` holds.** -/
theorem slowestCircuitStrongAddUpper : SlowestCircuitStrongAddUpper := by
  intro n q L R S ε hq hn hε hε1 hW hR
  have : NeZero q := ⟨by omega⟩
  refine (ApproxDesign.isStrongDesign_circuitLaw_iff_sErrLe S 2 ε).2 ?_
  refine sErrLe_lawAvg_two_iff.2 fun Q₁ Q₂ α _ _ x => ?_
  exact strongDesignUniversalSharp n q L R S ε hn hq hε hε1 hW ((le_max_left _ _).trans hR)
    ((sameTypeCount_le_seventeen hq hn hε hε1).trans ((le_max_right _ _).trans hR)) Q₁ Q₂ α x

/-! ## Weak error -/

/-- **`SlowestCircuitWeak` holds.** -/
theorem slowestCircuitWeak : SlowestCircuitWeak :=
  ⟨⟨relativeDesignSharpWindows, mirroredBrickworkRelativeLower⟩,
    ⟨additiveDesignConnectedBlocks, mirroredBrickworkAdditiveLower⟩⟩

end StrongKDesign

end
