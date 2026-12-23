import StrongKDesign.RandomEdge.LogLog.Links
import StrongKDesign.RandomEdge.LogLog.Statement

/-!
# Matched reduction with a factor `log log n`: assembly from the entropy theorem

The hypothesis `h : EngineStmt` of the two main theorems is the statement of the entropy theorem on scales
(`StrongKDesign/RandomEdge/LogLog/Links.lean`).

## Main results

* `matchedLogLog_middle_of_engine`: `T ≥ C (1 + log (1 + log n)) T₂` gates have parallel error at most `kTheta 136 θ k`
  in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`- and `(2, 0)`-error at most `θ ≤ 1/4`.
* **`randomEdgeMatchedLogLog_of_engine : EngineStmt → RandomEdgeMatchedLogLog`**.

## Proof

Let `δ = mlDel θ k`, `v = midTmin k δ` and `K = ⌈CK (1 + log n + log (1/v))⌉`. If `4 K ≤ n`, a constant number of
repetitions of the `T₂` gates gives the seed (`exists_seed`), the entropy theorem with `X = 256 T₂` gives every sector with one common
number of gates (`exists_common_fit`), and `aFwdLe_of_blocks` combines the sectors. If `4 K > n`, then
`n = O(log (1/θ))` and the spectral gap suffices (`aFwdLe_few_sites`). The terms `(E/c) log (1/θ)` are at most
`24 T₂` by the cut bound, and `log K ≤ const + log (1 + log n) + log (1/θ)`.
-/

open Finset Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign SetChain ScaleChain

variable {n q k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## One pair of constants for all sectors -/

/-- The hypotheses of the entropy theorem on the graph, the cutoff `K` and the number `N` of gates, with constants
`CK` and `C`. -/
structure FitHyp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c K N : ℕ) (v X CK C : ℝ) : Prop where
  three_le : 3 ≤ n
  conn : G.Connected
  one_le : 1 ≤ c
  cut : ∀ A : Finset (Fin n), A.Nonempty → A ≠ univ → c ≤ (bd G A).card
  deg : c * n ≤ 2 * G.edgeFinset.card
  v_pos : 0 < v
  v_le : v ≤ 1
  size : CK * (1 + Real.log n + Real.log (1 / v)) ≤ K
  size_le : 4 * K ≤ n
  classes_le : ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card →
    (G.edgeFinset.card : ℝ) / κ * Real.log (classes G κ).card ≤ X
  ratio_le : (G.edgeFinset.card : ℝ) / c ≤ X
  gates : C * (X * (1 + Real.log (1 + Real.log n)) +
    (G.edgeFinset.card : ℝ) / c * (1 + Real.log K + Real.log (1 / v))) ≤ N

/-- `FitHyp` with larger constants is stronger. -/
theorem FitHyp.anti {c K N : ℕ} {v X CK C CK' C' : ℝ} (h : FitHyp G c K N v X CK' C') (hCK : CK ≤ CK') (hC : C ≤ C') :
    FitHyp G c K N v X CK C := by
  have hv : 0 ≤ Real.log (1 / v) := Real.log_nonneg ((one_le_div h.v_pos).2 h.v_le)
  have hn := Real.log_natCast_nonneg n
  have hK := Real.log_natCast_nonneg K
  have hl : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith)
  have hr : 0 ≤ (G.edgeFinset.card : ℝ) / c := by positivity
  have hX : 0 ≤ X := hr.trans h.ratio_le
  exact ⟨h.three_le, h.conn, h.one_le, h.cut, h.deg, h.v_pos, h.v_le,
    (mul_le_mul_of_nonneg_right hCK (by linarith)).trans h.size, h.size_le, h.classes_le, h.ratio_le,
    (mul_le_mul_of_nonneg_right hC (by positivity)).trans h.gates⟩

/-- Finitely many antitone families of pairs of constants have a common pair. -/
theorem exists_common_pair {ι : Type*} [Fintype ι] {Φ : ι → ℝ → ℝ → Prop}
    (hmono : ∀ i a a' b b', a ≤ a' → b ≤ b' → Φ i a b → Φ i a' b') (h : ∀ i, ∃ a b, 0 < a ∧ 0 < b ∧ Φ i a b) :
    ∃ a b, 0 < a ∧ 0 < b ∧ ∀ i, Φ i a b := by
  choose a b ha hb hΦ using h
  have ha' : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => (ha i).le
  have hb' : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => (hb i).le
  refine ⟨∑ i, a i + 1, ∑ i, b i + 1, by linarith, by linarith, fun i => hmono i _ _ _ _ ?_ ?_ (hΦ i)⟩
  · linarith [single_le_sum (fun j _ => (ha j).le) (mem_univ i)]
  · linarith [single_le_sum (fun j _ => (hb j).le) (mem_univ i)]

/-- The error bound `3 δ` in the sector `(r + 1, r' + 1)`, on states without global pairs, with constants `CK` and `C`. -/
def MixedFit (q k r r' : ℕ) (CK C : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c K N T₁ : ℕ) (δ X : ℝ), 0 < δ → δ ≤ 1 / 2 →
    FitHyp G c K N (midTmin k δ) X CK C →
    ParErrLe (iidLawW n q (reW G) T₁) 1 1 ((1 / 64 : ℝ) ^ mlExp k * δ ^ mlExp k) →
    ∀ (α : Type) [Fintype α] [DecidableEq α],
    ∀ ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α), (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ →
    ∀ M : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ,
      M.PosSemidef → (1 - M).PosSemidef →
      |(M * annChanW (r + 1) (r' + 1) α (reW G) (T₁ + N) ρ).trace.re -
        (M * haarCE (r + 1) (r' + 1) α ρ).trace.re| ≤ 3 * δ

/-- The entropy bound `v` in the sector `(p, p')`, with constants `CK` and `C`. -/
def SingleFit (q p p' : ℕ) (CK C : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c K N : ℕ) (v X : ℝ),
    FitHyp G c K N v X CK C → SecLeW n q (reW G) p p' N v

theorem MixedFit.mono {r r' : ℕ} {CK C CK' C' : ℝ} (h : MixedFit q k r r' CK C) (hCK : CK ≤ CK') (hC : C ≤ C') :
    MixedFit q k r r' CK' C' :=
  fun n G _ c K N T₁ δ X hδ hδ2 hf => h n G c K N T₁ δ X hδ hδ2 (hf.anti hCK hC)

theorem SingleFit.mono {p p' : ℕ} {CK C CK' C' : ℝ} (h : SingleFit q p p' CK C) (hCK : CK ≤ CK') (hC : C ≤ C') :
    SingleFit q p p' CK' C' :=
  fun n G _ c K N v X hf => h n G c K N v X (hf.anti hCK hC)

/-- **One pair of constants for all sectors `p + p' ≤ k`.** -/
theorem exists_common_fit (heng : EngineStmt) (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ∃ CK C : ℝ, 0 < CK ∧ 0 < C ∧ (∀ r r' : ℕ, (r + 1) + (r' + 1) ≤ k → MixedFit q k r r' CK C) ∧
      (∀ p p' : ℕ, p = 0 ∨ p' = 0 → p + p' ≤ k → SingleFit q p p' CK C) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_common_pair (ι := Fin k × Fin k)
    (Φ := fun i CK C => (i.1 : ℕ) + 1 + ((i.2 : ℕ) + 1) ≤ k → MixedFit q k i.1 i.2 CK C)
    (fun i x x' y y' hx hy h hi => (h hi).mono hx hy)
    (fun i => by
      by_cases hi : (i.1 : ℕ) + 1 + ((i.2 : ℕ) + 1) ≤ k
      · obtain ⟨CK, C, hCK, hC, h⟩ := mixed_fit heng hq hk hi
        exact ⟨CK, C, hCK, hC, fun _ n G _ c K N T₁ δ X hδ hδ2 hf hS =>
          h G c K T₁ δ X hf.three_le hf.conn hf.one_le hf.cut hf.deg hδ hδ2 hf.size hf.size_le hf.classes_le
            hf.ratio_le hS N hf.gates⟩
      · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hi⟩)
  obtain ⟨a', b', ha', hb', hab'⟩ := exists_common_pair (ι := Fin (k + 1) × Fin (k + 1))
    (Φ := fun i CK C => ((i.1 : ℕ) = 0 ∨ (i.2 : ℕ) = 0) ∧ (i.1 : ℕ) + (i.2 : ℕ) ≤ k → SingleFit q i.1 i.2 CK C)
    (fun i x x' y y' hx hy h hi => (h hi).mono hx hy)
    (fun i => by
      by_cases hi : ((i.1 : ℕ) = 0 ∨ (i.2 : ℕ) = 0) ∧ (i.1 : ℕ) + (i.2 : ℕ) ≤ k
      · obtain ⟨CK, C, hCK, hC, h⟩ := single_fit (k := k) heng hq hi.1 hi.2
        exact ⟨CK, C, hCK, hC, fun _ n G _ c K N v X hf =>
          h G c K v X hf.three_le hf.conn hf.one_le hf.cut hf.deg hf.v_pos hf.v_le hf.size hf.size_le hf.classes_le
            hf.ratio_le N hf.gates⟩
      · exact ⟨1, 1, one_pos, one_pos, fun h => absurd h hi⟩)
  exact ⟨a + a', b + b', by linarith, by linarith,
    fun r r' hr => (hab (⟨r, by omega⟩, ⟨r', by omega⟩) hr).mono (by linarith) (by linarith),
    fun p p' hs hp => (hab' (⟨p, by omega⟩, ⟨p', by omega⟩) ⟨hs, hp⟩).mono (by linarith) (by linarith)⟩

/-! ## Counts -/

/-- `log (1 / midTmin k (mlDel θ k)) ≤ (2 mlM k + midJ k · log 4) · log (1/θ)`. -/
theorem log_midTmin_mlDel_le {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (k : ℕ) :
    Real.log (1 / midTmin k (mlDel θ k)) ≤ (2 * mlM k + midJ k * Real.log 4) * Real.log (1 / θ) := by
  have hδ := mlDel_pos hθ k
  have h1 := log_mlDel_le hθ hθ4 k
  have hx : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h4 : 0 ≤ (midJ k : ℝ) * Real.log 4 := by have := ma_log_four.1; positivity
  have h5 := le_mul_of_one_le_right h4 hx
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e : Real.log (1 / midTmin k (mlDel θ k)) =
      2 * Real.log (1 / mlDel θ k) + midJ k * Real.log 4 - Real.log 2 := by
    unfold midTmin midT
    rw [one_div, Real.log_inv, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  rw [e]
  linarith

/-- `log K ≤ log A + log (1 + Λ) + x` if `K ≤ A (1 + Λ + x)`. -/
theorem log_size_le {K : ℕ} {A Λ x : ℝ} (hK : 0 < K) (hA : 1 ≤ A) (hΛ : 0 ≤ Λ) (hx : 0 ≤ x)
    (h : (K : ℝ) ≤ A * (1 + Λ + x)) : Real.log K ≤ Real.log A + Real.log (1 + Λ) + x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (K : ℝ) ≤ A * ((1 + Λ) * (1 + x)) :=
    h.trans (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hΛ hx]) (by linarith))
  have h2 := Real.log_le_log hK0 h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at h2
  have h3 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

/-- **The gates of the entropy theorem** are at most a constant times `(1 + ℓ) T₂`, `ℓ = log (1 + log n)`. -/
theorem engine_gates_le {C W x ℓ t a m lK lv : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hx : 1 ≤ x) (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hWx : W * x ≤ 24 * t) (hK : lK ≤ a + ℓ + x) (hv : lv ≤ m * x) :
    C * (256 * t * (1 + ℓ) + W * (1 + lK + lv)) ≤ C * (256 + 24 * (3 + a + m)) * ((1 + ℓ) * t) := by
  have hWt : W ≤ 24 * t := (le_mul_of_one_le_right hW hx).trans hWx
  have h1 : W * (1 + lK + lv) ≤ W * (1 + (a + ℓ + x) + m * x) := mul_le_mul_of_nonneg_left (by linarith) hW
  have h2 := mul_le_mul_of_nonneg_right hWt (by linarith : 0 ≤ 1 + a + ℓ)
  have h3 := mul_le_mul_of_nonneg_left hWx hm
  have ht : 0 ≤ t := by linarith
  have h4 : 0 ≤ t * ℓ * (2 + a + m) := by positivity
  have h5 : 256 * t * (1 + ℓ) + W * (1 + lK + lv) ≤ (256 + 24 * (3 + a + m)) * ((1 + ℓ) * t) := by
    have h6 : 0 ≤ t := ht
    nlinarith only [h1, h2, h3, h4, h6, hWx]
  calc _ ≤ C * ((256 + 24 * (3 + a + m)) * ((1 + ℓ) * t)) := mul_le_mul_of_nonneg_left h5 hC
    _ = _ := by ring

/-! ## The seed and the systems with few sites -/

/-- Repetitions of the 2-design that give the accuracy of the seed. -/
def llSeedC (k : ℕ) : ℝ := 2 * (mlExp k * (Real.log 64 + mlM k)) + 1

theorem llSeedC_pos (k : ℕ) : 0 < llSeedC k := by
  have := mlM_ge_one k
  have h : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  unfold llSeedC
  positivity

/-- **The seed.** A constant number of repetitions of `T₂` gates of accuracy `θ` gives the accuracy that `flat_state`
needs at `δ = mlDel θ k`. -/
theorem exists_seed {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {θ : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {T₂ : ℕ} (hS : ParErrLe (iidLawW n q w T₂) 1 1 θ) (k : ℕ) :
    ∃ R : ℕ, (R : ℝ) ≤ llSeedC k ∧
      ParErrLe (iidLawW n q w (R * T₂)) 1 1 ((1 / 64 : ℝ) ^ mlExp k * mlDel θ k ^ mlExp k) := by
  have hm0 : mlExp k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hδ0 := mlDel_pos hθ k
  have hδ12 := mlDel_le hθ hθ4 k
  have hδM := log_mlDel_le hθ hθ4 k
  have hx : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4, ma_log_four.1]
  have h64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hM1 := mlM_ge_one k
  rw [← mul_pow]
  set η : ℝ := 1 / 64 * mlDel θ k with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ^ mlExp k < 1 := pow_lt_one₀ hη0.le (by linarith) hm0
  have hηl : Real.log (1 / η ^ mlExp k) ≤ mlExp k * (Real.log 64 + mlM k) * Real.log (1 / θ) := by
    have e : Real.log (1 / η ^ mlExp k) = mlExp k * (Real.log 64 + Real.log (1 / mlDel θ k)) := by
      rw [one_div, Real.log_inv, Real.log_pow, hη, Real.log_mul (by norm_num) hδ0.ne', one_div, Real.log_inv, one_div,
        Real.log_inv]
      ring
    have h2 := le_mul_of_one_le_right h64 hx
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  refine ⟨maReps θ (η ^ mlExp k), ?_, parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 hS
    (one_le_maReps hθ hθ4 (pow_pos hη0 _) hη1) le_rfl) (maReps_spec hθ hθ4 (pow_pos hη0 _) le_rfl)⟩
  have h := maReps_le hθ hθ4 (by positivity) hηl
  have e : 2 * (mlExp k * (Real.log 64 + mlM k) * Real.log (1 / θ)) / Real.log (1 / θ) =
      2 * (mlExp k * (Real.log 64 + mlM k)) := by field_simp
  rw [e] at h
  exact h

/-- **Few sites.** If `n ≤ B log (1/θ)`, the spectral gap gives the accuracy after `O(T₂)` gates. -/
theorem aFwdLe_few_sites (hq : 2 ≤ q) (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) {c : ℕ} (hc : G.IsEdgeConnected c) (hc1 : 1 ≤ c) {θ B S : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (hB0 : 0 ≤ B) (hB : (n : ℝ) ≤ B * Real.log (1 / θ)) (hS : (reE G : ℝ) / c * Real.log (1 / θ) ≤ 24 * S) {T : ℕ}
    (hT : mlSmallC q k Δ * (B + 1) * (24 * maK k) * S ≤ T) :
    AFwdLe (iidLawW n q (reW G) T) k (kTheta 136 θ k) := by
  have hτ0 := kTheta_pos (κ := 136) (by norm_num) hθ k
  have hτθ := kTheta_le_self hθ hθ4 k
  have hKa := maK_ge_one k
  have hxτ : Real.log (1 / θ) ≤ Real.log (1 / kTheta 136 θ k) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hτ0 hτθ)
  refine aFwdLe_smallN_of_le hq hk hΔ hgap hn hconn hc hc1 hτ0 (by linarith)
    (hB.trans (mul_le_mul_of_nonneg_left hxτ hB0)) (le_trans ?_ hT)
  have h1 : (reE G : ℝ) / c * Real.log (1 / kTheta 136 θ k) ≤ 24 * maK k * S := by
    have h2 := mul_le_mul_of_nonneg_left (log_kTheta_le hθ hθ4 k) (by positivity : 0 ≤ (reE G : ℝ) / c)
    have h3 := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ maK k)
    linarith
  rw [mul_assoc _ (24 * maK k) S]
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (mlSmallC_pos q k hΔ).le (by linarith))

/-! ## The middle -/

/-- **The middle at the accuracy of the ladder, from the entropy theorem.** `T ≥ C (1 + log (1 + log n)) T₂` gates have
parallel error at most `kTheta 136 θ k` in every sector `p + p' ≤ k`, if `T₂` gates have `(1, 1)`- and `(2, 0)`-error at
most `θ ≤ 1/4`. -/
theorem matchedLogLog_middle_of_engine (h : EngineStmt) (hq : 2 ≤ q) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T₂ T : ℕ),
      3 ≤ n → 0 < θ → θ ≤ 1 / 4 → G.Connected →
      ParErrLe (iidLawW n q (reW G) T₂) 1 1 θ → ParErrLe (iidLawW n q (reW G) T₂) 2 0 θ →
      C * (1 + Real.log (1 + Real.log n)) * T₂ ≤ T → AFwdLe (iidLawW n q (reW G) T) k (kTheta 136 θ k) := by
  obtain ⟨CK, C, hCK, hC, hmix, hsing⟩ := exists_common_fit h hq hk
  obtain ⟨Δ, hΔ, hgap⟩ := exists_pathGapGe_pos hq k
  have hM1 := mlM_ge_one k
  have hKa := maK_ge_one k
  have hsm := mlSmallC_pos q k hΔ
  have hl4 := ma_log_four.1
  set M := mlM k
  set Mv : ℝ := 2 * M + midJ k * Real.log 4 with hMv
  have hMv0 : 0 ≤ Mv := by positivity
  set A : ℝ := (CK + 1) * (1 + Mv) with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA1
  set B : ℝ := 2 * (4 * A) * (2 + Real.log (2 * (4 * A))) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (2 * (4 * A)) := Real.log_nonneg (by linarith)
    positivity
  set C1 : ℝ := llSeedC k with hC1
  set C2 : ℝ := C * (256 + 24 * (3 + Real.log A + Mv)) + 1 with hC2
  set C3 : ℝ := midJ k * (4 / Δ ^ 2 * (24 * M) + 1) with hC3
  set C4 : ℝ := mlSmallC q k Δ * (B + 1) * (24 * maK k) with hC4
  have hC10 : 0 < C1 := llSeedC_pos k
  have hC20 : 0 ≤ C2 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hC40 : 0 ≤ C4 := by positivity
  clear_value C1 C2 C3 C4
  refine ⟨C1 + C2 + C3 + C4, by positivity, ?_⟩
  intro n θ G _ T₂ T hn hθ hθ4 hconn hS hS2 hT
  have hn2 : 2 ≤ n := by omega
  obtain ⟨c, hc⟩ := me_exists_minCut (G := G) hn2
  obtain ⟨hc1, hcE, -⟩ := hc.bounds hconn
  obtain ⟨-, hcut, hcn⟩ := cut_facts hn2 hconn hc
  obtain ⟨hXe, hXκ⟩ := X_of_design hq hn hconn hc hc1 (parErrLe_mono hS2 hθ4)
  have hlow : 1 / 24 * ((reE G : ℝ) / c) * Real.log (1 / θ) ≤ T₂ := by
    obtain ⟨-, S, hS, hS', hcard⟩ := hc
    exact graph_log_lower_of_parErrLe hq hn hS hS' hcard hθ4 hS2
  have hcc := hc.1
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn2 hconn)
  have hT1 : (1 : ℝ) ≤ T₂ := by exact_mod_cast one_le_of_parErrLe hq hn2 hw0 hw1 (by linarith) hS2
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hx : 1 ≤ Real.log (1 / θ) := by linarith [ma_log_four_le hθ hθ4]
  have hΛ := ma_log_n_nonneg n
  have hℓ : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith)
  have hδ0 := mlDel_pos hθ k
  have hδ12 := mlDel_le hθ hθ4 k
  have hδM := log_mlDel_le hθ hθ4 k
  have hδs := mlDel_spec hθ k
  have hlv := log_midTmin_mlDel_le hθ hθ4 k
  set δ := mlDel θ k
  have hv0 := midTmin_pos (k := k) hδ0
  have hv1 : midTmin k δ ≤ 1 := (midTmin_le_half hδ0 (by linarith)).trans (by norm_num)
  have hlv0 : 0 ≤ Real.log (1 / midTmin k δ) := Real.log_nonneg ((one_le_div hv0).2 hv1)
  set x := Real.log (1 / θ) with hxdef
  set W : ℝ := (reE G : ℝ) / c with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hWx : W * x ≤ 24 * T₂ := by linarith
  set ℓ := Real.log (1 + Real.log n)
  set S : ℝ := (1 + ℓ) * T₂ with hSdef
  have hT₂0 : (0 : ℝ) ≤ T₂ := by linarith
  have hTS : (T₂ : ℝ) ≤ S := by rw [hSdef]; linarith [mul_nonneg hℓ hT₂0]
  have hT' : C1 * S + C2 * S + C3 * S + C4 * S ≤ T := by
    refine le_trans (le_of_eq ?_) hT
    rw [hSdef]; ring
  have hS0 : 0 ≤ S := by linarith
  have p1 : 0 ≤ C1 * S := by positivity
  have p2 : 0 ≤ C2 * S := by positivity
  have p3 : 0 ≤ C3 * S := by positivity
  have p4 : 0 ≤ C4 * S := by positivity
  -- the cutoff
  set K : ℕ := ⌈CK * (1 + Real.log n + Real.log (1 / midTmin k δ))⌉₊ with hKdef
  have hKge : CK * (1 + Real.log n + Real.log (1 / midTmin k δ)) ≤ K := Nat.le_ceil _
  have hK0 : 0 < K := Nat.ceil_pos.2 (mul_pos hCK (by linarith))
  have hKle : (K : ℝ) ≤ A * (1 + Real.log n + x) := by
    have h1 := ma_ceil_le (le_refl (CK * (1 + Real.log n + Real.log (1 / midTmin k δ))))
      (mul_nonneg hCK.le (by linarith))
    have h2 : 1 + Real.log n + Real.log (1 / midTmin k δ) ≤ (1 + Mv) * (1 + Real.log n + x) := by
      have h3 : 0 ≤ Mv * (1 + Real.log n) := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ CK + 1)
    calc (K : ℝ) ≤ (CK + 1) * (1 + Real.log n + Real.log (1 / midTmin k δ)) := by linarith
      _ ≤ A * (1 + Real.log n + x) := by rw [hA, mul_assoc]; exact h3
  clear_value K
  by_cases hbig : 4 * K ≤ n
  · -- the seed
    obtain ⟨R, hR, hseed⟩ := exists_seed hw0 hw1 hθ hθ4 hS k
    rw [← hC1] at hR
    -- the entropy theorem
    set g : ℝ := C * (256 * T₂ * (1 + ℓ) + W * (1 + Real.log K + Real.log (1 / midTmin k δ))) with hgdef
    have hgle : g ≤ C * (256 + 24 * (3 + Real.log A + Mv)) * S :=
      engine_gates_le hC.le hW0 hx hℓ hlA hMv0 hWx (log_size_le hK0 hA1 hΛ (by linarith) hKle) hlv
    set N : ℕ := ⌈g⌉₊
    have hN : (N : ℝ) ≤ C2 * S := by
      have h1 := ma_ceil_le hgle (by positivity)
      rw [hC2]
      linarith
    have hfit : ∀ N' : ℕ, N ≤ N' → FitHyp G c K N' (midTmin k δ) (256 * T₂) CK C := fun N' hN' =>
      ⟨hn, hconn, hc1, hcut, hcn, hv0, hv1, hKge, hbig, hXκ, hXe, by
        rw [← reE_eq_card_edgeFinset]
        exact (Nat.le_ceil g).trans (by exact_mod_cast hN')⟩
    -- the levels
    set s := mlS Δ (reE G) c δ
    have hs : (s : ℝ) ≤ 4 / Δ ^ 2 * (W * (M * x)) + 1 := ml_gap_steps_le hΔ hc1 hcE (by positivity) hδM
    have hg0 := mlGap_pos hΔ (reE_pos hn2 hconn) c
    have hg1 := mlGap_le_one hq (by omega : 1 ≤ k) hΔ hgap hn2 hconn hcc
    have hcnt : R * T₂ + N + midJ k * s ≤ T := by
      have e1 : (R : ℝ) * T₂ ≤ C1 * S := mul_le_mul hR hTS hT₂0 hC10.le
      have e3 : (midJ k : ℝ) * s ≤ C3 * S := by
        have h1 : 4 / Δ ^ 2 * (W * (M * x)) + 1 ≤ (4 / Δ ^ 2 * (24 * M) + 1) * S := by
          have h0 : W * (M * x) ≤ 24 * M * S := by
            have h2 := mul_le_mul_of_nonneg_left (hWx.trans (by linarith : 24 * (T₂ : ℝ) ≤ 24 * S))
              (by linarith : 0 ≤ M)
            linarith
          have h := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 4 / Δ ^ 2)
          linarith
        have h := mul_le_mul_of_nonneg_left (hs.trans h1) (Nat.cast_nonneg (α := ℝ) (midJ k))
        rw [hC3]
        linarith
      have h : ((R * T₂ + N + midJ k * s : ℕ) : ℝ) ≤ T := by
        push_cast
        linarith
      exact_mod_cast h
    rw [← hδs]
    refine aFwdLe_of_blocks hq hΔ hgap hn2 hconn hcc (by linarith) (by linarith) ?_ ?_
      ((ml_gap_steps hg0 hg1 hδ0).trans (by linarith)) hcnt
    · intro p p' h0 hpk α _ _
      exact (mapErr_of_secLeW (isProbW_reW hn2 hconn)
        (hsing p p' h0 hpk n G c K (R * T₂ + N) _ _ (hfit _ (Nat.le_add_left _ _))) α).mono
          ((ml_sqrt_midTmin_le (k := k) hδ0).trans (by linarith))
    · intro r r' hrk α _ _ ρ hρ hQ M' hM' hM1'
      exact hmix r r' hrk n G c K N (R * T₂) δ _ hδ0 (by linarith) (hfit N le_rfl) hseed α ρ hρ hQ M' hM' hM1'
  · -- few sites
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnK : (n : ℝ) ≤ 4 * K := by exact_mod_cast (not_le.1 hbig).le
    have hnB : (n : ℝ) ≤ B * x := ml_le_log_of_le hn0 (by linarith) hx (by linarith)
    exact aFwdLe_few_sites hq (by omega) hΔ hgap hn2 hconn hcc hc1 hθ hθ4 hB0 hnB
      (hWx.trans (by linarith : 24 * (T₂ : ℝ) ≤ 24 * S)) (by rw [← hC4]; linarith)

/-! ## The strong error -/

/-- **Matched reduction with a factor `log log n`, random edges of any connected graph, from the entropy theorem.** -/
theorem randomEdgeMatchedLogLog_of_engine (h : EngineStmt) : RandomEdgeMatchedLogLog := by
  intro q k hq hk
  obtain ⟨C, hC, hmid⟩ := matchedLogLog_middle_of_engine h hq (by omega : 2 ≤ k)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨k * (11 * 2 ^ k + (C + 1)), by positivity, ?_⟩
  intro n θ G _ T₂ T hn hθ hθ4 hconn hS hT
  have hw0 := reW_nonneg G
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hA2 : AFwdLe (iidLawW n q (reW G) T₂) 2 θ := aFwdLe_iidLawW_of_sErrLe (by omega) hS
  have hT2 : (1 : ℝ) ≤ T₂ := by
    exact_mod_cast one_le_of_parErrLe hq hn hw0 hw1 (by linarith) (hA2 2 0 (by omega))
  have hℓ : 0 ≤ Real.log (1 + Real.log n) := Real.log_nonneg (by linarith [ma_log_n_nonneg n])
  set ℓ := Real.log (1 + Real.log n)
  set S : ℝ := (1 + ℓ) * T₂ with hSdef
  have hTS : (T₂ : ℝ) ≤ S := by rw [hSdef]; linarith [mul_nonneg hℓ (by linarith : (0 : ℝ) ≤ T₂)]
  have hT' : (k : ℝ) * (11 * 2 ^ k * S + (C + 1) * S) ≤ T := by
    refine le_trans (le_of_eq ?_) hT
    rw [hSdef]; ring
  rcases hn.eq_or_lt with h2 | h3
  · -- two sites: one gate is Haar
    subst h2
    have h5 : (((k - 1) * 2 + (k - 2) * 0 : ℕ) : ℝ) ≤ T := by
      refine le_trans ?_ hT'
      have h6 : (2 : ℝ) ≤ 11 * 2 ^ k * S + (C + 1) * S := by
        have h7 : (11 : ℝ) * 1 ≤ 11 * 2 ^ k * S := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h2k (by linarith)) (by norm_num)
        have h8 : 0 ≤ (C + 1) * S := mul_nonneg (by linarith) (by linarith)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ k)
      rw [Nat.mul_zero, Nat.add_zero, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast at h7 ⊢
      linarith
    refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith)
      (fun m hm => ?_) (fun m hm p p' hp => ?_) (by exact_mod_cast h5)
    · refine sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_two hw1 1) (aFwdLe_two hw1 2) hm) ?_
      simpa using (kEpsTwo_mem (k := k) (κ := 136) le_rfl hθ (by linarith)).1.le
    · exact parErrLe_mono (aFwdLe_iidLawW_of_le hw0 hw1 (aFwdLe_two hw1 k) (by omega) p p' hp)
        (kTheta_pos (by norm_num) hθ k).le
  · have he0 := maEps1_pos hθ hθ4 k
    have he1 : maEps1 θ k < 1 := maEps1_lt_one hθ hθ4 k
    have hL : ∀ m, maTL k T₂ θ ≤ m → SErrLe (iidLawW n q (reW G) m) 2 (kEpsTwo 136 θ k) := by
      intro m hm
      have h2 : AFwdLe (iidLawW n q (reW G) (maReps θ (maEps1 θ k) * T₂)) 2 (maEps1 θ k) := fun p p' hp =>
        parErrLe_mono (parErrLe_iidLawW_iterate hw0 hw1 (hA2 p p' hp) (one_le_maReps hθ hθ4 he0 he1) le_rfl)
          (maReps_spec hθ hθ4 he0 le_rfl)
      exact sErrLe_mono (sErrLe_two_iidLawW_of_aFwdLe_at hw0 hw1 (aFwdLe_mono_k h2 (by omega)) h2
        (by unfold maTL at hm; omega)) (maEps1_level hθ hθ4 k)
    have hTL := maTL_le hk hθ hθ4 T₂
    have hTM : (⌈C * S⌉₊ : ℝ) ≤ (C + 1) * S := by
      have h1 := ma_ceil_le (le_refl (C * S)) (mul_nonneg hC.le (by linarith))
      linarith
    refine sErrLe_iidLawW_of_blocks (iidLevelW hw0 hw1) hk (κ := 136) le_rfl hθ (by linarith) hL
      (TM := ⌈C * S⌉₊) (fun m hm => ?_) ?_
    · refine hmid n θ G T₂ m h3 hθ hθ4 hconn (hA2 1 1 (by omega)) (hA2 2 0 (by omega)) ?_
      rw [mul_assoc]
      exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C * S⌉₊ ≤ m))
    · have h : (((k - 1) * maTL k T₂ θ + (k - 2) * ⌈C * S⌉₊ : ℕ) : ℝ) ≤ T := by
        refine le_trans ?_ hT'
        have e1 : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
        have e2 : ((k - 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 2
        have h0 : (11 : ℝ) * 2 ^ k * T₂ ≤ 11 * 2 ^ k * S := mul_le_mul_of_nonneg_left hTS (by positivity)
        have h1 := mul_le_mul e1 (hTL.trans h0) (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ k)
        have h2 := mul_le_mul e2 hTM (Nat.cast_nonneg _) (by linarith : (0 : ℝ) ≤ k)
        push_cast
        linarith
      exact_mod_cast h

end StrongKDesign

end
