import Designs.Graphs.GridDBrick
import Designs.LowerBounds.RelativeDepth.Proof
import Designs.Model.RandomSchedule
import Designs.Operational.Relative
import Designs.Operational.RelativeForms
import Designs.Strong.Additive.SecondMoments.RandomEdges.CutBoundary
import Designs.TwoCopies.Criteria.SameKernel
import Misc.Designs.Sharpenings.LabelChain.TotalVariation
import Designs.Weak.Relative.SecondMoments.Converse
import Misc.Designs.BlockEquilibration.WallCost.Chars
import Misc.Designs.Sharpenings.GridSpeed.Statement

/-!
# A lower bound for weak 2-designs with relative error, from the trace of the sign chain

The sign kernel `P` of a circuit satisfies `P(σ, σ) ≤ (1 + ε) Π(σ, σ)` for the kernel `Π` of Haar, and `tr Π = 2`. So
`tr P ≤ 2 (1 + ε)`. In the basis of characters `χ_A`, `A` a set of sites, `P` has nonnegative entries `M(A, B)`, and
`M(∅, ∅) = M(univ, univ) = 1`. So `ε ≥ (tr M − 2)/2` is at least half the sum of `M(A, A)` over any family of other sets.

A gate with exactly one end in `A` moves `A` to `A` plus both ends or `A` minus both ends, each with weight
`β = 1/(q + 1/q)`; other gates do nothing. For each site `x` we follow one path of sets that contain `x`: a gate at `x`
adds its other end, and any other gate with exactly one end in the set removes that end. The set returns to itself for
a suitable start (a fixed point of a monotone map). Then as many sites are removed as added, so the weight is at least
`β^(2d)` if `x` has at most `d` gates. The set has at most `d + 1` sites, hence the `n` choices of `x` give at least
`n/(d + 1)` different sets.

## Main results

* `trace_le_of_isRelativeDesign`: `tr M ≤ 2 (1 + ε)`.
* `le_trace`: `n β^(2d) ≤ (d + 1) (tr M − 2)`.
* `relativeGatesLower`, `relativeDepthLower`, `relativeDepthLower_brickwork`.
-/

open Finset

noncomputable section

namespace StrongDesign.RelativeLower

open BlockEquilibration

variable {n : ℕ}

/-! ## The trace is at most `2 (1 + ε)` -/

theorem sum_sectorKernel_diag {r : ℝ} (hr : 1 < r) : ∑ σ : Config n, sectorKernel r σ σ ≤ 2 := by
  have h : ∀ s : ℝ, ∑ σ : Config n, (if parity σ = s then sectorKernel r σ σ else 0) ≤ 1 := by
    intro s
    by_cases hs : ∃ τ : Config n, parity τ = s
    · obtain ⟨τ, rfl⟩ := hs
      refine (sum_le_sum fun σ _ => le_of_eq ?_).trans (sum_sectorKernel hr τ).le
      unfold sectorKernel
      by_cases h : parity σ = parity τ
      · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    · push Not at hs
      rw [sum_eq_zero fun σ _ => ite_eq_right (hs σ)]
      exact zero_le_one
  have h1 := add_le_add (h 1) (h (-1))
  rw [← sum_add_distrib] at h1
  refine le_trans (sum_le_sum fun σ _ => le_of_eq ?_) (h1.trans (by norm_num))
  rcases parity_cases σ with h | h <;> rw [h] <;> norm_num

/-- **The trace of the sign chain** of a weak 2-design with relative error `ε` is at most `2 (1 + ε)`. -/
theorem trace_le_of_isRelativeDesign {q M : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hq : 2 ≤ q) {S : Fin M → Edge n}
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q S) 2 ε) :
    (schedCharMat (q : ℝ) (toGateList S)).trace ≤ 2 * (1 + ε) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 : (RandomSchedule.fixed (List.ofFn S)).MomentLe q (1 + ε) := by
    have h2 := (StrongKDesign.isRelativeDesign_circuitLaw_iff (by omega) S 2 ε).1 h
    rw [← StrongKDesign.randLaw_fixed] at h2
    exact ((StrongKDesign.moment_iff_weakRelLe (by omega) _ ε).2 h2).2
  have h3 : ∀ σ, schedKernel (q : ℝ) (toGateList S) σ σ ≤ (1 + ε) * sectorKernel (q : ℝ) σ σ := fun σ => by
    have h4 := mean_schedKernel_le_of_momentLe hn hq h1 σ σ
    rwa [RandomSchedule.mean_fixed, Boundary.apply_get_ofFn S fun _ R => toGateList R] at h4
  have hε : 0 ≤ 1 + ε := by
    have τ : Config n := fun _ => true
    have h6 := sum_le_sum fun σ (_ : σ ∈ univ) => mean_schedKernel_le_of_momentLe hn hq h1 τ σ
    rw [← mul_sum, sum_sectorKernel hq', mul_one] at h6
    refine le_trans (sum_nonneg fun σ _ => ?_) h6
    rw [RandomSchedule.mean_fixed]
    exact schedKernel_nonneg hq' _ _ _
  rw [← trace_sched_eq_trace_schedCharMat hq']
  calc _ ≤ ∑ σ : Config n, (1 + ε) * sectorKernel (q : ℝ) σ σ := sum_le_sum fun σ _ => h3 σ
    _ ≤ 2 * (1 + ε) := by
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_sectorKernel_diag hq') hε

/-! ## The path of sets of one site -/

/-- One gate: a gate at `x` adds its ends, any other gate removes a single end. -/
def step (x : Fin n) (e : Gate n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if e.fst = x ∨ e.snd = x then A ∪ {e.fst, e.snd} else if IsCross A e then A \ {e.fst, e.snd} else A

/-- All gates of a list; the last one acts first. -/
def grow (x : Fin n) (W : List (Gate n)) (A : Finset (Fin n)) : Finset (Fin n) := W.foldr (step x) A

/-- The number of gates at `x`. -/
def hits (x : Fin n) (W : List (Gate n)) : ℕ := W.countP fun e => decide (e.fst = x ∨ e.snd = x)

theorem mem_step_of_ne {x : Fin n} {e : Gate n} (h : ¬ (e.fst = x ∨ e.snd = x)) {A : Finset (Fin n)} {i : Fin n} :
    i ∈ step x e A ↔ i ∈ A ∧ (i = e.fst ∨ i = e.snd → e.fst ∈ A ∧ e.snd ∈ A) := by
  rw [step, ite_eq_right h]
  by_cases hc : IsCross A e
  · rw [ite_eq_left hc]
    unfold IsCross at hc
    simp only [mem_sdiff, mem_insert, mem_singleton]
    tauto
  · rw [ite_eq_right hc]
    unfold IsCross at hc
    refine ⟨fun hi => ⟨hi, ?_⟩, fun hi => hi.1⟩
    rintro (rfl | rfl) <;> tauto

theorem step_mono (x : Fin n) (e : Gate n) : Monotone (step x e) := by
  intro A B hAB
  by_cases h : e.fst = x ∨ e.snd = x
  · rw [step, step, ite_eq_left h, ite_eq_left h]
    exact union_subset_union_left hAB
  · intro i hi
    rw [mem_step_of_ne h] at hi ⊢
    exact ⟨hAB hi.1, fun h' => ⟨hAB (hi.2 h').1, hAB (hi.2 h').2⟩⟩

theorem mem_step {x : Fin n} (e : Gate n) {A : Finset (Fin n)} (hx : x ∈ A) : x ∈ step x e A := by
  by_cases h : e.fst = x ∨ e.snd = x
  · rw [step, ite_eq_left h]
    exact mem_union_left _ hx
  · rw [mem_step_of_ne h]
    exact ⟨hx, fun h' => absurd (h'.imp Eq.symm Eq.symm) h⟩

theorem grow_mono (x : Fin n) (W : List (Gate n)) : Monotone (grow x W) := by
  induction W with
  | nil => exact monotone_id
  | cons e W ih => exact (step_mono x e).comp ih

theorem mem_grow {x : Fin n} (W : List (Gate n)) {A : Finset (Fin n)} (hx : x ∈ A) : x ∈ grow x W A := by
  induction W with
  | nil => exact hx
  | cons e W ih => exact mem_step e ih

theorem grow_subset {x : Fin n} {W : List (Gate n)} {A N : Finset (Fin n)} (hA : A ⊆ N)
    (hN : ∀ e ∈ W, e.fst = x ∨ e.snd = x → e.fst ∈ N ∧ e.snd ∈ N) : grow x W A ⊆ N := by
  induction W with
  | nil => exact hA
  | cons e W ih =>
    have h1 := ih fun e' he' => hN e' (List.mem_cons_of_mem e he')
    change step x e (grow x W A) ⊆ N
    by_cases h : e.fst = x ∨ e.snd = x
    · obtain ⟨h2, h3⟩ := hN e List.mem_cons_self h
      rw [step, ite_eq_left h]
      exact union_subset h1 (insert_subset h2 (singleton_subset_iff.2 h3))
    · exact fun i hi => h1 ((mem_step_of_ne h).1 hi).1

/-- `x` and the sites it shares a gate with. -/
theorem exists_partners (x : Fin n) (W : List (Gate n)) : ∃ N : Finset (Fin n), x ∈ N ∧ N.card ≤ hits x W + 1 ∧
    ∀ e ∈ W, e.fst = x ∨ e.snd = x → e.fst ∈ N ∧ e.snd ∈ N := by
  induction W with
  | nil => exact ⟨{x}, mem_singleton_self x, by simp [hits], fun e he => absurd he List.not_mem_nil⟩
  | cons e W ih =>
    obtain ⟨N, hx, hc, hN⟩ := ih
    by_cases h : e.fst = x ∨ e.snd = x
    · have h1 : hits x (e :: W) = hits x W + 1 := List.countP_cons_of_pos (decide_eq_true h)
      have key : ∀ i, (e.fst ∈ insert i N ∧ e.snd ∈ insert i N) → ∃ N : Finset (Fin n), x ∈ N ∧
          N.card ≤ hits x (e :: W) + 1 ∧ ∀ e' ∈ e :: W, e'.fst = x ∨ e'.snd = x → e'.fst ∈ N ∧ e'.snd ∈ N := by
        refine fun i hi => ⟨insert i N, mem_insert_of_mem hx, ?_, fun e' he' h' => ?_⟩
        · have := card_insert_le i N
          omega
        · rcases List.mem_cons.1 he' with rfl | he'
          · exact hi
          · exact ⟨mem_insert_of_mem (hN e' he' h').1, mem_insert_of_mem (hN e' he' h').2⟩
      rcases h with h | h
      · exact key e.snd ⟨mem_insert_of_mem (h ▸ hx), mem_insert_self _ _⟩
      · exact key e.fst ⟨mem_insert_self _ _, mem_insert_of_mem (h ▸ hx)⟩
    · have h1 : hits x (e :: W) = hits x W := List.countP_cons_of_neg (by rwa [decide_eq_true_eq])
      refine ⟨N, hx, by rwa [h1], fun e' he' h' => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd h' h
      · exact hN e' he' h'

/-- A set that returns to itself. -/
theorem exists_fixed (x : Fin n) (W : List (Gate n)) :
    ∃ A : Finset (Fin n), x ∈ A ∧ A.card ≤ hits x W + 1 ∧ grow x W A = A := by
  obtain ⟨N, hx, hc, hN⟩ := exists_partners x W
  have h0 : ({x} : Finset (Fin n)) ≤ grow x W {x} := singleton_subset_iff.2 (mem_grow W (mem_singleton_self x))
  have hm := (grow_mono x W).monotone_iterate_of_le_map h0
  obtain ⟨m, h⟩ := WellFoundedGT.monotone_chain_condition ⟨fun m => (grow x W)^[m] {x}, hm⟩
  have h1 : (grow x W)^[m] {x} = (grow x W)^[m + 1] {x} := h (m + 1) (Nat.le_succ m)
  have h2 : ∀ m, (grow x W)^[m] {x} ⊆ N := by
    intro m
    induction m with
    | zero => exact singleton_subset_iff.2 hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact grow_subset ih hN
  refine ⟨(grow x W)^[m] {x}, hm (Nat.zero_le m) (mem_singleton_self x), (card_le_card (h2 m)).trans hc, ?_⟩
  rw [← Function.iterate_succ_apply' (grow x W) m]
  exact h1.symm

/-! ## The weight of the path -/

theorem beta_pos {q : ℝ} (hq : 1 < q) : 0 < beta q := div_pos (by linarith) (by positivity)

theorem beta_le_one {q : ℝ} (hq : 1 < q) : beta q ≤ 1 := by
  unfold beta
  rw [div_le_one (by positivity)]
  nlinarith

theorem charMat_step_ge {q : ℝ} (hq : 1 < q) {x : Fin n} (e : Gate n) {A : Finset (Fin n)} (hx : x ∈ A) :
    beta q ^ (2 * (if e.fst = x ∨ e.snd = x then 1 else 0) + A.card) ≤
      charMat q e (step x e A) A * beta q ^ (step x e A).card := by
  have hb := beta_pos hq
  have h1 := beta_le_one hq
  by_cases hc : IsCross A e
  · obtain ⟨c1, c2⟩ := wc_cross_card hc
    have hM : ∀ U, U = A \ {e.fst, e.snd} ∨ U = A ∪ {e.fst, e.snd} → beta q ≤ charMat q e U A := by
      intro U hU
      unfold charMat
      rw [ite_eq_left hc]
      refine le_mul_of_one_le_right hb.le ?_
      rcases hU with h | h
      · rw [ite_eq_left h]
        split_ifs <;> norm_num
      · rw [ite_eq_left h]
        split_ifs <;> norm_num
    by_cases h : e.fst = x ∨ e.snd = x
    · rw [step, ite_eq_left h, ite_eq_left h, c2]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hM _ (Or.inr rfl)) (by positivity))
      ring
    · rw [step, ite_eq_right h, ite_eq_left hc, ite_eq_right h]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hM _ (Or.inl rfl)) (by positivity))
      rw [← c1]
      ring
  · have hs : step x e A = A := by
      unfold step
      split_ifs with h
      · unfold IsCross at hc
        refine union_eq_left.2 (insert_subset ?_ (singleton_subset_iff.2 ?_)) <;> rcases h with h | h <;>
          rw [← h] at hx <;> tauto
      · rfl
    have hM : charMat q e A A = 1 := by
      unfold charMat
      rw [ite_eq_right hc, ite_eq_left rfl]
    rw [hs, hM, one_mul]
    exact pow_le_pow_of_le_one hb.le h1 (Nat.le_add_left _ _)

/-- **The weight of the path**: `β` per added and per removed site. -/
theorem schedCharMat_grow_ge {q : ℝ} (hq : 1 < q) {x : Fin n} (W : List (Gate n)) {A : Finset (Fin n)} (hx : x ∈ A) :
    beta q ^ (2 * hits x W + A.card) ≤ schedCharMat q W (grow x W A) A * beta q ^ (grow x W A).card := by
  have hb := beta_pos hq
  induction W with
  | nil => simp [hits, grow]
  | cons e W ih =>
    set B := grow x W A with hB
    have hBx : x ∈ B := mem_grow W hx
    have hg : grow x (e :: W) A = step x e B := rfl
    have h1 := charMat_step_ge hq e hBx
    have h2 : charMat q e (step x e B) B * schedCharMat q W B A ≤ schedCharMat q (e :: W) (step x e B) A := by
      rw [schedCharMat_cons, Matrix.mul_apply]
      exact single_le_sum (f := fun V => charMat q e (step x e B) V * schedCharMat q W V A)
        (fun V _ => mul_nonneg (charMat_nonneg hq e _ _) (schedCharMat_nonneg hq W _ _)) (mem_univ B)
    set a := 2 * (if e.fst = x ∨ e.snd = x then 1 else 0) with ha
    have hh : 2 * hits x (e :: W) = 2 * hits x W + a := by
      unfold hits
      rw [List.countP_cons, mul_add, ha]
      simp only [decide_eq_true_eq]
    rw [hg, hh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc beta q ^ (2 * hits x W + a + A.card) = beta q ^ (2 * hits x W + A.card) * beta q ^ a := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ schedCharMat q W B A * beta q ^ B.card * beta q ^ a := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = schedCharMat q W B A * beta q ^ (a + B.card) := by rw [pow_add]; ring
      _ ≤ schedCharMat q W B A * (charMat q e (step x e B) B * beta q ^ (step x e B).card) :=
          mul_le_mul_of_nonneg_left h1 (schedCharMat_nonneg hq W _ _)
      _ = _ := by ring

/-- **Lower bound for the trace**: `n β^(2d) ≤ (d + 1) (tr M − 2)` if every site has at most `d` gates. -/
theorem le_trace {q : ℝ} (hq : 1 < q) {W : List (Gate n)} {d : ℕ} (hd : ∀ x, hits x W ≤ d) (hn : d + 2 ≤ n) :
    n * beta q ^ (2 * d) ≤ (d + 1) * ((schedCharMat q W).trace - 2) := by
  have hb := beta_pos hq
  choose A hxA hcard hfix using fun x => exists_fixed x W
  have hw : ∀ x, beta q ^ (2 * d) ≤ schedCharMat q W (A x) (A x) := fun x => by
    have h1 := schedCharMat_grow_ge hq W (hxA x)
    rw [hfix x, pow_add] at h1
    exact (pow_le_pow_of_le_one hb.le (beta_le_one hq) (Nat.mul_le_mul_left 2 (hd x))).trans
      (le_of_mul_le_mul_right h1 (by positivity))
  set 𝒜 := univ.image A with h𝒜
  have hcount : n ≤ 𝒜.card * (d + 1) := by
    have h1 : (univ : Finset (Fin n)) ⊆ 𝒜.biUnion id := fun x _ =>
      mem_biUnion.2 ⟨A x, mem_image_of_mem A (mem_univ x), hxA x⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul 𝒜 id (d + 1) fun U hU => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      exact (hcard x).trans (Nat.succ_le_succ (hd x)))
    rwa [card_univ, Fintype.card_fin] at h2
  have hu : (univ : Finset (Fin n)) ∉ 𝒜 := fun h => by
    obtain ⟨x, -, hx⟩ := mem_image.1 h
    have h1 := hcard x
    rw [hx, card_univ, Fintype.card_fin] at h1
    have := hd x
    omega
  have h0 : (∅ : Finset (Fin n)) ∉ insert univ 𝒜 := fun h => by
    rcases mem_insert.1 h with h | h
    · have h1 := congrArg card h
      rw [card_empty, card_univ, Fintype.card_fin] at h1
      omega
    · obtain ⟨x, -, hx⟩ := mem_image.1 h
      exact notMem_empty x (hx ▸ hxA x)
  have htr : 2 + 𝒜.card * beta q ^ (2 * d) ≤ (schedCharMat q W).trace := by
    have h1 : ∑ U ∈ insert ∅ (insert univ 𝒜), schedCharMat q W U U ≤ (schedCharMat q W).trace :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ => schedCharMat_nonneg hq W U U
    rw [sum_insert h0, sum_insert hu, schedCharMat_of_not_live q (wc_not_isLive_iff.2 (Or.inl rfl)),
      schedCharMat_of_not_live q (wc_not_isLive_iff.2 (Or.inr rfl)), ite_eq_left rfl, ite_eq_left rfl] at h1
    have h2 : 𝒜.card * beta q ^ (2 * d) ≤ ∑ U ∈ 𝒜, schedCharMat q W U U := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun U hU => ?_
      obtain ⟨x, -, rfl⟩ := mem_image.1 hU
      exact hw x
    linarith only [h1, h2]
  have h3 : (n : ℝ) ≤ 𝒜.card * (d + 1) := by exact_mod_cast hcount
  calc (n : ℝ) * beta q ^ (2 * d) ≤ 𝒜.card * (d + 1) * beta q ^ (2 * d) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (d + 1) * (𝒜.card * beta q ^ (2 * d)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [htr]) (by positivity)

theorem hits_toGateList {M : ℕ} (S : Fin M → Edge n) (x : Fin n) :
    hits x (toGateList S) = StrongKDesign.siteGates x (List.ofFn S) := by
  have h : (List.ofFn fun k => toGate (S k)) = (List.ofFn S).map toGate := by
    rw [List.map_ofFn]
    rfl
  rw [hits, toGateList, List.countP_reverse, h, List.countP_map]
  rfl

end RelativeLower

open RelativeLower BlockEquilibration

/-- **Lower bound for weak relative error, every circuit.** -/
theorem relativeGatesLower : RelativeGatesLower := by
  intro n q M d S ε hq hn hd h
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have h1 := le_trace hq' (W := toGateList S) (fun x => (hits_toGateList S x).trans_le (hd x)) hn
  have h2 := mul_le_mul_of_nonneg_left (trace_le_of_isRelativeDesign (by omega) hq h)
    (show (0 : ℝ) ≤ d + 1 by positivity)
  have hβ : beta (q : ℝ) * (q + 1 / q) = 1 := by
    unfold beta
    field_simp
  have h3 : (n : ℝ) * beta (q : ℝ) ^ (2 * d) ≤ 2 * (d + 1) * ε := by linarith only [h1, h2]
  calc (n : ℝ) = n * beta (q : ℝ) ^ (2 * d) * ((q : ℝ) + 1 / q) ^ (2 * d) := by
        rw [mul_assoc, ← mul_pow, hβ, one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Lower bound for the depth of weak 2-designs with relative error.** -/
theorem relativeDepthLower : RelativeDepthLower := by
  intro n q M T S ε hq hn hε hS h
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hS' : IsLayered (List.ofFn S).get T := (Boundary.apply_get_ofFn S fun _ R => IsLayered R T).symm ▸ hS
  have h1 := relativeGatesLower n q M T S ε hq hn (fun v => StrongKDesign.siteGates_le_of_isLayered v hS') h
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb : 1 < (q : ℝ) + 1 / q := by
    have : 0 < 1 / (q : ℝ) := by positivity
    linarith only [hq', this]
  have h2 : (n : ℝ) / (2 * (T + 1) * ε) ≤ ((q : ℝ) + 1 / q) ^ (2 * T) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  push_cast at h3
  rw [div_le_iff₀ (mul_pos two_pos (Real.log_pos hb))]
  linarith only [h3]

/-- The case of brickwork on the `D`-dimensional grid. The bound does not depend on `D`. -/
theorem relativeDepthLower_brickwork {L D q M T : ℕ} {σ : ℕ → Fin D × Fin 2} {S : Fin M → Edge (L ^ D)} {ε : ℝ}
    (hq : 2 ≤ q) (hT : T + 2 ≤ L ^ D) (hε : 0 < ε) (hS : List.ofFn S = brickwork L D T σ)
    (h : ApproxDesign.IsRelativeDesign (ApproxDesign.circuitLaw q S) 2 ε) :
    Real.log (((L ^ D : ℕ) : ℝ) / (2 * (T + 1) * ε)) / (2 * Real.log ((q : ℝ) + 1 / q)) ≤ T :=
  relativeDepthLower (L ^ D) q M T S ε hq hT hε (GridDBrick.brickwork_layered hS) h

end StrongDesign

end
