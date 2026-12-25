import Designs.Strong.Additive.HigherMoments.Matchings.CountOneState
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.OneGate
import Designs.Model.RandomEdgeUniform

/-!
# Uniformly random pairs: the count of the pair defect

Sector `(r + 1, r' + 1)`, one gate on a uniformly random pair of the `n` sites, `Φ = avgGateCEw .. (reW ⊤)`. The scaled
pair defect `H_A(ρ) = bellHq` is averaged over a uniform set of `|A|` sites (`symAvg`). A gate crosses a set of `a`
sites with probability between `2/n` and `2a/n`; a crossing gate moves the set to one of size `a ± 1` with the factor
`λ = stepLam q (1/8) < 1`, at the price of `D(ρ‖F_U ρ)`, `|U| = a + 1`. The coefficient of that price decays like
`q^{-a}`, so the factor `a` of the crossing probability is harmless.

## Main results

* `card_bd_top`, `two_div_le_bd_ratio`, `bd_ratio_le`: the crossing probability;
* `symAvg_bellHq_avgGate_le`: one gate, averaged over the sets of a given size;
* **`count_step`**: if `avg H_B(ρ) ≤ b + M` for all sizes `≤ L`, then
  `avg H_A(Φρ) ≤ b + (1 − 2 (1 − λ)/n) M + (C k²/n) X`, `X = avg_{|E| = 2} D(ρ‖F_E ρ)`, `C = matchCountC q γ`;
* **`pairCount_bound`**: the bound `avg H_A(ρ_s) ≤ b_L + pairCount .. s` along `ρ_s = Φ^s ρ` for `|A| ≤ L`, given a cap
  on the Bell weights;
* `staticZ_le_symAvg`: `staticZ ≤ (lem7C / q^{3B}) (n / B) · avg_{|A| = 3B} H_A`;
* `sum_pow_rec_le`: weighted sums of a sequence with a linear recursion.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

/-! ## The boundary of a set in the complete graph -/

section Boundary

variable {n : ℕ}

theorem card_bd_top (A : Finset (Fin n)) :
    ((SetChain.bd (⊤ : SimpleGraph (Fin n)) A).card : ℝ) = (A.card : ℝ) * ((n : ℝ) - A.card) := by
  have h : SetChain.bd (⊤ : SimpleGraph (Fin n)) A = A ×ˢ Aᶜ := by
    refine filter_true_of_mem fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    exact fun e => mem_compl.1 h2 (e ▸ h1)
  have hle : A.card ≤ n := by simpa using card_le_univ A
  rw [h, card_product, card_compl, Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hle]

theorem reE_top (n : ℕ) : (reE (⊤ : SimpleGraph (Fin n)) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rw [reE_eq_card_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
    Nat.cast_choose_two]

theorem reE_top_pos (hn : 2 ≤ n) : 0 < reE (⊤ : SimpleGraph (Fin n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (0 : ℝ) < reE (⊤ : SimpleGraph (Fin n)) := by
    rw [reE_top]
    have : (0 : ℝ) < n - 1 := by linarith
    positivity
  exact_mod_cast h

theorem bd_ratio_le_one (hn : 2 ≤ n) (A : Finset (Fin n)) :
    ((SetChain.bd (⊤ : SimpleGraph (Fin n)) A).card : ℝ) / reE (⊤ : SimpleGraph (Fin n)) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast reE_top_pos hn), reE_eq_card_edgeFinset]
  exact_mod_cast SetChain.card_bd_le _ A

/-- A uniformly random pair crosses a proper nonempty set with probability at least `2/n`. -/
theorem two_div_le_bd_ratio (hn : 2 ≤ n) {A : Finset (Fin n)} (hA : 1 ≤ A.card) (hAn : A.card < n) :
    2 / (n : ℝ) ≤ ((SetChain.bd (⊤ : SimpleGraph (Fin n)) A).card : ℝ) / reE (⊤ : SimpleGraph (Fin n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA
  have h2 : (A.card : ℝ) + 1 ≤ n := by exact_mod_cast hAn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  rw [card_bd_top, reE_top, div_le_div_iff₀ (by linarith) (by positivity)]
  have h3 : (n : ℝ) - 1 ≤ A.card * (n - A.card) := by nlinarith only [h1, h2]
  nlinarith only [h3, hn']

/-- A uniformly random pair crosses a set of `a` sites with probability at most `2a/n`. -/
theorem bd_ratio_le (hn : 2 ≤ n) {A : Finset (Fin n)} (hA : 1 ≤ A.card) :
    ((SetChain.bd (⊤ : SimpleGraph (Fin n)) A).card : ℝ) / reE (⊤ : SimpleGraph (Fin n)) ≤ 2 * A.card / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  rw [card_bd_top, reE_top, div_le_div_iff₀ (by positivity) (by linarith)]
  have h3 : (A.card : ℝ) * n * (n - A.card) ≤ A.card * n * (n - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- Relabelling the sites relabels the boundary. -/
theorem sum_bd_top_image (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (F : Fin n × Fin n → ℝ) :
    ∑ p ∈ SetChain.bd (⊤ : SimpleGraph (Fin n)) (A.image π), F p =
      ∑ p ∈ SetChain.bd (⊤ : SimpleGraph (Fin n)) A, F (π p.1, π p.2) := by
  have hm : ∀ x, π x ∈ A.image π ↔ x ∈ A := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, he⟩ := mem_image.1 h
      rwa [← π.injective he], fun h => mem_image_of_mem _ h⟩
  refine (Finset.sum_nbij' (fun p => (π p.1, π p.2)) (fun p => (π.symm p.1, π.symm p.2)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := SetChain.mem_bd.1 hp
    exact SetChain.mem_bd.2 ⟨(hm _).2 h1, fun h => h2 ((hm _).1 h), fun h => h3 (π.injective h)⟩
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := SetChain.mem_bd.1 hp
    refine SetChain.mem_bd.2 ⟨(hm _).1 ?_, fun h => h2 ?_, fun h => h3 (π.symm.injective h)⟩
    · rwa [π.apply_symm_apply]
    · have := (hm _).2 h
      rwa [π.apply_symm_apply] at this
  · intro p _
    simp
  · intro p _
    simp
  · intro p _
    rfl

end Boundary

/-! ## One gate -/

theorem add_one_pow_four_le {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : ((a : ℝ) + 1) ^ 4 ≤ 160 * (q : ℝ) ^ a := by
  have h2 : ∀ m : ℕ, (m + 1) ^ 4 ≤ 160 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rcases Nat.lt_or_ge m 5 with h | h
      · interval_cases m <;> norm_num
      · have h1 : (m + 1 + 1) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
          nlinarith only [Nat.zero_le j, Nat.zero_le (j ^ 2), Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 4)]
        calc (m + 1 + 1) ^ 4 ≤ 2 * (m + 1) ^ 4 := h1
          _ ≤ 2 * (160 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
          _ = 160 * 2 ^ (m + 1) := by ring
  have h3 : ((a : ℝ) + 1) ^ 4 ≤ 160 * (2 : ℝ) ^ a := by exact_mod_cast h2 a
  exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) a) (by norm_num))

variable {n q r r' k B : ℕ} {γ : ℝ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ
local notation "Kn" => (⊤ : SimpleGraph (Fin n))

/-- The source of one gate: the crossing probability `2a/n` times the coefficient at size `a` times the cost of a set of
`a + 1` sites is at most `matchCountC q γ · k² / n`. -/
theorem crossing_cost_le (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (hn : 1 ≤ n) (a : ℕ) :
    2 * (a : ℝ) / n * (stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) a *
      (locC q γ * k * ((a : ℝ) + 1) * ((a : ℝ) / 2))) ≤ matchCountC q γ * (k : ℝ) ^ 2 / n := by
  have hq1 : 1 ≤ q := by omega
  have hc := crossC_nonneg hq
  have hl := locC_nonneg hq1 γ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ : (0 : ℝ) < (q : ℝ) ^ a := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have h1 := mul_le_mul_of_nonneg_right (stepKappa_le_crossC (r := r) (r' := r') hq hrk a)
    (show 0 ≤ locC q γ * k * ((a : ℝ) + 1) * ((a : ℝ) / 2) by positivity)
  have h2 : ((a : ℝ) + 1) / (q : ℝ) ^ a * (((a : ℝ) + 1) * a * a) ≤ 160 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ]
    refine le_trans ?_ (add_one_pow_four_le hq a)
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h3 : (a : ℝ) * a ≤ (a + 1) * (a + 1) := by nlinarith only [ha]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ ((a : ℝ) + 1) * ((a : ℝ) + 1) by positivity)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ crossC q * locC q γ * (k : ℝ) ^ 2 / n by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (a : ℝ) / n by positivity)).trans ?_
  have e1 : 2 * (a : ℝ) / n * (crossC q * k * (((a : ℝ) + 1) / (q : ℝ) ^ a) *
      (locC q γ * k * ((a : ℝ) + 1) * ((a : ℝ) / 2))) =
      crossC q * locC q γ * (k : ℝ) ^ 2 / n * (((a : ℝ) + 1) / (q : ℝ) ^ a * (((a : ℝ) + 1) * a * a)) := by
    field_simp
  have e2 : matchCountC q γ * (k : ℝ) ^ 2 / n = crossC q * locC q γ * (k : ℝ) ^ 2 / n * 160 := by
    unfold matchCountC
    ring
  rw [e1, e2]
  exact h5

/-- **One gate on a uniformly random pair, averaged over the sets of a given size.** -/
theorem symAvg_bellHq_avgGate_le (hq : 2 ≤ q) (hrk : (r + 1) + (r' + 1) ≤ k) (hn : 2 ≤ n) {ρ : LatM} (hρ : ρ.PosDef)
    {A : Finset (Fin n)} (hA : 1 ≤ A.card) :
    symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S
        (avgGateCEw (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) ρ)) ≤
      (1 - ((SetChain.bd (⊤ : SimpleGraph (Fin n)) A).card : ℝ) / reE (⊤ : SimpleGraph (Fin n))) *
          symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ) +
        stepLam q (1 / 8) / (2 * (reE (⊤ : SimpleGraph (Fin n)) : ℝ)) *
          ∑ p ∈ SetChain.bd (⊤ : SimpleGraph (Fin n)) A,
            (symAvg (A.erase p.1) (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ) +
              symAvg (insert p.2 A) (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ)) +
        stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) A.card / (reE (⊤ : SimpleGraph (Fin n)) : ℝ) *
          ∑ p ∈ SetChain.bd (⊤ : SimpleGraph (Fin n)) A,
            symAvg (insert p.2 A) (fun S => Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ)) := by
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hmR : (2 : ℝ) ^ (96 + 1) ≤ 1 + sdR := by unfold sdR; norm_num
  have hδ : 12 / ((96 : ℕ) : ℝ) ≤ 1 / 8 := by norm_num
  have ht : (0 : ℝ) < 1 / 65 := by norm_num
  have hK : bellK0 r r' ≤ k := by
    unfold bellK0
    exact_mod_cast hrk
  have hlog := log_nonneg_of_two_le hq
  have hB0 : 16 * bellK0 r r' * Real.log q ≤ 1 / 8 * sdB0 q k := by
    unfold sdB0
    nlinarith
  have hB := sdB0_nonneg hq k
  set β := stepBeta (sdB0 q k) 36 with hβdef
  have hpt : ∀ π : Equiv.Perm (Fin n),
      bellHq α sdR β (A.image π) (avgGateCEw (r + 1) (r' + 1) α (reW Kn) ρ) ≤
        (1 - ((SetChain.bd Kn A).card : ℝ) / reE Kn) * bellHq α sdR β (A.image π) ρ +
        stepLam q (1 / 8) / (2 * (reE Kn : ℝ)) * ∑ p ∈ SetChain.bd Kn A,
          (bellHq α sdR β ((A.erase p.1).image π) ρ + bellHq α sdR β ((insert p.2 A).image π) ρ) +
        stepKappa q r r' sdR (1 / 65) β A.card / (reE Kn : ℝ) * ∑ p ∈ SetChain.bd Kn A,
          Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α ((insert p.2 A).image π) ρ) := by
    intro π
    have hcard : (A.image π).card = A.card := card_image_of_injective _ π.injective
    obtain ⟨hM, hP⟩ := stepBeta_cond (r := r) (r' := r') (δ := 1 / 8) (t := 1 / 65) (N := 36) hq (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hB0 (show 1 ≤ (A.image π).card by rw [hcard]; exact hA)
    have h := bellHq_avgGateCEw_le (α := α) (r := r) (r' := r') (m := 96) hq hR (by norm_num) hmR ht hδ
      (β := β) (A := A.image π) (stepBeta_nonneg hB (by norm_num) _) hM hP Kn (reE_top_pos hn) hρ
    have hbd : ((SetChain.bd Kn (A.image π)).card : ℝ) = (SetChain.bd Kn A).card := by
      rw [card_bd_top, card_bd_top, hcard]
    rw [hbd, hcard, sum_bd_top_image, sum_bd_top_image] at h
    simp only [← image_erase π.injective, ← image_insert] at h
    exact h
  refine (relabAvg_mono hpt).trans (le_of_eq ?_)
  unfold symAvg
  simp only [relabAvg_add, relabAvg_const_mul, relabAvg_sum]

/-- **The count for one gate.** If `H_B(ρ)`, averaged over the sets of the size of `B`, is at most `b + M` for all sets
`B` of at most `L` sites, then the same average of `H_A(Φρ)` is at most
`b + (1 − 2 (1 − λ)/n) M + (matchCountC k² / n) avg_{|E| = 2} D(ρ‖F_E ρ)` for `1 ≤ |A| < L`. -/
theorem count_step (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k) (hn : 2 ≤ n)
    {ρ : LatM} (hρ : ρ.PosDef) {L : ℕ} (hLn : L ≤ n) {E : Finset (Fin n)} (hE : E.card = 2) {b M : ℝ} (hb : 0 ≤ b)
    (hM : 0 ≤ M)
    (h : ∀ S : Finset (Fin n), S.card ≤ L →
      symAvg S (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ) ≤ b + M)
    {A : Finset (Fin n)} (hA : 1 ≤ A.card) (hAL : A.card < L) :
    symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S
        (avgGateCEw (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) ρ)) ≤
      b + ((1 - 2 * (1 - stepLam q (1 / 8)) / n) * M + matchCountC q γ * (k : ℝ) ^ 2 / n *
        symAvg E (fun S => Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ))) := by
  have hq1 : 1 ≤ q := by omega
  have h1 := symAvg_bellHq_avgGate_le (α := α) hq hrk hn hρ hA
  have hlam0 := stepLam_eighth_pos hq
  have hlam9 := stepLam_eighth_le hq
  have hE0 : (0 : ℝ) < reE (⊤ : SimpleGraph (Fin n)) := by exact_mod_cast reE_top_pos hn
  set lam := stepLam q (1 / 8) with hlam
  set κ := stepKappa q r r' sdR (1 / 65) (stepBeta (sdB0 q k) 36) A.card with hκ
  have hκ0 : 0 ≤ κ := stepKappa_nonneg' hq k A.card
  set bdA := SetChain.bd (⊤ : SimpleGraph (Fin n)) A with hbdA
  set c : ℝ := (bdA.card : ℝ) / reE (⊤ : SimpleGraph (Fin n)) with hc
  have hc1 : c ≤ 1 := bd_ratio_le_one hn A
  have hc2 : 2 / (n : ℝ) ≤ c := two_div_le_bd_ratio hn hA (hAL.trans_le hLn)
  have hc3 : c ≤ 2 * A.card / n := bd_ratio_le hn hA
  have hc0 : 0 ≤ c := by positivity
  set X := symAvg E (fun S => Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ)) with hX
  have hX0 : 0 ≤ X := relabAvg_nonneg fun π => Drel_latIndepCE_nonneg _ hρ
  have t1 : (1 - c) * symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ) ≤ (1 - c) * (b + M) :=
    mul_le_mul_of_nonneg_left (h A hAL.le) (by linarith)
  have t2 : lam / (2 * (reE (⊤ : SimpleGraph (Fin n)) : ℝ)) * ∑ p ∈ bdA,
      (symAvg (A.erase p.1) (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ) +
        symAvg (insert p.2 A) (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ)) ≤ lam * c * (b + M) := by
    have h2 : ∑ p ∈ bdA, (symAvg (A.erase p.1) (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ) +
        symAvg (insert p.2 A) (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S ρ)) ≤
        bdA.card * (2 * (b + M)) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p _ => ?_
      have h3 := h (A.erase p.1) ((card_le_card (erase_subset _ _)).trans hAL.le)
      have h4 := h (insert p.2 A) ((card_insert_le _ _).trans hAL)
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [hc]
    field_simp
  have t3 : κ / (reE (⊤ : SimpleGraph (Fin n)) : ℝ) * ∑ p ∈ bdA,
      symAvg (insert p.2 A) (fun S => Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ)) ≤
      matchCountC q γ * (k : ℝ) ^ 2 / n * X := by
    have h2 : ∑ p ∈ bdA, symAvg (insert p.2 A) (fun S => Rqc.Drel ρ (latIndepCE (r + 1) (r' + 1) α S ρ)) ≤
        bdA.card * (locC q γ * k * ((A.card : ℝ) + 1) * ((A.card : ℝ) / 2) * X) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      have hcard : (insert p.2 A).card = A.card + 1 := card_insert_of_notMem (SetChain.mem_bd.1 hp).2.1
      have h3 := symAvg_Drel_latIndepCE_le (p := r + 1) (p' := r' + 1) hq1 hγ hgap (by omega) (by omega) hrk hρ
        (U := insert p.2 A) (E := E) (by omega) hE
      rw [hcard] at h3
      push_cast at h3
      rwa [add_sub_cancel_right] at h3
    set W := locC q γ * k * ((A.card : ℝ) + 1) * ((A.card : ℝ) / 2) with hW
    have hW0 : 0 ≤ W := by
      have := locC_nonneg hq1 γ
      positivity
    have h4 : κ / (reE (⊤ : SimpleGraph (Fin n)) : ℝ) * (bdA.card * (W * X)) = c * (κ * W) * X := by
      rw [hc]
      ring
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ hX0
    exact (mul_le_mul_of_nonneg_right hc3 (mul_nonneg hκ0 hW0)).trans (crossing_cost_le hq hrk (by omega) A.card)
  have t4 : (1 - lam) * (2 / n) * M ≤ (1 - lam) * c * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 (by linarith)) hM
  have t5 : 0 ≤ (1 - lam) * c * b := mul_nonneg (mul_nonneg (by linarith) hc0) hb
  have e : 2 * (1 - lam) / (n : ℝ) = (1 - lam) * (2 / n) := by ring
  rw [e]
  linarith

/-! ## Along the gates -/

/-- The bound of the averaged pair defect after `s` gates, without the terminal term: `pairCount 0 = b` and
`pairCount (s + 1) = (1 − 2 (1 − λ)/n) pairCount s + (matchCountC k² / n) X s`. -/
def pairCount (n q k : ℕ) (γ b : ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => b
  | s + 1 => (1 - 2 * (1 - stepLam q (1 / 8)) / n) * pairCount n q k γ b X s +
      matchCountC q γ * (k : ℝ) ^ 2 / n * X s

theorem pairCount_nonneg (hq : 2 ≤ q) (hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) {X : ℕ → ℝ} (hX : ∀ s, 0 ≤ X s) (s : ℕ) :
    0 ≤ pairCount n q k γ b X s := by
  have hlam0 := stepLam_eighth_pos hq
  have hC := matchCountC_nonneg hq γ
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 ≤ 1 - 2 * (1 - stepLam q (1 / 8)) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  induction s with
  | zero => exact hb
  | succ s ih => exact add_nonneg (mul_nonneg h1 ih) (mul_nonneg (by positivity) (hX s))

/-- **The count along the gates.** Under a cap on the Bell weights of all `ρ_s = Φ^s ρ` on sets of at most `L` sites,
the averaged pair defect of every set of at most `L` sites is at most `b_L + pairCount .. s`. -/
theorem pairCount_bound (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k) (hn : 2 ≤ n)
    {ρ : LatM} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) {L : ℕ} (hLn : L ≤ n)
    (hcap : ∀ (s : ℕ) (S : Finset (Fin n)), S.card ≤ L →
      (bellK α S * annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) s ρ).trace.re ≤ 3 * bellU q S)
    {E : Finset (Fin n)} (hE : E.card = 2) (s : ℕ) :
    ∀ A : Finset (Fin n), A.card ≤ L →
      symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S
          (annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) s ρ)) ≤
        sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + pairCount n q k γ (sdB q k r r') (fun t =>
          symAvg E fun S => Rqc.Drel (annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) t ρ)
            (latIndepCE (r + 1) (r' + 1) α S
              (annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) t ρ))) s := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hB0 := sdB0_nonneg hq k
  have hb := sdB_nonneg hq k r r'
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := sum_reW (reE_top_pos hn)
  set σ : ℕ → LatM := fun t => annChanW (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) t ρ with hσ
  have hpd : ∀ t, (σ t).PosDef := fun t => posDef_annChanW _ _ α _ (reW_nonneg _) hw1 t hρ
  have htr' : ∀ t, (σ t).trace.re = 1 := fun t => by
    simp only [hσ]
    rw [trace_annChanW _ _ α _ hw1]
    exact htr
  set X : ℕ → ℝ := fun t => symAvg E fun S => Rqc.Drel (σ t) (latIndepCE (r + 1) (r' + 1) α S (σ t)) with hX
  have hX0 : ∀ t, 0 ≤ X t := fun t => relabAvg_nonneg fun π => Drel_latIndepCE_nonneg _ (hpd t)
  have hM0 := fun t => pairCount_nonneg (k := k) (γ := γ) hq hn hb hX0 t
  set bL : ℝ := sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L with hbL
  have hbL0 : 0 ≤ bL := div_nonneg (mul_nonneg hb (by positivity)) (by positivity)
  -- the sets for which nothing has to be counted
  have hempty : ∀ (t : ℕ) (A : Finset (Fin n)), A.card = 0 →
      symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (σ t)) ≤
        bL + pairCount n q k γ (sdB q k r r') X t := by
    intro t A hA
    rw [card_eq_zero.1 hA]
    have h0 : symAvg ∅ (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (σ t)) = 0 := by
      unfold symAvg
      simp only [image_empty]
      rw [relabAvg_const, bellHq_empty hq1 hR _ (hpd t)]
    rw [h0]
    exact add_nonneg hbL0 (hM0 t)
  have htop : ∀ (t : ℕ) (A : Finset (Fin n)), A.card = L →
      symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (σ t)) ≤
        bL + pairCount n q k γ (sdB q k r r') X t := by
    intro t A hA
    have h : symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (σ t)) ≤ bL := by
      refine (relabAvg_mono (G := fun _ => bL) fun π => ?_).trans_eq (relabAvg_const bL)
      have hcard : (A.image π).card = L := by rw [card_image_of_injective _ π.injective, hA]
      exact bellHq_cap_le_top hq hR hB0 (by norm_num) _ hcard (hpd t) (htr' t) (hcap t _ hcard.le)
    exact h.trans (le_add_of_nonneg_right (hM0 t))
  induction s with
  | zero =>
    intro A hA
    have h : symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (σ 0)) ≤ sdB q k r r' := by
      refine (relabAvg_mono (G := fun _ => sdB q k r r') fun π => ?_).trans_eq (relabAvg_const _)
      have hcard : (A.image π).card ≤ L := by rw [card_image_of_injective _ π.injective]; exact hA
      exact bellHq_cap_le_const hq hR hB0 (by norm_num) _ (hpd 0) (htr' 0) (hcap 0 _ hcard)
    exact h.trans (le_add_of_nonneg_left hbL0)
  | succ s ih =>
    intro A hA
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · exact hempty (s + 1) A h0
    rcases hA.eq_or_lt with hAL | hAL
    · exact htop (s + 1) A hAL
    have h := count_step (α := α) hq hγ hgap hrk hn (hpd s) hLn hE hbL0 (hM0 s) ih h0 hAL
    have e : σ (s + 1) = avgGateCEw (r + 1) (r' + 1) α (reW (⊤ : SimpleGraph (Fin n))) (σ s) :=
      annChanW_succ _ _ α _ s ρ
    change symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S (σ (s + 1))) ≤ _
    rw [e]
    exact h

/-! ## The part of the static quantity that is not controlled by the gates -/

/-- `staticZ ≤ (lem7C / q^{3B}) (n / B) avg_{|A| = 3B} H_A`. -/
theorem staticZ_le_symAvg (hq : 2 ≤ q) (k : ℕ) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (3 * B)) {τ : LatM} (hτ : τ.PosDef)
    (hτ1 : τ.trace.re = 1) {A : Finset (Fin n)} (hA : A.card = 3 * B) :
    staticZ (r + 1) (r' + 1) α B τ ≤ lem7C q r r' (3 * B) / (q : ℝ) ^ (3 * B) *
      ((n : ℝ) / B * symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S τ)) := by
  have hq1 : 1 ≤ q := by omega
  have hR : (0 : ℝ) ≤ sdR := by linarith [one_le_sdR]
  have hQ : (0 : ℝ) < (q : ℝ) ^ A.card := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
  have h7C := lem7C_nonneg hq1 r r' A.card
  have h : symAvg A (fun S => Rqc.Drel (regionCE (r + 1) (r' + 1) α S τ) (latIndepCE (r + 1) (r' + 1) α S τ)) ≤
      lem7C q r r' A.card / (q : ℝ) ^ A.card *
        symAvg A (fun S => bellHq α sdR (stepBeta (sdB0 q k) 36) S τ) := by
    unfold symAvg
    rw [← relabAvg_const_mul]
    refine relabAvg_mono fun π => ?_
    have hcard : (A.image π).card = A.card := card_image_of_injective _ π.injective
    have hE := isCondExp_regionCE (q := q) (r + 1) (r' + 1) α (A.image π)
    have hchain := hE.Drel_chain' τ (latIndepCE (r + 1) (r' + 1) α (A.image π) τ)
    rw [regionCE_latIndepCE] at hchain
    have hnn : 0 ≤ Rqc.Drel τ (regionCE (r + 1) (r' + 1) α (A.image π) τ) := hE.Drel_nonneg_of_posDef hτ
    have h7 := Drel_latIndepCE_le_regionCE_add_bellH hq1 (A := A.image π) (by rw [hcard, hA]; exact hd) one_le_sdR hτ
      hτ1
    have hc : 24 * (r + 1) * (r' + 1) *
        (10 + 52 / 5 * Real.log (((q : ℝ) ^ (A.image π).card) ^ (2 * ((r + 1) + (r' + 1))))) =
        lem7C q r r' A.card := by
      rw [hcard]
      unfold lem7C bellK0
      rw [← pow_mul, Real.log_pow]
      push_cast
      ring
    rw [hc] at h7
    have hH : bellH α sdR (A.image π) τ ≤
        1 / (q : ℝ) ^ A.card * bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ := by
      rw [bellHq_eq, hcard, ← mul_assoc, one_div_mul_cancel hQ.ne', one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (stepBeta_nonneg (sdB0_nonneg hq k) (by norm_num) _)
        (bellG_nonneg hq1 _ _))
    have h8 := mul_le_mul_of_nonneg_left hH h7C
    have e : lem7C q r r' A.card / (q : ℝ) ^ A.card * bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ =
        lem7C q r r' A.card * (1 / (q : ℝ) ^ A.card * bellHq α sdR (stepBeta (sdB0 q k) 36) (A.image π) τ) := by
      ring
    rw [e]
    linarith
  unfold staticZ
  rw [← hA, setAvg_eq_symAvg]
  refine (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ n / B by positivity)).trans (le_of_eq ?_)
  ring

/-! ## The weighted sums of the count -/

/-- If `g ≥ 0`, `M 0 ≤ b`, `M (s + 1) ≤ g M s + c X s` and `ω g ≤ 1 − d`, then
`Σ_{t ≤ T} ω^t M t ≤ (b + ω c Σ_{t < T} ω^t X t) / d`. -/
theorem sum_pow_rec_le {M X : ℕ → ℝ} {g c b ω d : ℝ} (hM : ∀ s, 0 ≤ M s) (hM0 : M 0 ≤ b)
    (hstep : ∀ s, M (s + 1) ≤ g * M s + c * X s) (hω : 0 ≤ ω) (hg0 : 0 ≤ g) (hd : 0 < d)
    (hg : ω * g ≤ 1 - d) (T : ℕ) :
    ∑ t ∈ range (T + 1), ω ^ t * M t ≤ (b + ω * c * ∑ t ∈ range T, ω ^ t * X t) / d := by
  set W := ∑ t ∈ range T, ω ^ t * M t with hW
  have hW0 : 0 ≤ W := sum_nonneg fun t _ => mul_nonneg (pow_nonneg hω t) (hM t)
  have h1 : ∑ t ∈ range (T + 1), ω ^ t * M t ≤ b + (ω * g * W + ω * c * ∑ t ∈ range T, ω ^ t * X t) := by
    rw [sum_range_succ', pow_zero, one_mul, add_comm]
    refine add_le_add hM0 ?_
    rw [hW, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (hstep t) (pow_nonneg hω (t + 1))
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]
    ring
  have h2 : W ≤ ∑ t ∈ range (T + 1), ω ^ t * M t := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hω T) (hM T))
  have hωg := mul_nonneg hω hg0
  have h3 := mul_le_mul_of_nonneg_left h2 hωg
  have h4 := mul_le_mul_of_nonneg_right hg (hW0.trans h2)
  rw [le_div_iff₀ hd]
  linarith

end StrongKDesign

end
