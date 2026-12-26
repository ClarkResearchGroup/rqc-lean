import Designs.Strong.Additive.SecondMoments.Architectures
import Misc.Designs.Sharpenings.RandomEdgeProfile
import Misc.Designs.Sharpenings.PairsStarStatement
import Misc.Designs.StrongDesign.RandomEdge.AnnealedLyap

/-!
# Random pairs, the star, and queries in the same direction

Proofs of `Misc/Designs/Sharpenings/PairsStarStatement.lean`.

Queries in the same direction: the advantage is at most the expected number of classes minus one in the merge/move
process on partitions of the sites (`advantage_same_le`). The induction is run directly on the gates, with a function
`F` of the number of classes `k`: `(k − 1)(2n − 3)/(2n − 1 − k)` for random pairs, `k − 1` for the star and
`k(k − 1)/2` for a general law.

Mixed queries: the profile supermartingale with the qubit parameters for every `q`, and
`∑ a_s ≤ (1/3) ∑ x_s + (2/3) ∑ x_s²` for `x_s = c/φ(s)`, where `∑ x_s²` is bounded.

## Main results

* `twoDesignAllToAllHalf`, `twoDesignStarHalf`, `twoDesignSameSharp`.
-/

open Finset Real

noncomputable section

namespace StrongDesign

open RandomSchedule StrongKDesign Boundary BlockEquilibration

namespace PairsStar

variable {n q : ℕ}

/-! ## The class process under i.i.d. edges -/

open Classical in
/-- Weight of the edges joining different classes of `t`. -/
def crossW (w : Edge n → ℝ) (t : Setoid (Fin n)) : ℝ := ∑ e, if t e.1.1 e.1.2 then 0 else w e

/-- One drift inequality for `F(number of classes)` gives geometric decay of `sameVal`. -/
theorem sum_sameVal_le (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1) {th r : ℝ}
    (hth0 : 0 ≤ th) (hth : th ≤ 8 / 9) (hr1 : r ≤ 1) (F : ℕ → ℝ)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → F a ≤ F b) (hF1 : F 1 = 0)
    (hFk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) - 1 ≤ F k)
    (hdrift : ∀ t : Setoid (Fin n), 2 ≤ numClasses t →
      r * F (numClasses t) ≤ crossW w t * (F (numClasses t) - F (numClasses t - 1)))
    (T : ℕ) (t : Setoid (Fin n)) :
    ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (List.ofFn S) t ≤ F (numClasses t) * (1 - r / 9) ^ T := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle : ∀ s : Setoid (Fin n), numClasses s ≤ n := fun s =>
    (numClasses_anti (bot_le : ⊥ ≤ s)).trans_eq (by rw [numClasses_bot, Fintype.card_fin])
  have hF0 : ∀ s : Setoid (Fin n), 0 ≤ F (numClasses s) := fun s => by
    rw [← hF1]
    exact hmono 1 _ le_rfl (numClasses_pos s) (hle s)
  have hb : 0 ≤ 1 - r / 9 := by linarith only [hr1]
  induction T generalizing t with
  | zero =>
    simpa [schedWeight, sameVal] using hFk _ (numClasses_pos t) (hle t)
  | succ T ih =>
    have peel : ∑ S : Fin (T + 1) → Edge n, schedWeight w S * sameVal th (List.ofFn S) t =
        ∑ e : Edge n, w e * ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (e :: List.ofFn S) t := by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (T + 1) => Edge n), Fintype.sum_prod_type]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun S _ => ?_
      simp [schedWeight, Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]
    have split : ∀ e : Edge n, ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (e :: List.ofFn S) t =
        (1 - th) * (∑ S : Fin T → Edge n, schedWeight w S * sameVal th (List.ofFn S) (t ⊔ pairS e.1.1 e.1.2)) +
        th / 2 * (∑ S : Fin T → Edge n, schedWeight w S * sameVal th (List.ofFn S) (moveS t e.1.1 e.1.2)) +
        th / 2 * (∑ S : Fin T → Edge n, schedWeight w S * sameVal th (List.ofFn S) (moveS t e.1.2 e.1.1)) := by
      intro e
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      simp only [sameVal]
      ring
    set K := numClasses t with hK
    have step : ∀ e : Edge n, ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (e :: List.ofFn S) t ≤
        (F K - (if t e.1.1 e.1.2 then 0 else (1 / 9) * (F K - F (K - 1)))) * (1 - r / 9) ^ T := by
      intro e
      have hp : 0 ≤ (1 - r / 9) ^ T := pow_nonneg hb T
      rw [split]
      have m1 := ih (moveS t e.1.1 e.1.2)
      have m2 := ih (moveS t e.1.2 e.1.1)
      have m0 := ih (t ⊔ pairS e.1.1 e.1.2)
      have mono : ∀ s : Setoid (Fin n), numClasses s ≤ K → F (numClasses s) ≤ F K := fun s hs =>
        hmono _ _ (numClasses_pos s) hs (hle t)
      have k1 := mul_le_mul_of_nonneg_right (mono _ (numClasses_moveS_le t e.1.1 e.1.2)) hp
      have k2 := mul_le_mul_of_nonneg_right (mono _ (numClasses_moveS_le t e.1.2 e.1.1)) hp
      have b1 := mul_le_mul_of_nonneg_left (m1.trans k1) (by positivity : 0 ≤ th / 2)
      have b2 := mul_le_mul_of_nonneg_left (m2.trans k2) (by positivity : 0 ≤ th / 2)
      have h1th : 0 ≤ 1 - th := by linarith only [hth]
      by_cases h : t e.1.1 e.1.2
      · rw [ite_eq_left h, sub_zero]
        rw [sup_pairS_eq_self h] at m0 ⊢
        have b0 := mul_le_mul_of_nonneg_left m0 h1th
        linear_combination b0 + b1 + b2
      · rw [ite_eq_right h]
        have hm := numClasses_sup_pairS_of_not_rel h
        have e1 : numClasses (t ⊔ pairS e.1.1 e.1.2) = K - 1 := by omega
        rw [e1] at m0
        have b0 := mul_le_mul_of_nonneg_left m0 h1th
        have hd : 0 ≤ F K - F (K - 1) := by
          have := numClasses_pos (t ⊔ pairS e.1.1 e.1.2)
          exact sub_nonneg.2 (hmono _ _ (by omega) (by omega) (hle t))
        have key : 0 ≤ (1 - th - 1 / 9) * ((F K - F (K - 1)) * (1 - r / 9) ^ T) :=
          mul_nonneg (by linarith only [hth]) (mul_nonneg hd hp)
        linear_combination b0 + b1 + b2 + key
    have total : ∑ e : Edge n, w e * (F K - (if t e.1.1 e.1.2 then 0 else (1 / 9) * (F K - F (K - 1)))) =
        F K - 1 / 9 * (crossW w t * (F K - F (K - 1))) := by
      have e1 : ∀ e : Edge n, w e * (F K - (if t e.1.1 e.1.2 then 0 else (1 / 9) * (F K - F (K - 1)))) =
          w e * F K - 1 / 9 * ((if t e.1.1 e.1.2 then 0 else w e) * (F K - F (K - 1))) := fun e => by
        split_ifs <;> ring
      simp_rw [e1]
      rw [sum_sub_distrib, ← sum_mul, h1, one_mul, ← mul_sum, ← sum_mul]
      rfl
    have drift : r * F K ≤ crossW w t * (F K - F (K - 1)) := by
      rcases (numClasses_pos t).eq_or_lt with h | h
      · have hK1 : K = 1 := by omega
        have hc : crossW w t = 0 := sum_eq_zero fun e _ =>
          ite_eq_left (subsingleton_of_numClasses_eq_one h.symm _ _)
        rw [hc, hK1, hF1, mul_zero, zero_mul]
      · exact hdrift t h
    rw [peel]
    calc ∑ e : Edge n, w e * ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (e :: List.ofFn S) t
        ≤ ∑ e : Edge n, w e * ((F K - (if t e.1.1 e.1.2 then 0 else (1 / 9) * (F K - F (K - 1)))) *
            (1 - r / 9) ^ T) := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (step e) (h0 e)
      _ = (F K - 1 / 9 * (crossW w t * (F K - F (K - 1)))) * (1 - r / 9) ^ T := by
          rw [sum_congr rfl fun e _ => (mul_assoc (w e) _ _).symm, ← sum_mul, total]
      _ ≤ (F K * (1 - r / 9)) * (1 - r / 9) ^ T :=
          mul_le_mul_of_nonneg_right (by linarith only [drift]) (pow_nonneg hb T)
      _ = F K * (1 - r / 9) ^ (T + 1) := by ring

/-- Reversing every schedule does not change a mean over i.i.d. edges. -/
theorem sum_schedWeight_reverse (w : Edge n → ℝ) (T : ℕ) (f : List (Edge n) → ℝ) :
    ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S).reverse =
      ∑ S : Fin T → Edge n, schedWeight w S * f (List.ofFn S) := by
  have hrev : ∀ S : Fin T → Edge n, (List.ofFn S).reverse = List.ofFn fun i => S i.rev := by
    intro S
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  refine Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Edge n))) _ _ fun S => ?_
  have e : (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Edge n))) S = fun i => S i.rev := by
    funext i
    simp [Equiv.arrowCongr]
  rw [e, hrev]
  congr 1
  unfold schedWeight
  exact (Equiv.prod_comp Fin.revPerm fun i => w (S i)).symm.trans (by simp [Fin.revPerm_apply])

/-- Queries in the same direction: `T` i.i.d. edges have advantage at most `ε` once `F n ≤ B` and
`log (B/ε) ≤ r T/9`, for a function `F` of the number of classes with drift rate `r`. -/
theorem same_of_drift [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) {w : Edge n → ℝ} (h0 : ∀ e, 0 ≤ w e)
    (h1 : ∑ e, w e = 1) {r B ε : ℝ} (hr1 : r ≤ 1) (F : ℕ → ℝ)
    (hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → F a ≤ F b) (hF1 : F 1 = 0)
    (hFk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) - 1 ≤ F k)
    (hdrift : ∀ t : Setoid (Fin n), 2 ≤ numClasses t →
      r * F (numClasses t) ≤ crossW w t * (F (numClasses t) - F (numClasses t - 1)))
    (hB : F n ≤ B) (hB0 : 0 < B) (hε : 0 < ε) (T : ℕ) (hT : log (B / ε) ≤ r / 9 * T)
    (Q₁ Q₂ : Query) (hQ : Q₁.forward = Q₂.forward) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  set th : ℝ := 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) with hth
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hth0 : 0 ≤ th := by positivity
  have hth1 : th ≤ 8 / 9 := by
    rw [hth, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.2 hq') (by linarith only [hq'] : (0 : ℝ) ≤ 2 * q - 1), hq']
  have h := (concat (List.replicate T (edgeBlock w h0 h1))).advantage_same_le hq hn Q₁ Q₂ hQ x
  rw [← annAdvantage_eq_concat w h0 h1, mean_concat_edgeBlock] at h
  have hrev : ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (lastSched Q₂ (List.ofFn S)) ⊥ =
      ∑ S : Fin T → Edge n, schedWeight w S * sameVal th (List.ofFn S) ⊥ := by
    cases Q₂
    · exact sum_schedWeight_reverse w T fun S => sameVal th S ⊥
    all_goals first
      | rfl
      | exact sum_schedWeight_reverse w T fun S => sameVal th S ⊥
  rw [hrev] at h
  have hsum := sum_sameVal_le hn h0 h1 hth0 hth1 hr1 F hmono hF1 hFk hdrift T ⊥
  rw [numClasses_bot, Fintype.card_fin] at hsum
  refine h.trans (hsum.trans ?_)
  have hb : 0 ≤ 1 - r / 9 := by linarith only [hr1]
  have hpow : (1 - r / 9) ^ T ≤ ε / B := by
    refine (pow_le_pow_left₀ hb (one_sub_le_exp_neg (r / 9)) T).trans ?_
    rw [← exp_nat_mul, ← le_log_iff_exp_le (by positivity)]
    have e : log (ε / B) = -log (B / ε) := by rw [← log_inv, inv_div]
    rw [e]
    linarith only [hT]
  calc F n * (1 - r / 9) ^ T ≤ B * (ε / B) := mul_le_mul hB hpow (pow_nonneg hb T) hB0.le
    _ = ε := by field_simp

/-! ## Crossing weights -/

theorem numClasses_eq_card (t : Setoid (Fin n)) [Fintype (Quotient t)] :
    numClasses t = Fintype.card (Quotient t) := Nat.card_eq_fintype_card

/-- The class `z` of `t`. -/
def fib (t : Setoid (Fin n)) [DecidableEq (Quotient t)] (z : Quotient t) : Finset (Fin n) :=
  univ.filter fun x => Quotient.mk t x = z

theorem mem_fib {t : Setoid (Fin n)} [DecidableEq (Quotient t)] {z : Quotient t} {x : Fin n} :
    x ∈ fib t z ↔ Quotient.mk t x = z := by simp [fib]

theorem fib_nonempty (t : Setoid (Fin n)) [DecidableEq (Quotient t)] (z : Quotient t) : (fib t z).Nonempty := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  exact ⟨x, mem_fib.2 rfl⟩

/-- Cuts of weight at least `c` give crossing weight at least `c K / 2`. -/
theorem crossW_ge_cut {w : Edge n → ℝ} {c : ℝ} (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A)
    (t : Setoid (Fin n)) (ht : 2 ≤ numClasses t) : c * numClasses t ≤ 2 * crossW w t := by
  classical
  have hcl : ∀ z : Quotient t, c ≤ cutW w (fib t z) := by
    intro z
    refine hcut _ fun h => h.elim (fib_nonempty t z).ne_empty fun hu => ?_
    have : Fintype.card (Quotient t) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      obtain ⟨y, rfl⟩ := Quotient.exists_rep b
      have hx : x ∈ fib t z := hu ▸ mem_univ x
      have hy : y ∈ fib t z := hu ▸ mem_univ y
      exact (mem_fib.1 hx).trans (mem_fib.1 hy).symm
    rw [numClasses_eq_card] at ht
    omega
  have hsum : ∑ z : Quotient t, cutW w (fib t z) = 2 * crossW w t := by
    unfold cutW crossW
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : t e.1.1 e.1.2
    · have hm : Quotient.mk t e.1.1 = Quotient.mk t e.1.2 := Quotient.sound h
      rw [ite_eq_left h, mul_zero]
      refine sum_eq_zero fun z _ => ite_eq_right ?_
      unfold IsConflict
      rw [mem_fib, mem_fib, hm]
      tauto
    · have hm : Quotient.mk t e.1.1 ≠ Quotient.mk t e.1.2 := fun k => h (Quotient.exact k)
      have hset : (univ.filter fun z : Quotient t => IsConflict (fib t z) e) =
          {Quotient.mk t e.1.1, Quotient.mk t e.1.2} := by
        ext z
        rw [mem_filter, mem_insert, mem_singleton]
        unfold IsConflict
        rw [mem_fib, mem_fib]
        constructor
        · rintro ⟨-, ⟨a, -⟩ | ⟨-, b⟩⟩
          exacts [Or.inl a.symm, Or.inr b.symm]
        · rintro (rfl | rfl)
          exacts [⟨mem_univ _, Or.inl ⟨rfl, hm.symm⟩⟩, ⟨mem_univ _, Or.inr ⟨hm, rfl⟩⟩]
      rw [← sum_filter, hset, Finset.sum_pair hm, ite_eq_right h, two_mul]
  have h := sum_le_sum (s := (univ : Finset (Quotient t))) fun z _ => hcl z
  rw [hsum, sum_const, card_univ, nsmul_eq_mul, ← numClasses_eq_card] at h
  linarith only [h]

/-- A sum over ordered edges of a function vanishing on the diagonal. -/
theorem sum_edge_eq (g : Fin n → Fin n → ℝ) (hg : ∀ x, g x x = 0) :
    ∑ e : Edge n, g e.1.1 e.1.2 = ∑ x, ∑ y, g x y := by
  rw [← Fintype.sum_prod_type' g]
  rw [← sum_subtype (p := fun a : Fin n × Fin n => a.1 ≠ a.2) (univ.filter fun a : Fin n × Fin n => a.1 ≠ a.2)
    (fun a => by simp) (fun a => g a.1 a.2)]
  refine sum_filter_of_ne fun a _ ha h => ha ?_
  rw [h, hg]

/-- Uniform pairs: crossing weight at least `(K − 1)(2n − K)/(n(n − 1))`. -/
theorem crossW_unifW_ge (hn : 2 ≤ n) (t : Setoid (Fin n)) :
    ((numClasses t : ℝ) - 1) * (2 * n - numClasses t) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ crossW (unifW n) t := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith only [hn']) (by linarith only [hn'])
  set K := numClasses t with hK
  have hKc : K = Fintype.card (Quotient t) := numClasses_eq_card t
  set s : Fin n → ℕ := fun x => (fib t (Quotient.mk t x)).card with hs
  have hfibsum : ∑ z : Quotient t, (fib t z).card = n := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := (univ : Finset (Quotient t)))
      (f := Quotient.mk t) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_fin] at h
    exact h.symm
  have hfib1 : ∀ z : Quotient t, 1 ≤ (fib t z).card := fun z => card_pos.2 (fib_nonempty t z)
  have hsM : ∀ x, s x + K ≤ n + 1 := by
    intro x
    have h1 := add_sum_erase univ (fun z => (fib t z).card) (mem_univ (Quotient.mk t x))
    have h2 := card_nsmul_le_sum (univ.erase (Quotient.mk t x)) (fun z => (fib t z).card) 1 fun z _ => hfib1 z
    rw [card_erase_of_mem (mem_univ _), card_univ, ← hKc, smul_eq_mul, mul_one] at h2
    have := numClasses_pos t
    simp only [hs]
    omega
  have hinv : ∑ x, ((s x : ℝ))⁻¹ = K := by
    rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n))) (t := (univ : Finset (Quotient t)))
      (g := Quotient.mk t) (fun _ _ => mem_univ _)]
    have h1 : ∀ z : Quotient t, ∑ x ∈ univ.filter (fun x => Quotient.mk t x = z), ((s x : ℝ))⁻¹ = 1 := by
      intro z
      have h2 : ∀ x ∈ fib t z, ((s x : ℝ))⁻¹ = (((fib t z).card : ℝ))⁻¹ := fun x hx => by
        simp only [hs, mem_fib.1 hx]
      change ∑ x ∈ fib t z, ((s x : ℝ))⁻¹ = 1
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast (card_pos.2 (fib_nonempty t z)).ne'
    rw [sum_congr rfl fun z _ => h1 z, sum_const, card_univ, ← hKc, nsmul_eq_mul, mul_one]
  have hsum : ∑ x, (s x : ℝ) ≤ n + ((n : ℝ) - K) * ((n : ℝ) - K + 1) := by
    have hx : ∀ x, (s x : ℝ) - 1 ≤ ((n : ℝ) - K + 1) * (1 - ((s x : ℝ))⁻¹) := by
      intro x
      have a : (1 : ℝ) ≤ s x := by exact_mod_cast hfib1 (Quotient.mk t x)
      have b : (s x : ℝ) ≤ (n : ℝ) - K + 1 := by
        have : ((s x : ℝ)) + K ≤ n + 1 := by exact_mod_cast hsM x
        linarith only [this]
      have hi : ((s x : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ a
      have e : (s x : ℝ) - 1 = s x * (1 - ((s x : ℝ))⁻¹) := by
        have : (s x : ℝ) ≠ 0 := by positivity
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right b (sub_nonneg.2 hi)
    have h := sum_le_sum (s := (univ : Finset (Fin n))) fun x _ => hx x
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, hinv] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linear_combination h
  have hcount : crossW (unifW n) t = (∑ x, ((n : ℝ) - s x)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h1 : crossW (unifW n) t =
        ∑ e : Edge n, (fun x y => if t x y then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) - 1))) e.1.1 e.1.2 := rfl
    rw [h1, sum_edge_eq (fun x y => if t x y then (0 : ℝ) else 1 / ((n : ℝ) * ((n : ℝ) - 1)))
      fun x => ite_eq_left (t.refl x), sum_div]
    refine sum_congr rfl fun x _ => ?_
    have h2 : (univ.filter fun y => ¬ t x y) = (fib t (Quotient.mk t x))ᶜ := by
      ext y
      rw [mem_filter, mem_compl, mem_fib]
      exact ⟨fun h k => h.2 (t.symm (Quotient.exact k)), fun h => ⟨mem_univ _, fun k =>
        h (Quotient.sound (t.symm k))⟩⟩
    have h3 : (s x) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    simp_rw [← ite_not (t x _)]
    rw [← sum_filter, sum_const, h2, card_compl, Fintype.card_fin, nsmul_eq_mul]
    change ((n - s x : ℕ) : ℝ) * _ = _
    rw [Nat.cast_sub h3, mul_one_div]
  rw [hcount]
  refine div_le_div_of_nonneg_right ?_ hD.le
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination hsum

/-- Star: crossing weight at least `(K − 1)/(n − 1)`. -/
theorem crossW_star_ge (hn : 2 ≤ n) (c : Fin n) (t : Setoid (Fin n)) :
    ((numClasses t : ℝ) - 1) / ((n : ℝ) - 1) ≤ crossW (reW (starGraph c)) t := by
  classical
  have : Nonempty (Fin n) := ⟨c⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have hE : (reE (starGraph c) : ℝ) = (n : ℝ) - 1 := by
    rw [reE_starGraph, Nat.cast_sub (by omega), Nat.cast_one]
  set X := univ.filter fun x => ¬ t c x with hX
  have hcard : numClasses t ≤ X.card + 1 := by
    have h : (univ.erase (Quotient.mk t c)) ⊆ X.image (Quotient.mk t) := by
      intro z hz
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      refine mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, fun k => ?_⟩, rfl⟩
      exact (mem_erase.1 hz).1 (Quotient.sound (t.symm k))
    have h2 := (card_le_card h).trans card_image_le
    rw [card_erase_of_mem (mem_univ _), card_univ, ← numClasses_eq_card] at h2
    omega
  let g : Fin n → Fin n → ℝ := fun x y =>
    (if x = c then (if t c y then 0 else 1 / (2 * ((n : ℝ) - 1))) else 0) +
      (if y = c then (if t c x then 0 else 1 / (2 * ((n : ℝ) - 1))) else 0)
  have hg : ∀ x, g x x = 0 := fun x => by
    simp only [g]
    by_cases h : x = c
    · subst h
      simp
    · simp [h]
  have heq : crossW (reW (starGraph c)) t = ∑ e : Edge n, g e.1.1 e.1.2 := by
    refine sum_congr rfl fun e _ => ?_
    have hne := e.2
    have hadj : (starGraph c).Adj e.1.1 e.1.2 ↔ e.1.1 = c ∨ e.1.2 = c := by
      simp [starGraph, hne]
    simp only [g, reW, hE]
    by_cases h1 : e.1.1 = c
    · have h2 : e.1.2 ≠ c := fun h => hne (h1.trans h.symm)
      rw [ite_eq_left (hadj.2 (Or.inl h1)), ite_eq_left h1, ite_eq_right h2, add_zero, h1]
    by_cases h2 : e.1.2 = c
    · have hsymm : t e.1.1 c ↔ t c e.1.1 := ⟨fun k => t.symm k, fun k => t.symm k⟩
      rw [ite_eq_left (hadj.2 (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add, h2]
      simp only [hsymm]
    · rw [ite_eq_right (fun h => (hadj.1 h).elim h1 h2), ite_eq_right h1, ite_eq_right h2, add_zero, ite_self]
  have hval : ∑ x, ∑ y, g x y = (X.card : ℝ) / ((n : ℝ) - 1) := by
    have hA : ∑ y, (if t c y then (0 : ℝ) else 1 / (2 * ((n : ℝ) - 1))) =
        (X.card : ℝ) * (1 / (2 * ((n : ℝ) - 1))) := by
      simp_rw [← ite_not (t c _)]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp only [g, sum_add_distrib]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [hA]
    field_simp
    ring
  rw [heq, sum_edge_eq g hg, hval]
  refine div_le_div_of_nonneg_right ?_ hn1.le
  have : (numClasses t : ℝ) ≤ X.card + 1 := by exact_mod_cast hcard
  linarith only [this]

/-! ## The annealed voter -/

/-- The annealed voter is bounded by `H(1)` with the qubit parameters, for every `q ≥ 2`. -/
theorem abar_le_profH {w : Edge n → ℝ} {φ : ℕ → ℝ} {c : ℝ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (hw : ∀ e, 0 ≤ w e) (hsum : ∑ e, w e = 1) (hc : 0 < c) (hφ : ∀ s, c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A) (T : ℕ) (y : Fin n) :
    abarFrom q w T {y} ≤ profH (1 / 4) c φ n 1 * (1 - c / 5) ^ T := by
  have hP := coefP_ge q hq
  have hρ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hρ : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  let F : Finset (Fin n) → ℝ := fun V => if Absorbed V then 0 else profH (1 / 4) c φ n V.card
  have hHpos : ∀ s, 0 < profH (1 / 4) c φ n s := fun s => profH_pos hρ0 hρ hc hφ n s
  have hFle : ∀ V, F V ≤ profH (1 / 4) c φ n V.card := fun V => by
    simp only [F]; split_ifs
    · exact (hHpos _).le
    · exact le_rfl
  have hFnon : ∀ V, ¬ Absorbed V → F V = profH (1 / 4) c φ n V.card := fun V hV => by simp [F, hV]
  have hF0 : ∀ V, Absorbed V → F V = 0 := fun V hV => by simp [F, hV]
  have hF : ∀ V, 0 ≤ F V := fun V => by
    simp only [F]; split_ifs
    · exact le_rfl
    · exact (hHpos _).le
  have hlyap : ∀ V, ¬ Absorbed V → ∑ D, annVoter q w V D * F D ≤ (1 - c / 5) * F V := by
    intro V hV
    obtain ⟨h1, h2⟩ := card_of_not_absorbed hV
    obtain ⟨m, hm⟩ : ∃ m, V.card = m + 1 := ⟨V.card - 1, by omega⟩
    have hle : ∑ D, annVoter q w V D * F D ≤ ∑ D, annVoter q w V D * profH (1 / 4) c φ n D.card :=
      sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hFle D) (annVoter_nonneg hw V D)
    refine hle.trans ?_
    have hcutV : φ (m + 1) ≤ cutW w V := by
      have := hcut V hV
      rwa [hm] at this
    have hstep := profH_step hρ0 hρ hc hφ (p := 4 / 5) (by norm_num) (N := n) (m := m) (by omega)
    rw [annVoter_apply_sum_card (q := q) hsum V (profH (1 / 4) c φ n), hFnon V hV, hm]
    rw [Nat.add_sub_cancel] at hstep ⊢
    have hmono : profH (1 / 4) c φ n (m + 1 + 1) ≤ profH (1 / 4) c φ n m := by
      have a : profH (1 / 4) c φ n (m + 1) = (1 + profSeq (1 / 4) c φ (m + 1)) * profH (1 / 4) c φ n (m + 1 + 1) :=
        profH_succ _ c φ (by omega)
      have b : profH (1 / 4) c φ n m = (1 + profSeq (1 / 4) c φ m) * profH (1 / 4) c φ n (m + 1) :=
        profH_succ _ c φ (by omega)
      have a1 := (profSeq_bounds hρ0 hρ hc hφ (m + 1)).1
      have a0 := (profSeq_bounds hρ0 hρ hc hφ m).1
      have l1 : profH (1 / 4) c φ n (m + 1 + 1) ≤ profH (1 / 4) c φ n (m + 1) := by
        rw [a]
        exact le_mul_of_one_le_left (hHpos _).le (by linarith only [a1])
      have l2 : profH (1 / 4) c φ n (m + 1) ≤ profH (1 / 4) c φ n m := by
        rw [b]
        exact le_mul_of_one_le_left (hHpos _).le (by linarith only [a0])
      exact l1.trans l2
    have hY := hHpos (m + 1)
    have hφpos : 0 < φ (m + 1) := hc.trans_le (hφ _)
    have hcancel : c / φ (m + 1) * φ (m + 1) = c := div_mul_cancel₀ _ hφpos.ne'
    have hcw : 0 ≤ cutW w V := hφpos.le.trans hcutV
    have hk : c ≤ cutW w V * (c / φ (m + 1)) := by
      calc c = φ (m + 1) * (c / φ (m + 1)) := by rw [mul_comm, hcancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcutV (div_pos hc hφpos).le
    have e : (1 / 2 - 1 / 4) * c / φ (m + 1) = c / φ (m + 1) / 4 := by ring
    rw [e] at hstep
    have hdrop : coefP q * profH (1 / 4) c φ n (m + 1 + 1) + (1 - coefP q) * profH (1 / 4) c φ n m -
        profH (1 / 4) c φ n (m + 1) ≤ -(c / φ (m + 1) / 5) * profH (1 / 4) c φ n (m + 1) := by
      have := mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hmono)
      linear_combination this + hstep
    have h3 := mul_le_mul_of_nonneg_left hdrop hcw
    have h4 := mul_le_mul_of_nonneg_right hk hY.le
    linear_combination h3 + (1 / 5 : ℝ) * h4
  have hmin : ∀ V, ¬ Absorbed V → (1 : ℝ) ≤ F V := fun V hV => by
    rw [hFnon V hV]
    exact one_le_profH hρ0 hρ hc hφ n _
  have hy := singleton_not_absorbed hn y
  have hmain := abarFrom_le_of_lyap hw hsum hF hF0 hlyap one_pos hmin T {y}
  rwa [hFnon _ hy, card_singleton, div_one] at hmain

/-- `∑_{1 ≤ s < N} a_s ≤ (1/3) ∑ x_s + (2/3) ∑ x_s²` with `x_s = c/φ(s)`, for the qubit parameters. -/
theorem profSeq_sum_sq_le {c : ℝ} {φ : ℕ → ℝ} (hc : 0 < c) (hφ : ∀ s, c ≤ φ s) (N : ℕ) :
    ∑ s ∈ Ico 1 N, profSeq (1 / 4) c φ s ≤
      1 / 3 * ∑ s ∈ Ico 1 N, c / φ s + 2 / 3 * ∑ s ∈ Ico 1 N, (c / φ s) ^ 2 := by
  have hρ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hρ : (1 : ℝ) / 4 < 1 / 2 := by norm_num
  set a := profSeq (1 / 4) c φ with ha
  set x : ℕ → ℝ := fun s => c / φ s with hx
  have hstep : ∀ m, a (m + 1) ^ 2 ≤ (a m ^ 2 + x (m + 1) ^ 2) / 2 ∧
      a (m + 1) ≤ a m / 4 + x (m + 1) / 4 + (a m ^ 2 + x (m + 1) ^ 2) / 4 := by
    intro m
    have b := profSeq_bounds hρ0 hρ hc hφ m
    have b' := (profSeq_bounds hρ0 hρ hc hφ (m + 1)).1
    obtain ⟨u0, u1⟩ := profU_bounds hρ0 hρ hc hφ b.1 b.2 (m + 1)
    have hu : (1 : ℝ) / 4 * a m + (1 / 2 - 1 / 4) * c / φ (m + 1) = a m / 4 + x (m + 1) / 4 := by
      simp only [hx]; ring
    have h2 := profSeq_succ_le hρ0 hρ hc hφ m
    have hsucc := profSeq_succ (1 / 4) c φ m
    rw [← ha] at u0 u1 h2 hsucc
    rw [hu] at u0 u1 h2 hsucc
    set u := a m / 4 + x (m + 1) / 4 with hudef
    have h1u : (0 : ℝ) < 1 - u := by linarith only [u1]
    have heq : a (m + 1) * (1 - u) = u := by rw [hsucc]; exact div_mul_cancel₀ u h1u.ne'
    have hsq := two_mul_le_add_sq (a m) (x (m + 1))
    constructor
    · have h3 := pow_le_pow_left₀ b' h2 2
      have e : (2 * u) ^ 2 = (a m + x (m + 1)) ^ 2 / 4 := by rw [hudef]; ring
      rw [e] at h3
      linear_combination h3 + (1 / 4 : ℝ) * hsq
    · have h3 := mul_le_mul_of_nonneg_left h2 u0
      have e : u * (2 * u) = (a m + x (m + 1)) ^ 2 / 8 := by rw [hudef]; ring
      rw [e] at h3
      have e2 : a (m + 1) = u + u * a (m + 1) := by linear_combination heq
      rw [e2]
      linear_combination h3 + (1 / 8 : ℝ) * hsq + hudef.le
  have hA : ∀ m, (∑ s ∈ range m, a (s + 1) ^ 2) + a m ^ 2 ≤ ∑ s ∈ range m, x (s + 1) ^ 2 := by
    intro m
    induction m with
    | zero => simp [ha, profSeq_zero]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ]
      linarith only [ih, (hstep m).1]
  have hB : ∀ m, 3 / 4 * (∑ s ∈ range m, a (s + 1)) + a m / 4 ≤ (∑ s ∈ range m, x (s + 1)) / 4 +
      ((∑ s ∈ range m, a (s + 1) ^ 2) - a m ^ 2 + ∑ s ∈ range m, x (s + 1) ^ 2) / 4 := by
    intro m
    induction m with
    | zero => simp [ha, profSeq_zero]
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
      linarith only [ih, (hstep m).2]
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range]
  simp_rw [add_comm 1]
  change ∑ s ∈ range (N - 1), a (s + 1) ≤
    1 / 3 * ∑ s ∈ range (N - 1), x (s + 1) + 2 / 3 * ∑ s ∈ range (N - 1), x (s + 1) ^ 2
  have h1 := hA (N - 1)
  have h2 := hB (N - 1)
  have h3 := (profSeq_bounds hρ0 hρ hc hφ (N - 1)).1
  rw [← ha] at h3
  have h4 := sq_nonneg (a (N - 1))
  linarith only [h1, h2, h3, h4]

/-- Mixed queries: advantage at most `ε` once `K + log (n/ε) ≤ c T/5`, where `K` bounds
`(1/3) ∑ c/φ + (2/3) ∑ (c/φ)²`. -/
theorem mixedHalf_le [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (w : Edge n → ℝ) (h0 : ∀ e, 0 ≤ w e) (h1 : ∑ e, w e = 1)
    (φ : ℕ → ℝ) {c ε K X Y : ℝ} (hc : 0 < c) (hφ : ∀ s, 1 ≤ s → s + 1 ≤ n → c ≤ φ s)
    (hcut : ∀ A : Finset (Fin n), ¬ Absorbed A → φ A.card ≤ cutW w A)
    (hX : ∑ s ∈ Ico 1 n, c / φ s ≤ X) (hY : ∑ s ∈ Ico 1 n, (c / φ s) ^ 2 ≤ Y) (hK : 1 / 3 * X + 2 / 3 * Y ≤ K)
    (hε : 0 < ε) (T : ℕ) (hT : K + log (n / ε) ≤ c / 5 * T)
    (Q₁ Q₂ : Query) (hQ : Q₁.forward ≠ Q₂.forward) {α : Type} [Fintype α] [DecidableEq α]
    (x : Experiment n q α) : annAdvantage (q := q) w T Q₁ Q₂ x ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcut' : ∀ A : Finset (Fin n), ¬ Absorbed A → c ≤ cutW w A := fun A hA => by
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    exact (hφ _ a1 a2).trans (hcut A hA)
  have y0 : Fin n := ⟨0, by omega⟩
  have hc1 : c ≤ 1 := (hcut' {y0} (not_absorbed_singleton hn y0)).trans (cutW_le_one h0 h1 _)
  set ψ : ℕ → ℝ := fun s => max (φ s) c with hψ
  have hψc : ∀ s, c ≤ ψ s := fun s => le_max_right _ _
  have hψeq : ∀ s ∈ Ico 1 n, ψ s = φ s := fun s hs => by
    obtain ⟨a1, a2⟩ := mem_Ico.1 hs
    exact max_eq_left (hφ s a1 a2)
  have hψcut : ∀ A : Finset (Fin n), ¬ Absorbed A → ψ A.card ≤ cutW w A := fun A hA => by
    obtain ⟨a1, a2⟩ := not_absorbed_card hA
    rw [hψeq _ (mem_Ico.2 ⟨a1, by omega⟩)]
    exact hcut A hA
  have hH : profH (1 / 4) c ψ n 1 ≤ exp K := by
    have hb := profSeq_bounds (ρ := 1 / 4) (c := c) (φ := ψ) (by norm_num) (by norm_num) hc hψc
    have h2 : profH (1 / 4) c ψ n 1 ≤ ∏ j ∈ Ico 1 n, exp (profSeq (1 / 4) c ψ j) := by
      unfold profH
      exact prod_le_prod₀ (fun j _ => by linarith only [(hb j).1])
        (fun j _ => by linarith only [add_one_le_exp (profSeq (1 / 4) c ψ j)])
    rw [← exp_sum] at h2
    refine h2.trans (exp_le_exp.2 ((profSeq_sum_sq_le hc hψc n).trans ?_))
    have e1 : ∑ s ∈ Ico 1 n, c / ψ s = ∑ s ∈ Ico 1 n, c / φ s := sum_congr rfl fun s hs => by rw [hψeq s hs]
    have e2 : ∑ s ∈ Ico 1 n, (c / ψ s) ^ 2 = ∑ s ∈ Ico 1 n, (c / φ s) ^ 2 :=
      sum_congr rfl fun s hs => by rw [hψeq s hs]
    rw [e1, e2]
    linarith only [hX, hY, hK]
  have hr : 0 ≤ 1 - c / 5 := by linarith only [hc1]
  refine (annAdvantage_le_sum_abar hq hn w h0 h1 T Q₁ Q₂ hQ α x).trans ?_
  calc ∑ y, abarFrom q w T {y} ≤ ∑ _y : Fin n, exp K * (1 - c / 5) ^ T :=
        sum_le_sum fun y _ => (abar_le_profH hq hn h0 h1 hc hψc hψcut T y).trans
          (mul_le_mul_of_nonneg_right hH (pow_nonneg hr T))
    _ = (n : ℝ) * (exp K * (1 - c / 5) ^ T) := by simp
    _ ≤ ε := profile_tail hn0 (by linarith only [hc1]) hε T hT

/-! ## Sums for the two profiles -/

theorem sum_inv_sq_le (m : ℕ) (hm : 1 ≤ m) : ∑ s ∈ Icc 1 m, (((s : ℝ)) ^ 2)⁻¹ ≤ 2 - (m : ℝ)⁻¹ := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h : ((((m + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - (((m + 1 : ℕ) : ℝ))⁻¹ := by
      have e : (m : ℝ)⁻¹ - (((m + 1 : ℕ) : ℝ))⁻¹ = ((m : ℝ) * (m + 1))⁻¹ := by
        push_cast
        field_simp
        ring
      rw [e]
      push_cast
      exact inv_anti₀ (by positivity) (by nlinarith only [hm'])
    linarith only [ih, h]

theorem harmonic_quarter (m : ℕ) (hm : 1 ≤ m) : ∑ s ∈ Icc 1 m, ((s : ℝ))⁻¹ ≤ ((m : ℝ) + 5) / 4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> norm_num [sum_Icc_succ_top]
    · rw [sum_Icc_succ_top (by omega)]
      have h' : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 1)
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h'
      push_cast at h2 ⊢
      linarith only [ih, h2]

/-- `∑ x_s² ≤ 5` for random pairs, `x_s = (n − 1)/(s (n − s))`. -/
theorem sum_sq_pairs (hn : 2 ≤ n) :
    ∑ s ∈ Ico 1 n, (2 / (n : ℝ) / (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1)))) ^ 2 ≤ 5 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  set r : ℝ := ((n : ℝ) - 1) / n with hr
  have hterm : ∀ s ∈ Ico 1 n, (2 / (n : ℝ) / (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1)))) ^ 2 =
      r ^ 2 * (((s : ℝ) ^ 2)⁻¹ + (((n : ℝ) - s) ^ 2)⁻¹ + 2 / n * ((s : ℝ)⁻¹ + ((n : ℝ) - s)⁻¹)) := by
    intro s hs
    obtain ⟨a, b⟩ := mem_Ico.1 hs
    have a' : (0 : ℝ) < s := by exact_mod_cast a
    have b' : (0 : ℝ) < (n : ℝ) - s := sub_pos.2 (by exact_mod_cast b)
    have a0 := a'.ne'
    have b0 := b'.ne'
    rw [hr]
    field_simp
    ring
  have refl : ∀ f : ℝ → ℝ, ∑ s ∈ Ico 1 n, f ((n : ℝ) - s) = ∑ s ∈ Ico 1 n, f s := by
    intro f
    refine sum_nbij' (fun s => n - s) (fun s => n - s) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [mem_Ico] at hs ⊢; omega
    · rw [mem_Ico] at hs ⊢; omega
    · rw [mem_Ico] at hs; omega
    · rw [mem_Ico] at hs; omega
    · rw [mem_Ico] at hs
      rw [Nat.cast_sub (by omega)]
  rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
    refl fun y => (y ^ 2)⁻¹, refl fun y => y⁻¹]
  have e : Ico 1 n = Icc 1 (n - 1) := by
    ext s
    rw [mem_Ico, mem_Icc]
    omega
  have hm : 1 ≤ n - 1 := by omega
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 := sum_inv_sq_le (n - 1) hm
  have h1 := harmonic_quarter (n - 1) hm
  rw [← e, hc] at h2 h1
  set A := ∑ s ∈ Ico 1 n, ((s : ℝ) ^ 2)⁻¹
  set H := ∑ s ∈ Ico 1 n, (s : ℝ)⁻¹
  have h3 : r ^ 2 * (A + A + 2 / n * (H + H)) ≤
      r ^ 2 * (2 * (2 - ((n : ℝ) - 1)⁻¹) + 4 / n * (((n : ℝ) - 1 + 5) / 4)) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 / n)
    have e2 : 2 / (n : ℝ) * (H + H) = 4 / n * H := by ring
    linarith only [h2, this, e2]
  refine h3.trans ?_
  have e4 : r ^ 2 * (2 * (2 - ((n : ℝ) - 1)⁻¹) + 4 / n * (((n : ℝ) - 1 + 5) / 4)) =
      5 + (((n : ℝ) - 1) ^ 2 * (5 * n + 4) - 2 * ((n : ℝ) - 1) * n - 5 * n ^ 3) / n ^ 3 := by
    rw [hr]
    have := hn1.ne'
    field_simp
    ring
  rw [e4]
  have h5 : (((n : ℝ) - 1) ^ 2 * (5 * n + 4) - 2 * ((n : ℝ) - 1) * n - 5 * n ^ 3) / n ^ 3 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith only [hn']
  linarith only [h5]

/-- `∑ x_s² ≤ 4` for the star, `x_s = 1/min(s, n − s)`. -/
theorem sum_sq_star (hn : 2 ≤ n) : ∑ s ∈ Ico 1 n, ((((min s (n - s) : ℕ) : ℝ)) ^ 2)⁻¹ ≤ 4 := by
  have h := sum_min_le (n := n) (fun s => (((s : ℝ)) ^ 2)⁻¹) fun s _ => by positivity
  have h2 := sum_inv_sq_le (n / 2) (by omega)
  have h3 : (0 : ℝ) ≤ (((n / 2 : ℕ) : ℝ))⁻¹ := by positivity
  linarith only [h, h2, h3]

end PairsStar

open PairsStar

/-- **Queries in the same direction, from the minimum cut.** -/
theorem twoDesignSameSharp : TwoDesignSameSharp := by
  intro n q _ w c ε T hq hn h0 h1 hc hcut hε hε1 hT Q₁ Q₂ hQ α _ _ x
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have y0 : Fin n := ⟨0, by omega⟩
  have hc1 : c ≤ 1 := (hcut {y0} (not_absorbed_singleton hn y0)).trans (cutW_le_one h0 h1 _)
  set F : ℕ → ℝ := fun k => (k : ℝ) * ((k : ℝ) - 1) / 2 with hF
  have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → F a ≤ F b := fun a b ha hab _ => by
    have a' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have b' : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [hF]
    have := mul_le_mul b' (sub_le_sub_right b' 1) (by linarith only [a']) (by positivity)
    linarith only [this]
  have hFk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) - 1 ≤ F k := fun k hk _ => by
    have k' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hF]
    rcases hk.eq_or_lt with h | h
    · subst h; norm_num
    · have k2 : (2 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith only [mul_nonneg (sub_nonneg.2 k2) (sub_nonneg.2 k')]
  refine same_of_drift hq hn h0 h1 (r := c) (B := (n : ℝ) ^ 2 / 2) hc1 F hmono (by simp [hF]) hFk
    (fun t ht => ?_) (by simp only [hF]; nlinarith only [hn']) (by positivity) hε T ?_ Q₁ Q₂ hQ x
  · have h := crossW_ge_cut hcut t ht
    have k2 : (2 : ℝ) ≤ numClasses t := by exact_mod_cast ht
    simp only [hF]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have := mul_le_mul_of_nonneg_right h (by linarith only [k2] : (0 : ℝ) ≤ (numClasses t : ℝ) - 1)
    linear_combination (1 / 2 : ℝ) * this
  · have e : (n : ℝ) ^ 2 / 2 / ε = (n : ℝ) ^ 2 / (2 * ε) := by rw [div_div]
    rw [e]
    have := mul_le_mul_of_nonneg_left hT (div_pos hc (by norm_num : (0 : ℝ) < 9)).le
    have e2 : c / 9 * (9 / c * log ((n : ℝ) ^ 2 / (2 * ε))) = log ((n : ℝ) ^ 2 / (2 * ε)) := by field_simp
    linarith only [this, e2]

/-- **All-to-all random circuits.** -/
theorem twoDesignAllToAllHalf : TwoDesignAllToAllHalf := by
  intro n q _ ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hw0 : ∀ e : Edge n, 0 ≤ unifW n e := fun e => by
    unfold unifW
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith only [hn']))
  have h8 : log (8 * n / ε) ≤ 2 / (9 * n) * T := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 / (9 * n))
    have e : 2 / (9 * (n : ℝ)) * (9 / 2 * n * log (8 * n / ε)) = log (8 * n / ε) := by field_simp
    linarith only [this, e]
  by_cases hQ : Q₁.forward = Q₂.forward
  · set F : ℕ → ℝ := fun k => ((k : ℝ) - 1) * (2 * n - 3) / (2 * n - 1 - k) with hF
    have hden : ∀ k : ℕ, k ≤ n → (0 : ℝ) < 2 * n - 1 - k := fun k hk => by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      linarith only [this, hn']
    have h23 : (0 : ℝ) ≤ 2 * n - 3 := by linarith only [hn']
    have hmono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → F a ≤ F b := fun a b ha hab hb => by
      have b' : (a : ℝ) ≤ b := by exact_mod_cast hab
      simp only [hF]
      rw [div_le_div_iff₀ (hden a (hab.trans hb)) (hden b hb)]
      have := mul_nonneg h23 (mul_nonneg (sub_nonneg.2 b') (by linarith only [hn'] : (0 : ℝ) ≤ 2 * n - 2))
      linear_combination this
    have hFk : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℝ) - 1 ≤ F k := fun k hk hkn => by
      have k' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [hF]
      rw [le_div_iff₀ (hden k hkn)]
      rcases hk.eq_or_lt with h | h
      · subst h; norm_num
      · have k2 : (2 : ℝ) ≤ k := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_left (by linarith only [k2]) (by linarith only [k'])
    have hFn : F n = 2 * n - 3 := by
      simp only [hF]
      rw [div_eq_iff (hden n le_rfl).ne']
      ring
    refine same_of_drift hq hn hw0 (sum_unifW hn) (r := 2 / n) (B := 8 * n)
      ((div_le_one hn0).2 hn') F hmono (by simp [hF]) hFk (fun t ht => ?_)
      (by rw [hFn]; linarith only [hn']) (by positivity) hε T ?_ Q₁ Q₂ hQ x
    · set K := numClasses t with hK
      have hKn : K ≤ n := (numClasses_anti (bot_le : ⊥ ≤ t)).trans_eq (by rw [numClasses_bot, Fintype.card_fin])
      have h := crossW_unifW_ge hn t
      rw [← hK] at h
      have k2 : (2 : ℝ) ≤ K := by exact_mod_cast ht
      have d1 := hden K hKn
      have d2 := hden (K - 1) (by omega)
      have hmon := sub_nonneg.2 (hmono (K - 1) K (by omega) (by omega) hKn)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h hmon)
      simp only [hF]
      rw [Nat.cast_sub (by omega), Nat.cast_one] at d2 ⊢
      have n1 : (n : ℝ) - 1 ≠ 0 := by linarith only [hn']
      have d1' := d1.ne'
      have d2' := d2.ne'
      field_simp
      ring
    · have e : 2 / (n : ℝ) / 9 = 2 / (9 * n) := by ring
      rw [e]
      exact h8
  · obtain ⟨hc, hφ, hcut, hS⟩ := TwoDesign.complete_data hn
    have hX : ∑ s ∈ Ico 1 n, 2 / (n : ℝ) / (2 * s * ((n : ℝ) - s) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
        2 * log (2 * n) := by
      simp_rw [div_eq_mul_inv (2 / (n : ℝ))]
      rw [← mul_sum]
      exact hS
    refine mixedHalf_le hq hn (unifW n) hw0 (sum_unifW hn) _ hc hφ hcut hX (sum_sq_pairs hn)
      (K := 2 / 3 * log (2 * n) + 10 / 3) (by linarith only []) hε T ?_ Q₁ Q₂ hQ x
    have e : 2 / (n : ℝ) / 5 * T = 9 / 5 * (2 / (9 * n) * T) := by ring
    have l2 := log_two_gt_d9
    norm_num at l2
    have hln : log 2 ≤ log n := log_le_log two_pos hn'
    have hle : log ε ≤ 0 := log_nonpos hε.le hε1
    have e1 : log (2 * n) = log 2 + log n := log_mul two_ne_zero hn0.ne'
    have e2 : log (n / ε) = log n - log ε := log_div hn0.ne' hε.ne'
    have e3 : log (8 * n / ε) = 3 * log 2 + log n - log ε := by
      have h8' : log (8 : ℝ) = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
        norm_num
      rw [log_div (by positivity) hε.ne', log_mul (by norm_num) hn0.ne', h8']
    rw [e]
    linarith only [h8, e1, e2, e3, l2, hln, hle]

/-- **Uniformly random edges of a star.** -/
theorem twoDesignStarHalf : TwoDesignStarHalf := by
  intro n q _ c ε T hq hn hε hε1 hT Q₁ Q₂ α _ _ x
  have : Nonempty (Fin n) := ⟨c⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn']
  have hE : (reE (starGraph c) : ℝ) = (n : ℝ) - 1 := by
    rw [reE_starGraph, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨hEpos, hcpos, hφ, hcut, -⟩ := TwoDesign.expansion_data hn one_pos (starGraph_expansion c)
  have h5 : log (5 * n / ε) ≤ 1 / (9 * ((n : ℝ) - 1)) * T := by
    have := mul_le_mul_of_nonneg_left hT (div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 9) hn1)).le
    have e : 1 / (9 * ((n : ℝ) - 1)) * (9 * ((n : ℝ) - 1) * log (5 * n / ε)) = log (5 * n / ε) := by
      have := hn1.ne'
      field_simp
    linarith only [this, e]
  by_cases hQ : Q₁.forward = Q₂.forward
  · set F : ℕ → ℝ := fun k => (k : ℝ) - 1 with hF
    refine same_of_drift hq hn (reW_nonneg (starGraph c)) (sum_reW hEpos) (r := 1 / ((n : ℝ) - 1))
      (B := 5 * n) ((div_le_one hn1).2 (by linarith only [hn'])) F
      (fun a b _ hab _ => sub_le_sub_right (by exact_mod_cast hab) 1) (by simp [hF]) (fun k _ _ => le_rfl)
      (fun t ht => ?_) (by simp only [hF]; linarith only [hn']) (by positivity) hε T ?_ Q₁ Q₂ hQ x
    · have h := crossW_star_ge hn c t
      simp only [hF]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have e : (numClasses t : ℝ) - 1 - ((numClasses t : ℝ) - 1 - 1) = 1 := by ring
      rw [e, mul_one, one_div_mul_eq_div]
      exact h
    · have e : 1 / ((n : ℝ) - 1) / 9 = 1 / (9 * ((n : ℝ) - 1)) := by
        rw [div_div, mul_comm]
      rw [e]
      exact h5
  · have hX : ∑ s ∈ Ico 1 n, 1 / (reE (starGraph c) : ℝ) / (1 * (min s (n - s) : ℕ) / reE (starGraph c)) ≤
        2 * (1 + log ((n : ℝ) / 2)) := by
      refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) (sum_inv_min_le hn)
      rw [hE, one_mul, div_div_div_cancel_right₀ hn1.ne', one_div]
    have hY : ∑ s ∈ Ico 1 n, (1 / (reE (starGraph c) : ℝ) /
        (1 * (min s (n - s) : ℕ) / reE (starGraph c))) ^ 2 ≤ 4 := by
      refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) (sum_sq_star hn)
      rw [hE, one_mul, div_div_div_cancel_right₀ hn1.ne', div_pow, one_pow, one_div]
    refine mixedHalf_le hq hn (reW (starGraph c)) (reW_nonneg _) (sum_reW hEpos) _ hcpos hφ hcut hX hY
      (K := 2 / 3 * (1 + log ((n : ℝ) / 2)) + 8 / 3) (by linarith only []) hε T ?_ Q₁ Q₂ hQ x
    have e : 1 / (reE (starGraph c) : ℝ) / 5 * T = 9 / 5 * (1 / (9 * ((n : ℝ) - 1)) * T) := by
      rw [hE]
      have := hn1.ne'
      field_simp
    have l2 := log_two_gt_d9
    have l2' := log_two_lt_d9
    norm_num at l2 l2'
    have hln : log 2 ≤ log n := log_le_log two_pos hn'
    have hle : log ε ≤ 0 := log_nonpos hε.le hε1
    have e1 : log ((n : ℝ) / 2) = log n - log 2 := log_div hn0.ne' two_ne_zero
    have e2 : log (n / ε) = log n - log ε := log_div hn0.ne' hε.ne'
    have e3 : log (5 * n / ε) = log 5 + log n - log ε := by
      rw [log_div (by positivity) hε.ne', log_mul (by norm_num) hn0.ne']
    have l5 : 2 * log 2 + 1 / 5 ≤ log 5 := by
      have h54 := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      have h4 : log (4 : ℝ) = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
        norm_num
      rw [log_div (by norm_num) (by norm_num), h4] at h54
      norm_num at h54
      linarith only [h54]
    rw [e]
    linarith only [h5, e1, e2, e3, l2, l2', l5, hln, hle]

end StrongDesign

end
