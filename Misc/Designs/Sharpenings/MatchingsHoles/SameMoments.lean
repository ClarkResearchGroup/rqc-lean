import Designs.Strong.Additive.SecondMoments.Matchings.MatchingLayer
import Misc.Designs.Sharpenings.LabelChain.EdgeCoupling

/-!
# Products of labels at random positions

`σ` is a uniform permutation of the sites with `σ k = a` and `σ k' = b`. The mean of a product of labels `x (σ i)` over a
set `I` of positions other than `k`, `k'` depends only on the size of `I` (`labelMoment`): it is a function of the sum `S` of
the labels of `x` at the sites other than `a`, `b`.

## Main results

* `fibSum_prod`: the mean of a product of labels.
* `sum_perm_le`: a sum over all permutations, divided according to the positions of `a` and `b` in the matching.
-/

open Finset

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ}

/-- The sum over the permutations with `σ k = a` and `σ k' = b`. -/
def fibSum (k k' a b : Fin n) (F : Equiv.Perm (Fin n) → ℝ) : ℝ := ∑ σ, if σ k = a ∧ σ k' = b then F σ else 0

section Linear

variable {k k' a b : Fin n}

theorem fibSum_add (F G : Equiv.Perm (Fin n) → ℝ) :
    fibSum k k' a b (fun σ => F σ + G σ) = fibSum k k' a b F + fibSum k k' a b G := by
  unfold fibSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp

theorem fibSum_const_mul (c : ℝ) (F : Equiv.Perm (Fin n) → ℝ) :
    fibSum k k' a b (fun σ => c * F σ) = c * fibSum k k' a b F := by
  unfold fibSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp

theorem fibSum_sum {ι : Type*} (s : Finset ι) (F : ι → Equiv.Perm (Fin n) → ℝ) :
    fibSum k k' a b (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, fibSum k k' a b (F i) := by
  unfold fibSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

theorem fibSum_mono {F G : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ, σ k = a → σ k' = b → F σ ≤ G σ) :
    fibSum k k' a b F ≤ fibSum k k' a b G := by
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs with hσ
  · exact h σ hσ.1 hσ.2
  · exact le_rfl

theorem fibSum_congr {F G : Equiv.Perm (Fin n) → ℝ} (h : ∀ σ, σ k = a → σ k' = b → F σ = G σ) :
    fibSum k k' a b F = fibSum k k' a b G :=
  le_antisymm (fibSum_mono fun σ h1 h2 => (h σ h1 h2).le) (fibSum_mono fun σ h1 h2 => (h σ h1 h2).ge)

theorem fibSum_one : fibSum k k' a b (fun _ => 1) = fib k k' a b := by
  unfold fibSum fib
  rw [Finset.sum_boole]

end Linear

/-! ## Products of labels -/

/-- The mean of the product of `m` labels at distinct random sites, if the labels of the `N` sites have sum `S`. -/
def labelMoment (N S : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => S / N
  | m + 2 => (S * labelMoment N S (m + 1) - (m + 1) * labelMoment N S m) / (N - (m + 1))

/-- The product of the labels at the positions `I`. -/
def labProd (x : Config n) (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : ℝ := ∏ i ∈ I, spin (x (σ i))

theorem labelMoment_rec {N S : ℝ} {m : ℕ} (hm : N - m ≠ 0) :
    (N - m) * labelMoment N S (m + 1) = S * labelMoment N S m - m * labelMoment N S (m - 1) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at hm
    simp only [labelMoment, Nat.cast_zero, sub_zero, zero_mul, mul_one]
    exact mul_div_cancel₀ S hm
  | succ m =>
    simp only [labelMoment, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hm ⊢
    exact mul_div_cancel₀ _ hm

/-- Two positions can be exchanged. -/
theorem fibSum_labProd_insert {k k' a b i j : Fin n} (x : Config n) (J : Finset (Fin n)) (hi : i ∉ J) (hj : j ∉ J)
    (hik : k ≠ i ∧ k ≠ j) (hik' : k' ≠ i ∧ k' ≠ j) :
    fibSum k k' a b (labProd x (insert i J)) = fibSum k k' a b (labProd x (insert j J)) := by
  unfold fibSum
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => ?_
  have h1 : (Equiv.mulRight (Equiv.swap i j) σ) k = σ k := by
    simp [Equiv.swap_apply_of_ne_of_ne hik.1 hik.2]
  have h2 : (Equiv.mulRight (Equiv.swap i j) σ) k' = σ k' := by
    simp [Equiv.swap_apply_of_ne_of_ne hik'.1 hik'.2]
  rw [h1, h2]
  refine if_congr Iff.rfl ?_ rfl
  unfold labProd
  rw [Finset.prod_insert hi, Finset.prod_insert hj]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun l hl => ?_
    have : Equiv.swap i j l = l :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hl)) (fun h => hj (h ▸ hl))
    simp [this]

/-- **The mean of a product of labels** at positions other than `k`, `k'`. -/
theorem fibSum_labProd {k k' a b : Fin n} (hk : k ≠ k') (x : Config n) {S : ℝ}
    (hS : spinSum x - spin (x a) - spin (x b) = S) (I : Finset (Fin n)) (h1 : k ∉ I) (h2 : k' ∉ I) :
    fibSum k k' a b (labProd x I) = fib k k' a b * labelMoment ((n : ℝ) - 2) S I.card := by
  classical
  suffices H : ∀ m : ℕ, ∀ I : Finset (Fin n), I.card = m → k ∉ I → k' ∉ I →
      fibSum k k' a b (labProd x I) = fib k k' a b * labelMoment ((n : ℝ) - 2) S m from H _ I rfl h1 h2
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro I hI h1 h2
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Finset.card_eq_zero] at hI
      subst hI
      have : labProd x ∅ = fun _ => 1 := by funext σ; simp [labProd]
      rw [this, fibSum_one, labelMoment, mul_one]
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨j, J, hj, rfl, hJ⟩ := Finset.card_eq_succ.1 hI
    rw [Finset.mem_insert, not_or] at h1 h2
    set T := fibSum k k' a b (labProd x (insert j J)) with hT
    set O := ((Finset.univ : Finset (Fin n)).erase k).erase k' with hO
    have hOcard : O.card = n - 2 := by
      rw [hO, Finset.card_erase_of_mem (by simp [hk.symm]), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hJO : J ⊆ O := fun i hi => by
      simp only [hO, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => h2.2 (h ▸ hi), fun h => h1.2 (h ▸ hi)⟩
    have hjO : j ∈ O \ J := by
      simp only [hO, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨⟨fun h => h2.1 h.symm, fun h => h1.1 h.symm⟩, hj⟩
    have hcard : (O \ J).card = n - 2 - m := by rw [Finset.card_sdiff_of_subset hJO, hOcard, hJ]
    have hpos : m < n - 2 := by
      have := Finset.card_pos.2 ⟨j, hjO⟩
      omega
    -- the sum of the labels at the positions other than `k`, `k'` is `S`
    have e1 : S * fibSum k k' a b (labProd x J) =
        ∑ i ∈ O, fibSum k k' a b fun σ => spin (x (σ i)) * labProd x J σ := by
      rw [← fibSum_const_mul, ← fibSum_sum]
      refine fibSum_congr fun σ ha hb => ?_
      rw [← Finset.sum_mul]
      congr 1
      have h3 : ∑ i, spin (x (σ i)) = spinSum x := Equiv.sum_comp σ fun i => spin (x i)
      have h4 := Finset.add_sum_erase Finset.univ (fun i => spin (x (σ i))) (Finset.mem_univ k)
      have h5 := Finset.add_sum_erase (Finset.univ.erase k) (fun i => spin (x (σ i)))
        (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ k'⟩)
      simp only [ha, hb] at h4 h5
      rw [← hS]
      linarith
    have e2 : ∀ i ∈ J, fibSum k k' a b (fun σ => spin (x (σ i)) * labProd x J σ) =
        fib k k' a b * labelMoment ((n : ℝ) - 2) S (m - 1) := by
      intro i hi
      have : (fun σ => spin (x (σ i)) * labProd x J σ) = labProd x (J.erase i) := by
        funext σ
        unfold labProd
        rw [← Finset.mul_prod_erase J _ hi, ← mul_assoc, spin_mul_self, one_mul]
      rw [this]
      refine ih (m - 1) (by omega) _ (by rw [Finset.card_erase_of_mem hi, hJ]) (fun h => h1.2 (Finset.mem_of_mem_erase h))
        fun h => h2.2 (Finset.mem_of_mem_erase h)
    have e3 : ∀ i ∈ O \ J, fibSum k k' a b (fun σ => spin (x (σ i)) * labProd x J σ) = T := by
      intro i hi
      simp only [hO, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have : (fun σ => spin (x (σ i)) * labProd x J σ) = labProd x (insert i J) := by
        funext σ
        unfold labProd
        rw [Finset.prod_insert hi.2]
      rw [this]
      exact fibSum_labProd_insert x J hi.2 hj ⟨hi.1.2.symm, h1.1⟩ ⟨hi.1.1.symm, h2.1⟩
    rw [← Finset.sum_sdiff hJO, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, Finset.sum_const, Finset.sum_const,
      hcard, hJ, nsmul_eq_mul, nsmul_eq_mul, ih m (by omega) J hJ h1.2 h2.2] at e1
    have hc : ((n - 2 - m : ℕ) : ℝ) = (n : ℝ) - 2 - m := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num
    rw [hc] at e1
    have hne : (n : ℝ) - 2 - m ≠ 0 := by
      rw [← hc]
      exact_mod_cast (by omega : n - 2 - m ≠ 0)
    have h6 := labelMoment_rec (S := S) hne
    refine mul_left_cancel₀ hne ?_
    linear_combination -e1 - (fib k k' a b : ℝ) * h6

/-! ## The positions of two sites in the matching -/

/-- The number of the pair that contains the position `k`, for even `n`. -/
def SamePair (k k' : Fin n) : Prop := k.val / 2 = k'.val / 2

instance (k k' : Fin n) : Decidable (SamePair k k') := by unfold SamePair; infer_instance

theorem fib_mul {k k' a b : Fin n} (hk : k ≠ k') (hab : a ≠ b) : ((n : ℝ) * (n - 1)) * fib k k' a b = n.factorial := by
  have h := fib_total hk
  rw [fib_const (a := k) (b := k') hk hab] at h
  have hn : 1 ≤ n := by
    have := k.pos
    omega
  rw [← h]
  push_cast [Nat.cast_sub hn]
  ring

theorem card_samePair (hn : Even n) (k : Fin n) : (Finset.univ.filter fun k' : Fin n => ¬ SamePair k k').card = n - 2 := by
  classical
  obtain ⟨L, hL⟩ := hn
  have hk := k.isLt
  have h : (Finset.univ.filter fun k' : Fin n => SamePair k k') =
      {⟨2 * (k.val / 2), by omega⟩, ⟨2 * (k.val / 2) + 1, by omega⟩} := by
    ext k'
    have e1 : SamePair k k' ↔ k.val / 2 = k'.val / 2 := Iff.rfl
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff, e1]
    simp only [Finset.mem_univ, true_and]
    omega
  have h2 : (Finset.univ.filter fun k' : Fin n => SamePair k k').card = 2 := by
    rw [h, Finset.card_pair]
    simp
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun k' => SamePair k k')
  rw [h2, Finset.card_univ, Fintype.card_fin] at h3
  omega

/-- A sum over all permutations. Permutations that match `a` with `b` contribute nothing, and the mean over those with
given positions of `a` and `b` in two different pairs is at most `B`. -/
theorem sum_perm_le (hn : Even n) (hn2 : 2 ≤ n) {a b : Fin n} (hab : a ≠ b) (t : Equiv.Perm (Fin n) → ℝ) {B : ℝ}
    (h0 : ∀ σ k k', σ k = a → σ k' = b → SamePair k k' → t σ ≤ 0)
    (h1 : ∀ k k', ¬ SamePair k k' → fibSum k k' a b t ≤ fib k k' a b * B) :
    (n.factorial : ℝ)⁻¹ * ∑ σ, t σ ≤ ((n : ℝ) - 2) / (n - 1) * B := by
  classical
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have e1 : ∑ σ, t σ = ∑ k, ∑ k', fibSum k k' a b t := by
    unfold fibSum
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ⁻¹ a), Finset.sum_eq_single (σ⁻¹ b)]
    · simp
    · intro k' _ hk'
      exact ite_eq_right fun h => hk' (by rw [← h.2]; simp)
    · simp
    · intro k _ hk
      exact Finset.sum_eq_zero fun k' _ => ite_eq_right fun h => hk (by rw [← h.1]; simp)
    · simp
  have e2 : ∀ k k', fibSum k k' a b t ≤ if ¬ SamePair k k' then (n.factorial : ℝ) / (n * (n - 1)) * B else 0 := by
    intro k k'
    by_cases hp : SamePair k k'
    swap
    · rw [ite_eq_left hp]
      refine (h1 k k' hp).trans (le_of_eq ?_)
      have hk : k ≠ k' := fun h => hp (by rw [h]; rfl)
      rw [← fib_mul hk hab]
      field_simp
    · rw [ite_eq_right (not_not.2 hp)]
      exact Finset.sum_nonpos fun σ _ => by
        split_ifs with h
        · exact h0 σ k k' h.1 h.2 hp
        · exact le_rfl
  have e3 : ∑ k : Fin n, ∑ k' : Fin n, (if ¬ SamePair k k' then (n.factorial : ℝ) / (n * (n - 1)) * B else 0) =
      n * ((n - 2) * ((n.factorial : ℝ) / (n * (n - 1)) * B)) := by
    have h2 : ∀ k : Fin n, ∑ k' : Fin n, (if ¬ SamePair k k' then (n.factorial : ℝ) / (n * (n - 1)) * B else 0) =
        (n - 2) * ((n.factorial : ℝ) / (n * (n - 1)) * B) := fun k => by
      rw [← Finset.sum_filter, Finset.sum_const, card_samePair hn, nsmul_eq_mul, Nat.cast_sub hn2, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e1]
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => e2 k k').trans e3.le)
    (inv_pos.2 hf).le).trans (le_of_eq ?_)
  field_simp

end StrongDesign
