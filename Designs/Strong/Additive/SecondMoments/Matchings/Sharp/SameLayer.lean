import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.SamePairs
import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.SameInequality

/-!
# One random matching layer on two label strings that differ at two sites

`edgeBound p s N z i j` bounds `|g z - g z'|` for strings that differ at `i` and `j`: by `p (1 + (S/N)²)` if the two labels
are equal (type P) and by `s` if not (type S), `N = n - 2`. Averaging `g` over one random matching layer turns the bound
with `(p, s)` into the bound with `(ρ p + s/2, s (n - 2)/(2 (n - 1)))`, `ρ = 1/2 + 2u/3 - u²/6`, `u = 2/(r² + 1)`.

## Main results

* `layerMean r g`: the average of `g` over one layer.
* `layerMean_edgeBound`: the step above, for even `n ≥ 10` and `r ≥ 2`.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ} {r : ℝ}

/-- The average of `g` over one layer of gates on a uniformly random matching. -/
def layerMean (r : ℝ) (g : Config n → ℝ) (x : Config n) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (schedKernel r ((matchLayer σ).map toGate) *ᵥ g) x

/-! ## Mean of the potential -/

theorem fibSum_const (k k' a b : Fin n) (c : ℝ) : fibSum k k' a b (fun _ => c) = fib k k' a b * c := by
  have := fibSum_const_mul (k := k) (k' := k') (a := a) (b := b) c fun _ => 1
  rw [fibSum_one] at this
  simpa [mul_comm] using this

theorem mateSet_empty (k k' : Fin n) : MateSet ∅ k k' :=
  ⟨⟨Finset.notMem_empty _, Finset.notMem_empty _⟩, fun j hj => absurd hj (Finset.notMem_empty j)⟩

theorem mate_ne_mate (hn : Even n) {k k' : Fin n} (h : ¬ SamePair k k') : mate hn k ≠ mate hn k' := fun e => h (by
  unfold SamePair
  rw [← mate_val_div hn k, ← mate_val_div hn k', e])

theorem mateSet_mates (hn : Even n) {k k' : Fin n} (h : ¬ SamePair k k') : MateSet {mate hn k, mate hn k'} k k' := by
  have h1 := mate_val_div hn k
  have h2 := mate_val_div hn k'
  have h' : k.val / 2 ≠ k'.val / 2 := h
  refine ⟨⟨?_, ?_⟩, fun j hj => ?_⟩
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨mate_ne hn k, fun e => h' (by rw [← h2, ← e])⟩
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => h' (by rw [← h1, ← e]), mate_ne hn k'⟩
  · rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr h2

section Mean

variable {k k' a b : Fin n} {S : ℝ} (hn : Even n) (h : ¬ SamePair k k') (x : Config n)
  (hS : spinSum x - spin (x a) - spin (x b) = S)
include h hS

/-- The mean of the product of the labels of the two partners. -/
theorem fibSum_mates :
    fibSum k k' a b (fun σ => spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))) =
      fib k k' a b * labelMoment ((n : ℝ) - 2) S 2 := by
  have hk : k ≠ k' := fun e => h (by rw [e]; rfl)
  have hM := mateSet_mates hn h
  have h1 := fibSum_labProd hk x hS _ hM.notMem.1 hM.notMem.2
  rw [Finset.card_pair (mate_ne_mate hn h)] at h1
  rw [← h1]
  congr 1
  funext σ
  rw [labProd, Finset.prod_pair (mate_ne_mate hn h)]

/-- The mean of the potential after a layer, on the event that the difference stays of type P. -/
theorem fibSum_potP (η : ℝ) :
    fibSum k k' a b (fun σ => potP η ((n : ℝ) - 2) (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))))
        (eqOn (restGates σ k k') x)) =
      fib k k' a b * meanPot (η ^ 2) ((n : ℝ) - 2) (labelMoment ((n : ℝ) - 2) S 2) (labelMoment ((n : ℝ) - 2) S 4)
        (labelMoment ((n : ℝ) - 2) S 6) := by
  have hk : k ≠ k' := fun e => h (by rw [e]; rfl)
  have hM := mateSet_mates hn h
  have hc := Finset.card_pair (mate_ne_mate hn h)
  have a1 := fibSum_mates hn h x hS
  have a2 := fibSum_labProd_mul_eqOn hk x hS hn h (mateSet_empty k k')
  have a3 := fibSum_labProd_mul_eqOn_sq hk x hS hn h (mateSet_empty k k')
  have a4 := fibSum_labProd_mul_eqOn hk x hS hn h hM
  have a5 := fibSum_labProd_mul_eqOn_sq hk x hS hn h hM
  have a0 : fibSum k k' a b (fun _ => (1 : ℝ)) = fib k k' a b := fibSum_one
  rw [hc] at a4 a5
  simp only [Finset.card_empty, Nat.zero_add, labelMoment.eq_1, labProd, Finset.prod_empty, one_mul] at a2 a3
  simp only [Nat.reduceAdd, labProd, Finset.prod_pair (mate_ne_mate hn h)] at a4 a5
  set N : ℝ := (n : ℝ) - 2 with hN
  have e : (fun σ : Equiv.Perm (Fin n) => potP η N (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))))
      (eqOn (restGates σ k k') x)) = fun σ =>
      (1 / 2 + (1 + η ^ 2) / N ^ 2) * 1 +
      ((η ^ 2 / 2 + (1 + η ^ 2) / N ^ 2) * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))) +
      (((1 - η ^ 2) / N ^ 2 + 2 * η ^ 2 / N ^ 2) * eqOn (restGates σ k k') x +
      ((η ^ 2 / 2 / N ^ 2) * eqOn (restGates σ k k') x ^ 2 +
      ((η ^ 2 * (1 - η ^ 2) / N ^ 2 + 2 * η ^ 2 / N ^ 2) *
        (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))) * eqOn (restGates σ k k') x) +
      (η ^ 2 * η ^ 2 / 2 / N ^ 2) *
        (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k'))) * eqOn (restGates σ k k') x ^ 2))))) := by
    funext σ
    unfold potP
    ring
  rw [e]
  simp only [fibSum_add, fibSum_const_mul]
  rw [a0, a1, a2, a3, a4, a5]
  unfold meanPot
  ring

end Mean

/-! ## Values of the means -/

theorem labelMoment_two {N S : ℝ} (hN : 8 ≤ N) : labelMoment N S 2 = labM2 N (S ^ 2) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  simp only [labelMoment, labM2, Nat.cast_zero, Nat.cast_one, zero_add]
  field_simp

theorem labelMoment_four {N S : ℝ} (hN : 8 ≤ N) : labelMoment N S 4 = labM4 N (S ^ 2) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  have h2 : N - 2 ≠ 0 := by intro h; linarith
  have h3 : N - 3 ≠ 0 := by intro h; linarith
  have e3 : N - (1 + 1) = N - 2 := by ring
  have e4 : N - (2 + 1) = N - 3 := by ring
  simp only [labelMoment, labM4, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, e3, e4]
  field_simp
  ring

theorem labelMoment_six {N S : ℝ} (hN : 8 ≤ N) : labelMoment N S 6 = labM6 N (S ^ 2) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  have h2 : N - 2 ≠ 0 := by intro h; linarith
  have h3 : N - 3 ≠ 0 := by intro h; linarith
  have h4 : N - 4 ≠ 0 := by intro h; linarith
  have h5 : N - 5 ≠ 0 := by intro h; linarith
  have e3 : N - (1 + 1) = N - 2 := by ring
  have e4 : N - (2 + 1) = N - 3 := by ring
  have e5 : N - (3 + 1) = N - 4 := by ring
  have e6 : N - (4 + 1) = N - 5 := by ring
  simp only [labelMoment, labM6, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, e3, e4, e5, e6]
  field_simp
  ring

/-! ## The step -/

theorem eta_sq {r : ℝ} : eta r ^ 2 = 2 * (2 / (r ^ 2 + 1)) - (2 / (r ^ 2 + 1)) ^ 2 := by
  have : r ^ 2 + 1 ≠ 0 := by positivity
  unfold eta
  field_simp
  ring

/-- The sum of the labels at the sites other than two given ones. -/
theorem abs_spinSum_sub_le (x : Config n) {a b : Fin n} (hab : a ≠ b) :
    (spinSum x - spin (x a) - spin (x b)) ^ 2 ≤ ((n : ℝ) - 2) ^ 2 := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (fun i => spin (x i)) (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) (fun i => spin (x i))
    (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
  have h3 : spinSum x - spin (x a) - spin (x b) = ∑ i ∈ (Finset.univ.erase a).erase b, spin (x i) := by
    unfold spinSum
    linarith
  have hc : (((Finset.univ.erase a).erase b).card : ℝ) = (n : ℝ) - 2 := by
    have h4 : 1 < Fintype.card (Fin n) := Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
    rw [Fintype.card_fin] at h4
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, Nat.sub_sub,
      Nat.cast_sub (by omega)]
    norm_num
  rw [h3, ← hc]
  refine sq_le_sq' ?_ ?_
  · have h4 := Finset.card_nsmul_le_sum ((Finset.univ.erase a).erase b) (fun i => spin (x i)) (-1) fun i _ => by
      simp only [spin]
      split_ifs <;> norm_num
    rw [nsmul_eq_mul] at h4
    linarith
  · have h4 := Finset.sum_le_card_nsmul ((Finset.univ.erase a).erase b) (fun i => spin (x i)) 1 fun i _ => by
      simp only [spin]
      split_ifs <;> norm_num
    rw [nsmul_eq_mul, mul_one] at h4
    exact h4

theorem layerMean_sub (g : Config n → ℝ) (x y : Config n) :
    layerMean r g x - layerMean r g y = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ((schedKernel r ((matchLayer σ).map toGate) *ᵥ g) x - (schedKernel r ((matchLayer σ).map toGate) *ᵥ g) y) := by
  unfold layerMean
  rw [Finset.sum_sub_distrib, mul_sub]

theorem abs_inv_factorial_mul_sum_le (t : Equiv.Perm (Fin n) → ℝ) :
    |(n.factorial : ℝ)⁻¹ * ∑ σ, t σ| ≤ (n.factorial : ℝ)⁻¹ * ∑ σ, |t σ| := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

variable {p s : ℝ} {g : Config n → ℝ}

/-- One layer, a difference of type P. -/
theorem layerMean_typeP (hr : 2 ≤ r) (hn : Even n) (hn10 : 10 ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ edgeBound p s ((n : ℝ) - 2) z e.fst e.snd)
    (e : Gate n) (x : Config n) (hx : x e.fst = x e.snd) :
    |layerMean r g x - layerMean r g (e.flip x)| ≤
      ((1 / 2 + 2 * (2 / (r ^ 2 + 1)) / 3 - (2 / (r ^ 2 + 1)) ^ 2 / 6) * p + s / 2) *
        (1 + (spinSum x - spin (x e.fst) - spin (x e.snd)) ^ 2 / ((n : ℝ) - 2) ^ 2) := by
  have hr1 : 1 < r := by linarith
  obtain ⟨a, b, hab⟩ := e
  simp only at hx ⊢
  set S := spinSum x - spin (x a) - spin (x b) with hS
  set N : ℝ := (n : ℝ) - 2 with hN
  set u : ℝ := 2 / (r ^ 2 + 1) with hu
  have hN8 : 8 ≤ N := by
    have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
    linarith
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hYN : S ^ 2 ≤ N ^ 2 := abs_spinSum_sub_le x hab
  set M2 := labelMoment N S 2 with hM2
  set B := p * meanPot (eta r ^ 2) N M2 (labelMoment N S 4) (labelMoment N S 6) +
    s * ((1 - eta r ^ 2 * M2) / 2) with hB
  have key : (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      |(schedKernel r ((matchLayer σ).map toGate) *ᵥ g) x -
        (schedKernel r ((matchLayer σ).map toGate) *ᵥ g) (Gate.flip ⟨a, b, hab⟩ x)| ≤ ((n : ℝ) - 2) / (n - 1) * B := by
    refine sum_perm_le hn (by omega) hab _ (fun σ k k' ha hb h => ?_) fun k k' h => ?_
    · have hk : k ≠ k' := fun e => hab (by rw [← ha, ← hb, e])
      subst ha hb
      rw [layer_matched hr1 hn σ h hk, sched_cons_mulVec, gate_mulVec_flip hr1, sub_self, abs_zero]
    · refine (fibSum_mono (G := fun σ =>
        p * potP (eta r) N (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))) (eqOn (restGates σ k k') x) +
          (s / 2 * 1 + -(s * eta r ^ 2 / 2) * (spin (x (σ (mate hn k))) * spin (x (σ (mate hn k')))))) ?_).trans
        (le_of_eq ?_)
      · intro σ ha hb
        subst ha hb
        rw [layer_split hr1 hn σ h]
        refine (layer_typeP hr1 hg (four_sites hn σ h) (restOf_restGates hn σ h) x hx).trans (le_of_eq ?_)
        ring
      · rw [fibSum_add, fibSum_add, fibSum_const_mul, fibSum_const_mul, fibSum_const_mul, fibSum_one,
          fibSum_potP hn h x hS.symm, fibSum_mates hn h x hS.symm]
        ring
  have hfrac : ((n : ℝ) - 2) / (n - 1) = N / (N + 1) := by
    rw [hN]
    congr 1
    ring
  have h1 := meanPot_le hN8 hu0 hu1 (sq_nonneg S) hYN
  have h2 := flipProb_le hN8 hu0 hu1 (sq_nonneg S)
  rw [← eta_sq, ← labelMoment_two hN8] at h1 h2
  rw [← labelMoment_four hN8, ← labelMoment_six hN8] at h1
  have h3 : 0 ≤ S ^ 2 / N ^ 2 := by positivity
  rw [layerMean_sub]
  refine (abs_inv_factorial_mul_sum_le _).trans (key.trans ?_)
  rw [hfrac, hB]
  have h4 := mul_le_mul_of_nonneg_left h1 hp
  have h5 := mul_le_mul_of_nonneg_left h2 (div_nonneg hs zero_le_two)
  have h6 := mul_nonneg (div_nonneg hs zero_le_two) h3
  linarith

/-- One layer, a difference of type S. -/
theorem layerMean_typeS (hr : 1 < r) (hn : Even n) (hn2 : 2 ≤ n) (hs : 0 ≤ s) {N : ℝ}
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ edgeBound p s N z e.fst e.snd)
    (e : Gate n) (x : Config n) (hx : x e.fst ≠ x e.snd) :
    |layerMean r g x - layerMean r g (e.flip x)| ≤ ((n : ℝ) - 2) / (n - 1) * (s / 2) := by
  obtain ⟨a, b, hab⟩ := e
  simp only at hx ⊢
  set τ := Equiv.swap a b with hτ
  -- exchanging unequal labels is a flip
  have hflip : ∀ z : Config n, z a ≠ z b → z ∘ τ = Gate.flip ⟨a, b, hab⟩ z := by
    intro z hz
    have hz' : z b = !z a := by
      revert hz
      cases z a <;> cases z b <;> simp
    funext i
    by_cases h1 : i = a
    · subst h1
      simp [hτ, Gate.flip, hz']
    by_cases h2 : i = b
    · subst h2
      simp [hτ, Gate.flip, hz']
    simp [hτ, Gate.flip, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsame : ∀ z : Config n, z a = z b → z ∘ τ = z := by
    intro z hz
    funext i
    by_cases h1 : i = a
    · subst h1
      simp [hτ, hz]
    by_cases h2 : i = b
    · subst h2
      simp [hτ, hz]
    simp [hτ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  set h : Config n → ℝ := fun z => g z - g (z ∘ τ) with hh
  have hbound : ∀ z : Config n, |h z| ≤ if z a = z b then 0 else s := by
    intro z
    split_ifs with hz
    · rw [hh]
      simp only
      rw [hsame z hz, sub_self, abs_zero]
    · have := hg ⟨a, b, hab⟩ z
      rw [edgeBound, ite_eq_right hz] at this
      simpa only [hh, hflip z hz] using this
  have hodd : ∀ z : Config n, h (Gate.flip ⟨a, b, hab⟩ z) = -h z := by
    intro z
    by_cases hz : z a = z b
    · have h1 := hbound z
      have h2 := hbound (Gate.flip ⟨a, b, hab⟩ z)
      have h3 : Gate.flip ⟨a, b, hab⟩ z a = Gate.flip ⟨a, b, hab⟩ z b := by simp [Gate.flip, hz]
      rw [ite_eq_left hz, abs_nonpos_iff] at h1
      rw [ite_eq_left h3, abs_nonpos_iff] at h2
      rw [h1, h2, neg_zero]
    · rw [← hflip z hz]
      simp only [hh]
      have : (z ∘ τ) ∘ τ = z := by
        funext i
        simp [hτ]
      rw [this, neg_sub]
  -- relabel the second copy
  have hrel : layerMean r g (Gate.flip ⟨a, b, hab⟩ x) = layerMean r (fun z => g (z ∘ τ)) x := by
    rw [← hflip x hx]
    unfold layerMean
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [sched_mulVec_relabel hr, layer_toGate, layer_toGate, List.map_map]
    rfl
  have hsum : layerMean r g x - layerMean r g (Gate.flip ⟨a, b, hab⟩ x) = (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), (schedKernel r ((matchLayer σ).map toGate) *ᵥ h) x := by
    rw [hrel]
    unfold layerMean
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : h = g - fun z => g (z ∘ τ) := rfl
    rw [this, Matrix.mulVec_sub]
    rfl
  rw [hsum]
  refine (abs_inv_factorial_mul_sum_le _).trans (sum_perm_le hn hn2 hab _ (fun σ k k' ha hb hk => ?_) fun k k' hk => ?_)
  · have hne : k ≠ k' := fun e => hab (by rw [← ha, ← hb, e])
    subst ha hb
    rw [layer_matched hr hn σ hk hne, sched_cons_mulVec, gate_mulVec hr,
      ← sched_mulVec_flip hr (restGates σ k k') ⟨σ k, σ k', hab⟩ (fun e he =>
        ⟨restGates_avoids σ k k' k (Or.inl rfl) e he, restGates_avoids σ k k' k' (Or.inr rfl) e he⟩)]
    have h1 : (fun z => h (Gate.flip ⟨σ k, σ k', hab⟩ z)) = -h := funext hodd
    rw [h1, Matrix.mulVec_neg, Pi.neg_apply]
    refine (abs_nonpos_iff.2 ?_)
    revert hx
    cases x (σ k) <;> cases x (σ k') <;> simp [coin, spin]
  · refine (fibSum_mono (G := fun _ => s / 2) fun σ ha hb => ?_).trans (fibSum_const _ _ _ _ _).le
    subst ha hb
    rw [layer_split hr hn σ hk]
    exact layer_typeS hr hs hbound (four_sites hn σ hk) (restOf_restGates hn σ hk) x hx

/-- **One random matching layer.** -/
theorem layerMean_edgeBound (hr : 2 ≤ r) (hn : Even n) (hn10 : 10 ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hg : ∀ (e : Gate n) (z : Config n), |g z - g (e.flip z)| ≤ edgeBound p s ((n : ℝ) - 2) z e.fst e.snd)
    (e : Gate n) (x : Config n) :
    |layerMean r g x - layerMean r g (e.flip x)| ≤
      edgeBound ((1 / 2 + 2 * (2 / (r ^ 2 + 1)) / 3 - (2 / (r ^ 2 + 1)) ^ 2 / 6) * p + s / 2)
        (((n : ℝ) - 2) / (n - 1) * (s / 2)) ((n : ℝ) - 2) x e.fst e.snd := by
  unfold edgeBound
  split_ifs with hx
  · exact layerMean_typeP hr hn hn10 hp hs hg e x hx
  · exact layerMean_typeS (by linarith) hn (by omega) hs hg e x hx

end StrongDesign
