import Misc.Designs.Sharpenings.MatchingsHoles.SamePairs

/-!
# One random matching layer on two label strings that differ at two sites

`edgeBound p s N z i j` bounds `|g z - g z'|` for strings that differ at `i` and `j`: by `p (1 + (S/N)²)` if the two labels
are equal (type P) and by `s` if not (type S), `N = n - 2`. Averaging `g` over one random matching layer turns the bound
`s` for type S into `s (n - 2)/(2 (n - 1))`. For type P, `SameDirection.lean` has the step with another potential.

## Main results

* `layerMean r g`: the average of `g` over one layer.
* `fibSum_mates`, `labelMoment_two`, `labelMoment_four`: means of products of two and four labels.
* `flipProb_le`: a difference of type P becomes one of type S with probability at most `1/2`.
* `layerMean_typeS`: the step above for type S, for even `n`.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign

open BlockEquilibration

variable {n : ℕ} {r : ℝ}

/-- The average of `g` over one layer of gates on a uniformly random matching. -/
def layerMean (r : ℝ) (g : Config n → ℝ) (x : Config n) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (schedKernel r ((matchLayer σ).map toGate) *ᵥ g) x

/-! ## Means over a layer -/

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

end Mean

/-! ## Values of the means -/

/-- The means of the products of two and four labels, for `N` labels with `S² = Y`. -/
def labM2 (N Y : ℝ) : ℝ := (Y - N) / (N * (N - 1))
def labM4 (N Y : ℝ) : ℝ :=
  (3 * N ^ 2 - 6 * N * Y - 6 * N + Y ^ 2 + 8 * Y) / (N * (N - 1) * (N - 2) * (N - 3))

theorem labelMoment_two {N S : ℝ} (hN : 8 ≤ N) : labelMoment N S 2 = labM2 N (S ^ 2) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by intro h; linarith
  simp only [labelMoment, labM2, Nat.cast_zero, zero_add]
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

/-- A difference of type P becomes one of type S with probability at most `1/2` in a layer. -/
theorem flipProb_le {N u Y : ℝ} (hN : 8 ≤ N) (h0 : 0 ≤ u) (h1 : u ≤ 2 / 5) (hY0 : 0 ≤ Y) :
    N / (N + 1) * (1 - (2 * u - u ^ 2) * labM2 N Y) ≤ 1 := by
  have h2 : -(1 / (N - 1)) ≤ labM2 N Y := by
    have h3 : 0 < N - 1 := by linarith
    have h4 : 0 < N := by linarith
    have : labM2 N Y = -(1 / (N - 1)) + Y / (N * (N - 1)) := by
      unfold labM2
      field_simp
      ring
    rw [this]
    have : 0 ≤ Y / (N * (N - 1)) := by positivity
    linarith
  have h3 : 1 / (N - 1) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h5 : 1 / (N - 1) * N = 1 + 1 / (N - 1) := by
    have : N - 1 ≠ 0 := by intro h; linarith
    field_simp
    ring
  have hR0 : 0 ≤ 2 * u - u ^ 2 := by nlinarith
  have hR1 : 2 * u - u ^ 2 ≤ 16 / 25 := by nlinarith
  have h6 : 0 ≤ 1 / (N - 1) := one_div_nonneg.2 (by linarith)
  rw [div_mul_eq_mul_div, div_le_one (by linarith)]
  have h7 : N * (1 - (2 * u - u ^ 2) * labM2 N Y) ≤ N * (1 + (2 * u - u ^ 2) * (1 / (N - 1))) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h8 : N * (1 + (2 * u - u ^ 2) * (1 / (N - 1))) = N + (2 * u - u ^ 2) * (1 + 1 / (N - 1)) := by
    rw [← h5]
    ring
  nlinarith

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

end StrongDesign
