import Designs.Strong.Relative.Matchings.BlockNorms

/-!
# The projection of a random matching: averages over the orders of the sites

For a list `t 0, …, t (m − 1)` of distinct sites, `pairLayer P m t` is the product of the projections of the pairs
`{t 0, t 1}`, `{t 2, t 3}`, …; the last site is idle if `m` is odd. A uniformly random order of the sites gives a uniformly
random maximum matching. `AvgLe P m c` says that for every set `S` of `m` sites the average of `‖L x‖²` over the matchings
`L` of `S` is at most `c ‖x‖² + (1 − c) ‖P S x‖²`, that is, `‖E L − P S‖ ≤ c`.

## Main results

* `avgLe_of_ker`: it is enough to consider `x` with `P S x = 0`;
* `sum_pair_positions`: the average of a function of two positions of a random order does not depend on the positions;
* `sum_perm_pair`: this average is the average over all ordered pairs of distinct sites;
* **`sum_defect_le`**: `‖x‖² − E ‖L x‖² ≤ (m / 2) (‖x‖² − E ‖P {t 0, t 1} x‖²)`;
* **`sum_layer_le_of_tail`**: a bound `AvgLe P m c` for the pairs after the first one, for `m + 2` sites.
-/

open Finset

noncomputable section

namespace StrongKDesign

open Rqc

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [DecidableEq ι]

/-- The product of the projections of the pairs `{t 0, t 1}`, `{t 2, t 3}`, …. The first pair acts first. -/
def pairLayer (P : Finset ι → V →ₗ[ℂ] V) : (m : ℕ) → (Fin m → ι) → V →ₗ[ℂ] V
  | 0, _ => LinearMap.id
  | 1, _ => LinearMap.id
  | m + 2, t => pairLayer P m (fun i => t i.succ.succ) ∘ₗ P {t 0, t 1}

/-- The sum of `D` over the pairs `(t 0, t 1)`, `(t 2, t 3)`, …. -/
def pairSum (D : ι → ι → ℝ) : (m : ℕ) → (Fin m → ι) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, t => D (t 0) (t 1) + pairSum D m fun i => t i.succ.succ

/-- `E ‖L x‖² ≤ c ‖x‖² + (1 − c) ‖P S x‖²` for the random matchings `L` of every set `S` of `m` sites. -/
def AvgLe (P : Finset ι → V →ₗ[ℂ] V) (m : ℕ) (c : ℝ) : Prop :=
  ∀ (t : Fin m ↪ ι) (x : V), ∑ π : Equiv.Perm (Fin m), ‖pairLayer P m (t ∘ π) x‖ ^ 2 ≤
    m.factorial * (c * ‖x‖ ^ 2 + (1 - c) * ‖P (univ.map t) x‖ ^ 2)

/-! ## One layer -/

section Layer

variable {P : Finset ι → V →ₗ[ℂ] V} (h : RegionProj P)
include h

/-- The projection of a set that contains all sites of the layer absorbs the layer. -/
theorem region_pairLayer {S : Finset ι} : ∀ (m : ℕ) (t : Fin m → ι), (∀ i, t i ∈ S) → ∀ x, P S (pairLayer P m t x) = P S x
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, t, ht, x => by
    have hp : ({t 0, t 1} : Finset ι) ⊆ S := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact ht 0
      · rw [mem_singleton.1 hs]; exact ht 1
    exact (region_pairLayer m _ (fun i => ht _) _).trans (h.absorb hp x)

/-- The layer fixes the range of the projection of a set that contains all its sites. -/
theorem pairLayer_region {S : Finset ι} : ∀ (m : ℕ) (t : Fin m → ι), (∀ i, t i ∈ S) → ∀ x, pairLayer P m t (P S x) = P S x
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, t, ht, x => by
    have hp : ({t 0, t 1} : Finset ι) ⊆ S := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact ht 0
      · rw [mem_singleton.1 hs]; exact ht 1
    exact (congrArg _ (h.fix hp x)).trans (pairLayer_region m _ (fun i => ht _) x)

theorem norm_pairLayer_le : ∀ (m : ℕ) (t : Fin m → ι) (x : V), ‖pairLayer P m t x‖ ≤ ‖x‖
  | 0, _, _ => le_rfl
  | 1, _, _ => le_rfl
  | m + 2, _, _ => (norm_pairLayer_le m _ _).trans (h.norm_le _ _)

omit [DecidableEq ι] h in
theorem pairSum_mono {D D' : ι → ι → ℝ} : ∀ (m : ℕ) (t : Fin m → ι), (∀ i j, i ≠ j → D (t i) (t j) ≤ D' (t i) (t j)) →
    pairSum D m t ≤ pairSum D' m t
  | 0, _, _ => le_rfl
  | 1, _, _ => le_rfl
  | m + 2, _, ht => add_le_add (ht 0 1 (by simp)) (pairSum_mono m _ fun i j hij => ht _ _ (by simpa using hij))

/-- The loss of norm in a layer is at most the sum of the losses of its pairs. -/
theorem defect_le : ∀ (m : ℕ) (t : Fin m → ι), Function.Injective t → ∀ x : V,
    ‖x‖ ^ 2 - ‖pairLayer P m t x‖ ^ 2 ≤ pairSum (fun i j => ‖x‖ ^ 2 - ‖P {i, j} x‖ ^ 2) m t
  | 0, _, _, x => (sub_self (‖x‖ ^ 2)).le
  | 1, _, _, x => (sub_self (‖x‖ ^ 2)).le
  | m + 2, t, ht, x => by
    have hss : Function.Injective fun i : Fin m => t i.succ.succ := fun i j hij => by simpa using ht hij
    have h1 := defect_le m _ hss (P {t 0, t 1} x)
    have h2 : pairSum (fun i j => ‖P {t 0, t 1} x‖ ^ 2 - ‖P {i, j} (P {t 0, t 1} x)‖ ^ 2) m (fun i => t i.succ.succ) ≤
        pairSum (fun i j => ‖x‖ ^ 2 - ‖P {i, j} x‖ ^ 2) m fun i => t i.succ.succ := by
      refine pairSum_mono m _ fun i j _ => ?_
      have hd : Disjoint ({t i.succ.succ, t j.succ.succ} : Finset ι) {t 0, t 1} := by
        simp [ht.eq_iff, Fin.ext_iff]
      rw [← symProj_norm_sq_sub (h.proj _), ← symProj_norm_sq_sub (h.proj _), h.comm hd, ← map_sub]
      exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ _) 2
    show ‖x‖ ^ 2 - ‖pairLayer P m (fun i => t i.succ.succ) (P {t 0, t 1} x)‖ ^ 2 ≤
      (‖x‖ ^ 2 - ‖P {t 0, t 1} x‖ ^ 2) + pairSum _ m fun i => t i.succ.succ
    linarith only [h1, h2]

/-- It is enough to bound the average for `x` with `P S x = 0`. -/
theorem avgLe_of_ker {m : ℕ} {c : ℝ} (hx : ∀ (t : Fin m ↪ ι) (x : V), P (univ.map t) x = 0 →
    ∑ π : Equiv.Perm (Fin m), ‖pairLayer P m (t ∘ π) x‖ ^ 2 ≤ m.factorial * (c * ‖x‖ ^ 2)) : AvgLe P m c := by
  intro t x
  have hmem : ∀ (π : Equiv.Perm (Fin m)) i, (t ∘ π) i ∈ univ.map t := fun π i => mem_map_of_mem t (mem_univ _)
  have hS := h.proj (univ.map t)
  have h0 : P (univ.map t) (x - P (univ.map t) x) = 0 := by rw [map_sub, symProj_idem hS, sub_self]
  have h1 := hx t _ h0
  have h2 : ∀ π : Equiv.Perm (Fin m), ‖pairLayer P m (t ∘ π) (x - P (univ.map t) x)‖ ^ 2 =
      ‖pairLayer P m (t ∘ π) x‖ ^ 2 - ‖P (univ.map t) x‖ ^ 2 := fun π => by
    have h3 := symProj_norm_sq_sub hS (pairLayer P m (t ∘ π) x)
    rw [region_pairLayer h m _ (hmem π)] at h3
    rw [map_sub, pairLayer_region h m _ (hmem π), h3]
  simp only [h2, sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [symProj_norm_sq_sub hS] at h1
  linarith only [h1]

end Layer

/-! ## Averages over orders -/

section Orders

variable {m : ℕ}

/-- A permutation with two prescribed values. -/
theorem exists_perm_two {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) : ∃ ρ : Equiv.Perm (Fin m), ρ i = k ∧ ρ j = l := by
  have h1 : Equiv.swap i k i = k := Equiv.swap_apply_left _ _
  have h2 : Equiv.swap i k j ≠ k := fun h => hij ((Equiv.swap i k).injective (h1.trans h.symm))
  exact ⟨Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k,
    by rw [Equiv.Perm.mul_apply, h1, Equiv.swap_apply_of_ne_of_ne h2.symm hkl],
    by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩

/-- The sum over all orders of a function of the sites at two positions does not depend on the positions. -/
theorem sum_pair_positions (g : Fin m → Fin m → ℝ) {i j k l : Fin m} (hij : i ≠ j) (hkl : k ≠ l) :
    ∑ π : Equiv.Perm (Fin m), g (π i) (π j) = ∑ π : Equiv.Perm (Fin m), g (π k) (π l) := by
  obtain ⟨ρ, h1, h2⟩ := exists_perm_two hkl hij
  rw [← Equiv.sum_comp (Equiv.mulRight ρ) fun π : Equiv.Perm (Fin m) => g (π k) (π l)]
  refine sum_congr rfl fun π _ => ?_
  rw [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2]

/-- The average over all orders of a function of the sites at two positions is its average over the ordered pairs of
distinct sites. -/
theorem sum_perm_pair (g : Fin m → Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    (m : ℝ) * (m - 1) * ∑ π : Equiv.Perm (Fin m), g (π i) (π j) =
      m.factorial * ∑ k, ∑ l, if k = l then 0 else g k l := by
  have h1 : ∀ π : Equiv.Perm (Fin m), (∑ k, ∑ l, if k = l then 0 else g (π k) (π l)) =
      ∑ k, ∑ l, if k = l then 0 else g k l := fun π => by
    rw [← Equiv.sum_comp π fun k => ∑ l, if k = l then 0 else g k l]
    refine sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp π fun l => if π k = l then 0 else g (π k) l]
    simp only [π.injective.eq_iff]
  have h2 : ∑ π : Equiv.Perm (Fin m), (∑ k, ∑ l, if k = l then 0 else g (π k) (π l)) =
      ∑ k : Fin m, ∑ l : Fin m, if k = l then 0 else ∑ π : Equiv.Perm (Fin m), g (π i) (π j) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with hkl
    · simp
    · exact sum_pair_positions g hkl hij
  simp only [h1, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [h2]
  have h3 : ∀ (c : ℝ) (k : Fin m), (∑ l, if k = l then 0 else c) = (m - 1) * c := fun c k => by
    have e : ∀ l, (if k = l then 0 else c) = c - if k = l then c else 0 := fun l => by split_ifs <;> ring
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [h3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The sum of `D` over the pairs of a layer at the positions `f`, summed over all orders. -/
theorem sum_pairSum (D : ι → ι → ℝ) (t : Fin m → ι) {i j : Fin m} (hij : i ≠ j) : ∀ (b : ℕ) (f : Fin b → Fin m),
    Function.Injective f → ∑ π : Equiv.Perm (Fin m), pairSum D b (fun k => t (π (f k))) =
      ((b / 2 : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin m), D (t (π i)) (t (π j))
  | 0, _, _ => by simp [pairSum]
  | 1, _, _ => by simp [pairSum]
  | b + 2, f, hf => by
    have h1 := sum_pairSum D t hij b (fun k => f k.succ.succ) fun k l hkl => by simpa using hf hkl
    have h2 : f 0 ≠ f 1 := fun h0 => by simpa [Fin.ext_iff] using hf h0
    have h3 := sum_pair_positions (fun k l => D (t k) (t l)) h2 hij
    show ∑ π : Equiv.Perm (Fin m), (D (t (π (f 0))) (t (π (f 1))) + pairSum D b fun k => t (π (f k.succ.succ))) = _
    rw [sum_add_distrib, h1, h3, Nat.add_div_right b two_pos]
    push_cast
    ring

variable {P : Finset ι → V →ₗ[ℂ] V} (h : RegionProj P)
include h

/-- **The loss of norm of a random matching** is at most `m / 2` times the loss of a random pair. -/
theorem sum_defect_le (t : Fin (m + 2) ↪ ι) (x : V) :
    (m + 2).factorial * ‖x‖ ^ 2 - ∑ π : Equiv.Perm (Fin (m + 2)), ‖pairLayer P (m + 2) (t ∘ π) x‖ ^ 2 ≤
      ((m : ℝ) + 2) / 2 * ((m + 2).factorial * ‖x‖ ^ 2 -
        ∑ π : Equiv.Perm (Fin (m + 2)), ‖P {t (π 0), t (π 1)} x‖ ^ 2) := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have hc : ∑ _π : Equiv.Perm (Fin (m + 2)), ‖x‖ ^ 2 = (m + 2).factorial * ‖x‖ ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h1 := sum_le_sum fun π (_ : π ∈ (univ : Finset (Equiv.Perm (Fin (m + 2))))) =>
    defect_le h (m + 2) (t ∘ π) (t.injective.comp π.injective) x
  have h2 := sum_pairSum (fun i j => ‖x‖ ^ 2 - ‖P {i, j} x‖ ^ 2) t h01 (m + 2) id Function.injective_id
  have h3 : 0 ≤ ∑ π : Equiv.Perm (Fin (m + 2)), (‖x‖ ^ 2 - ‖P {t (π 0), t (π 1)} x‖ ^ 2) := sum_nonneg fun π _ =>
    sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (h.norm_le _ _) 2)
  have h4 : (((m + 2) / 2 : ℕ) : ℝ) ≤ ((m : ℝ) + 2) / 2 := by
    have := @Nat.cast_div_le ℝ _ _ _ (m + 2) 2
    push_cast at this ⊢
    exact this
  rw [← hc, ← sum_sub_distrib, ← sum_sub_distrib]
  exact (h1.trans h2.le).trans (mul_le_mul_of_nonneg_right h4 h3)

omit h in
/-- **The pairs after the first one.** The first pair is a random pair, and the others are a random matching of the
other `m` sites. -/
theorem sum_layer_le_of_tail {c : ℝ} (hm : AvgLe P m c) (t : Fin (m + 2) ↪ ι) (x : V) :
    ∑ π : Equiv.Perm (Fin (m + 2)), ‖pairLayer P (m + 2) (t ∘ π) x‖ ^ 2 ≤
      c * ∑ π : Equiv.Perm (Fin (m + 2)), ‖P {t (π 0), t (π 1)} x‖ ^ 2 +
        (1 - c) * ∑ π : Equiv.Perm (Fin (m + 2)),
          ‖P (univ.map t \ {t (π 0), t (π 1)}) (P {t (π 0), t (π 1)} x)‖ ^ 2 := by
  -- a permutation of the positions `2, …, m + 1`
  let ext : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2)) := fun ρ =>
    Equiv.Perm.decomposeFin.symm (0, Equiv.Perm.decomposeFin.symm (0, ρ))
  have e0 : ∀ ρ, ext ρ 0 = 0 := fun ρ => by simp [ext]
  have e1 : ∀ ρ, ext ρ 1 = 1 := fun ρ => by
    show ext ρ (Fin.succ 0) = 1
    simp [ext]
  have e2 : ∀ ρ i, ext ρ i.succ.succ = (ρ i).succ.succ := fun ρ i => by simp [ext]
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  -- the average over the permutations of the tail
  have h1 : (m.factorial : ℝ) * ∑ π : Equiv.Perm (Fin (m + 2)), ‖pairLayer P (m + 2) (t ∘ π) x‖ ^ 2 =
      ∑ π : Equiv.Perm (Fin (m + 2)), ∑ ρ : Equiv.Perm (Fin m), ‖pairLayer P (m + 2) (t ∘ (π * ext ρ : Equiv.Perm _)) x‖ ^ 2 := by
    rw [sum_comm]
    have : ∀ ρ : Equiv.Perm (Fin m), ∑ π : Equiv.Perm (Fin (m + 2)),
        ‖pairLayer P (m + 2) (t ∘ (π * ext ρ : Equiv.Perm _)) x‖ ^ 2 =
          ∑ π : Equiv.Perm (Fin (m + 2)), ‖pairLayer P (m + 2) (t ∘ π) x‖ ^ 2 := fun ρ =>
      Equiv.sum_comp (Equiv.mulRight (ext ρ)) fun π : Equiv.Perm (Fin (m + 2)) => ‖pairLayer P (m + 2) (t ∘ π) x‖ ^ 2
    simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∀ π : Equiv.Perm (Fin (m + 2)),
      ∑ ρ : Equiv.Perm (Fin m), ‖pairLayer P (m + 2) (t ∘ (π * ext ρ : Equiv.Perm _)) x‖ ^ 2 ≤
        m.factorial * (c * ‖P {t (π 0), t (π 1)} x‖ ^ 2 +
          (1 - c) * ‖P (univ.map t \ {t (π 0), t (π 1)}) (P {t (π 0), t (π 1)} x)‖ ^ 2) := by
    intro π
    let s : Fin m ↪ ι := ⟨fun i => t (π i.succ.succ), fun i j hij => by simpa using hij⟩
    have hs : univ.map s = univ.map t \ {t (π 0), t (π 1)} := by
      ext a
      simp only [mem_map, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨⟨_, rfl⟩, ?_⟩
        show ¬ (t (π i.succ.succ) = t (π 0) ∨ t (π i.succ.succ) = t (π 1))
        simp [Fin.ext_iff]
      · rintro ⟨⟨k, rfl⟩, hk⟩
        obtain ⟨i, rfl⟩ := π.surjective k
        push Not at hk
        have hi0 : i ≠ 0 := fun h0 => hk.1 (by rw [h0])
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi0
        have hi1 : i ≠ 0 := fun h0 => hk.2 (by rw [h0]; rfl)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi1
        exact ⟨i, rfl⟩
    have h3 := hm s (P {t (π 0), t (π 1)} x)
    rw [hs] at h3
    refine le_trans (le_of_eq (sum_congr rfl fun ρ _ => ?_)) h3
    show ‖pairLayer P m (fun i => t ((π * ext ρ) i.succ.succ)) (P {t ((π * ext ρ) 0), t ((π * ext ρ) 1)} x)‖ ^ 2 = _
    simp only [Equiv.Perm.mul_apply, e0, e1, e2]
    rfl
  have h4 := h1.le.trans (sum_le_sum fun π _ => h2 π)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h4
  exact le_of_mul_le_mul_left h4 hfac

end Orders

end StrongKDesign

end
