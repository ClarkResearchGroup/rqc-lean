import Misc.Designs.Sharpenings.WeakAdditiveSharp.PairsCoverCount

/-!
# Random pairs without one-site gates: the untouched set

The lists of `T` random pairs of the `n` sites whose untouched sites are exactly those outside the range of `s` are the images
under `s` of the lists of `T` pairs of `N` sites that touch every site. Both laws are uniform, so a mean over the first lists
is a mean over the second ones, times the probability that all pairs lie in the range of `s`.

## Main results

* `mean_mapEdge`: the mean of a function that vanishes on the lists with a pair outside the range of `s`.
* `untouched_map_eq_iff`: the image of a list leaves exactly the sites outside the range untouched if and only if the list
  touches every site.
* **`StrongDesign.WeakPairs.listRestriction`**: the statement `ListRestriction`.
-/

open Finset

noncomputable section

namespace StrongDesign.WeakPairs.Cover

open StrongKDesign

variable {n N : ℕ}

theorem mapEdge_inj (s : Fin N ↪ Fin n) : Function.Injective (mapEdge s) := by
  intro e e' h
  have h1 := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (s.injective (congrArg Prod.fst h1)) (s.injective (congrArg Prod.snd h1)))

/-- A sum over the pairs of `n` sites whose terms vanish outside the range of `s`. -/
theorem sum_mapEdge (s : Fin N ↪ Fin n) (F : Edge n → ℝ) (h : ∀ e, (∀ e', mapEdge s e' ≠ e) → F e = 0) :
    ∑ e, F e = ∑ e' : Edge N, F (mapEdge s e') := by
  have h1 : ∑ e ∈ univ.map ⟨mapEdge s, mapEdge_inj s⟩, F e = ∑ e, F e := by
    refine sum_subset (subset_univ _) fun e _ he => h e fun e' h2 => he ?_
    exact mem_map.2 ⟨e', mem_univ _, h2⟩
  exact h1.symm.trans (sum_map univ ⟨mapEdge s, mapEdge_inj s⟩ F)

/-- The uniform weight of a pair in the range. -/
theorem unifW_mapEdge (hN : 2 ≤ N) (s : Fin N ↪ Fin n) (e' : Edge N) :
    unifW n (mapEdge s e') = (N : ℝ) * (N - 1) / ((n : ℝ) * (n - 1)) * unifW N e' := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) * (N - 1) ≠ 0 :=
    (mul_pos (by linarith only [hN']) (by linarith only [hN']) : (0 : ℝ) < (N : ℝ) * (N - 1)).ne'
  have h2 : ∀ a b : ℝ, a ≠ 0 → 1 / b = a / b * (1 / a) := fun a b ha => by
    rw [mul_one_div, div_right_comm, div_self ha]
  exact h2 _ _ h1

/-- **The mean of a function that vanishes on the lists with a pair outside the range of `s`.** -/
theorem mean_mapEdge (hN : 2 ≤ N) (s : Fin N ↪ Fin n) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1)
    (h0' : ∀ e, 0 ≤ unifW N e) (h1' : ∑ e, unifW N e = 1) (k : ℕ) :
    ∀ f : List (Edge n) → ℝ, (∀ S, (∃ e ∈ S, ∀ e', mapEdge s e' ≠ e) → f S = 0) →
      (randomEdges (unifW n) h0 h1 k).mean f = ((N : ℝ) * (N - 1) / ((n : ℝ) * (n - 1))) ^ k *
        (randomEdges (unifW N) h0' h1' k).mean fun S => f (S.map (mapEdge s)) := by
  induction k with
  | zero =>
    intro f _
    have h2 := mean_pairs_zero h0' h1' fun S => f (S.map (mapEdge s))
    refine (mean_pairs_zero h0 h1 f).trans ?_
    rw [pow_zero, one_mul]
    exact h2.symm
  | succ k ih =>
    intro f hf
    have hW := unifW_mapEdge (n := n) hN s
    rw [mean_pairs_succ, mean_pairs_succ]
    generalize (N : ℝ) * (N - 1) / ((n : ℝ) * (n - 1)) = ρ at hW ih ⊢
    change ∑ e : Edge n, unifW n e * (randomEdges (unifW n) h0 h1 k).mean (fun S => f (e :: S)) =
      ρ ^ (k + 1) * ∑ e' : Edge N, unifW N e' *
        (randomEdges (unifW N) h0' h1' k).mean fun S => f ((e' :: S).map (mapEdge s))
    rw [sum_mapEdge s, mul_sum]
    · refine sum_congr rfl fun e' _ => ?_
      have h2 : (randomEdges (unifW n) h0 h1 k).mean (fun S => f (mapEdge s e' :: S)) =
          ρ ^ k * (randomEdges (unifW N) h0' h1' k).mean fun S => f (mapEdge s e' :: S.map (mapEdge s)) := by
        refine ih (fun S => f (mapEdge s e' :: S)) fun S hS => ?_
        obtain ⟨e, he, h3⟩ := hS
        exact hf _ ⟨e, List.mem_cons_of_mem _ he, h3⟩
      have h3 : (randomEdges (unifW N) h0' h1' k).mean (fun S => f ((e' :: S).map (mapEdge s))) =
          (randomEdges (unifW N) h0' h1' k).mean fun S => f (mapEdge s e' :: S.map (mapEdge s)) := rfl
      rw [h2, hW e', h3, pow_succ]
      ring
    · intro e he
      have h2 : (randomEdges (unifW n) h0 h1 k).mean (fun S => f (e :: S)) =
          (randomEdges (unifW n) h0 h1 k).mean fun _ => (0 : ℝ) :=
        congrArg (randomEdges (unifW n) h0 h1 k).mean
          (funext fun S => hf _ ⟨e, List.mem_cons_self, he⟩)
      rw [h2, RandomSchedule.mean_const, mul_zero]

/-- The range of `s`, as a finite set. -/
theorem mem_range_map (s : Fin N ↪ Fin n) (k : Fin n) : k ∈ (univ.map s)ᶜ ↔ ∀ i, s i ≠ k := by
  rw [mem_compl, mem_map]
  exact ⟨fun h i hi => h ⟨i, mem_univ _, hi⟩, fun h ⟨i, _, hi⟩ => h i hi⟩

/-- A list with a pair outside the range touches a site outside the range. -/
theorem untouched_ne_of_not_range (s : Fin N ↪ Fin n) {S : List (Edge n)}
    (h : ∃ e ∈ S, ∀ e', mapEdge s e' ≠ e) : untouched S ≠ (univ.map s)ᶜ := by
  intro hS
  obtain ⟨e, he, h2⟩ := h
  have h3 : ∀ k : Fin n, (e.1.1 = k ∨ e.1.2 = k) → ∃ i, s i = k := by
    intro k hk
    by_contra h4
    have h5 : k ∈ untouched S := by
      rw [hS, mem_range_map]
      exact fun i hi => h4 ⟨i, hi⟩
    have h6 := mem_unt.1 h5 e he
    exact hk.elim h6.1 h6.2
  obtain ⟨i, hi⟩ := h3 e.1.1 (Or.inl rfl)
  obtain ⟨j, hj⟩ := h3 e.1.2 (Or.inr rfl)
  have hij : i ≠ j := by
    rintro rfl
    exact e.2 (hi.symm.trans hj)
  exact h2 ⟨(i, j), hij⟩ (Subtype.ext (Prod.ext hi hj))

theorem untouched_map_eq_iff (s : Fin N ↪ Fin n) (S : List (Edge N)) :
    untouched (S.map (mapEdge s)) = (univ.map s)ᶜ ↔ untouched S = ∅ := by
  have hmem : ∀ k : Fin n, k ∈ untouched (S.map (mapEdge s)) ↔ ∀ e' ∈ S, s e'.1.1 ≠ k ∧ s e'.1.2 ≠ k := by
    intro k
    rw [mem_unt]
    constructor
    · exact fun h e' he' => h (mapEdge s e') (List.mem_map.2 ⟨e', he', rfl⟩)
    · intro h e he
      obtain ⟨e', he', h2⟩ := List.mem_map.1 he
      rw [← h2]
      exact h e' he'
  constructor
  · intro h
    refine eq_empty_iff_forall_notMem.2 fun i hi => ?_
    have h2 : s i ∈ untouched (S.map (mapEdge s)) := by
      refine (hmem (s i)).2 fun e' he' => ?_
      have h3 := mem_unt.1 hi e' he'
      exact ⟨fun h4 => h3.1 (s.injective h4), fun h4 => h3.2 (s.injective h4)⟩
    rw [h, mem_range_map] at h2
    exact h2 i rfl
  · intro h
    ext k
    rw [mem_range_map, hmem]
    constructor
    · intro h2 i hi
      have h3 : i ∈ untouched S := by
        refine mem_unt.2 fun e' he' => ?_
        have h4 := h2 e' he'
        exact ⟨fun h5 => h4.1 ((congrArg (fun j => s j) h5).trans hi), fun h5 => h4.2 ((congrArg (fun j => s j) h5).trans hi)⟩
      rw [h] at h3
      exact absurd h3 (notMem_empty i)
    · exact fun h2 e' _ => ⟨h2 _, h2 _⟩

end StrongDesign.WeakPairs.Cover

namespace StrongDesign.WeakPairs

open StrongKDesign

/-- **The untouched set.** The lists of random pairs whose untouched sites are exactly those outside the range of `s` are the
images of the lists of random pairs of `N` sites that touch every site. -/
theorem listRestriction : ListRestriction := by
  intro n N T s h0 h1 h0' h1' hN f
  have h2 := Cover.mean_mapEdge hN s h0 h1 h0' h1' T (fun S => if untouched S = (univ.map s)ᶜ then f S else 0)
    fun S hS => ite_eq_right (Cover.untouched_ne_of_not_range s hS)
  refine h2.trans (congrArg (fun x => ((N : ℝ) * (N - 1) / ((n : ℝ) * (n - 1))) ^ T * x) ?_)
  refine congrArg (randomEdges (unifW N) h0' h1' T).mean (funext fun S => ?_)
  by_cases hS : untouched S = ∅
  · exact (ite_eq_left ((Cover.untouched_map_eq_iff s S).2 hS)).trans (ite_eq_left hS).symm
  · exact (ite_eq_right fun h => hS ((Cover.untouched_map_eq_iff s S).1 h)).trans (ite_eq_right hS).symm

end StrongDesign.WeakPairs

end
