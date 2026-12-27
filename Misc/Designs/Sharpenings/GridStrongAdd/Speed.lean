import Misc.Designs.Sharpenings.GridStrongAdd.Moves

/-!
# The speed of the support along the diagonals of the grid

The mean distance that the support of a one-site operator reaches in `n` layers, in all directions with given signs at
once, is `speed q D σ * n` up to `o(n)`, for all signs, all grids, all first layers and all starts far from the sides.

## Main results

* `lo_le`, `le_hi`: the mean reach of `n` layers lies between `lo q D σ n` and `hi q D σ n`.
* `tendsto_lo`: `lo q D σ n / n` tends to `speed q D σ`, because `lo` is superadditive.
* `tendsto_hi`: so does `hi q D σ n / n`. The chain from any start occupies a site with prescribed parities of the
  coordinates after at most `4 D` layers with a probability that does not depend on `n`, and from there the mean
  reach is the one of any other start (`EM_move`).
* `speed_le`: the speed is at most `1 / D`.
* `isFrontSpeed_fwd`, `isFrontSpeed_back`: the speeds of brickwork and of reversed brickwork.
-/

open Finset

noncomputable section

namespace StrongDesign.GridFront

open GridSpeed (dig cnt miss siteLag_le_of_tiles)
open GridWeak (slab box)

variable {n q L D : ℕ} {σ : ℕ → Fin D × Fin 2}

/-! ## The mean reach of one start -/

private theorem near_of_cone {a m : ℕ} {φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D))} (h : InCone σ a m φ)
    {u x : Fin (L ^ D)} (hx : x ∈ φ {u}) (i : Fin D) : dig x i ≤ dig u i + m ∧ dig u i ≤ dig x i + m := by
  obtain ⟨y, hy, h1⟩ := h {u} x hx
  rw [mem_singleton.1 hy] at h1
  have h2 := h1 i
  have h3 := cnt_le σ a m i
  exact ⟨by omega, by omega⟩

private theorem sign_cast (s : ℤˣ) : ((s : ℤ) : ℝ) = 1 ∨ ((s : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or s with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

private theorem neg_le_of_near (ε : Fin D → ℤˣ) {m : ℕ} {u x : Fin (L ^ D)} {i : Fin D}
    (h : dig x i ≤ dig u i + m ∧ dig u i ≤ dig x i + m) :
    -(m : ℝ) ≤ (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i) := by
  have h1 : (dig x i : ℝ) ≤ dig u i + m := by exact_mod_cast h.1
  have h2 : (dig u i : ℝ) ≤ dig x i + m := by exact_mod_cast h.2
  rcases sign_cast (ε i) with h3 | h3
  · rw [h3]
    linarith only [h2]
  · rw [h3]
    linarith only [h1]

private theorem abs_EM_le (hq : 1 ≤ q) (hD : 1 ≤ D) (ε : Fin D → ℤˣ) (a m : ℕ) (u : Fin (L ^ D)) :
    |EM q σ ε a m u| ≤ m := by
  have h : ∀ φ : Finset (Fin (L ^ D)) → Finset (Fin (L ^ D)),
      (∀ T : Finset (Fin (L ^ D)), T.Nonempty → (φ T).Nonempty) → InCone σ a m φ → |reach ε u (φ {u})| ≤ m :=
    fun φ hne hc => abs_reach_le hD ε (hne _ (singleton_nonempty u)) fun x hx i => near_of_cone hc hx i
  have h1 : suppEx q (slab L D σ a m) (fun _ => -(m : ℝ)) ≤
      suppEx q (slab L D σ a m) fun φ => reach ε u (φ {u}) :=
    suppEx_mono_cone hq σ a m fun φ _ hne hc => (abs_le.1 (h φ hne hc)).1
  have h2 : suppEx q (slab L D σ a m) (fun φ => reach ε u (φ {u})) ≤
      suppEx q (slab L D σ a m) fun _ => (m : ℝ) :=
    suppEx_mono_cone hq σ a m fun φ _ hne hc => (abs_le.1 (h φ hne hc)).2
  rw [suppEx_const] at h1 h2
  exact abs_le.2 ⟨h1, h2⟩

/-- All directions together advance by at most one step per layer. -/
private theorem EM_le_div (hq : 1 ≤ q) (hD : 1 ≤ D) (ε : Fin D → ℤˣ) (a m : ℕ) (u : Fin (L ^ D)) :
    EM q σ ε a m u ≤ (m : ℝ) / D := by
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have h1 : suppEx q (slab L D σ a m) (fun φ => reach ε u (φ {u})) ≤
      suppEx q (slab L D σ a m) fun _ => (m : ℝ) / D := by
    refine suppEx_mono_cone hq σ a m fun φ _ hne hc => ?_
    obtain ⟨x, hx, hr⟩ :=
      (le_reach_iff (ε := ε) (u := u) (r := reach ε u (φ {u})) hD (hne _ (singleton_nonempty u))).1 le_rfl
    obtain ⟨y, hy, hc'⟩ := hc {u} x hx
    rw [mem_singleton.1 hy] at hc'
    have h2 : ∀ i ∈ (univ : Finset (Fin D)), reach ε u (φ {u}) ≤ (cnt σ a m i : ℝ) := by
      intro i _
      have h3 := hr i
      have h4 : (dig x i : ℝ) ≤ dig u i + cnt σ a m i := by exact_mod_cast (hc' i).1
      have h5 : (dig u i : ℝ) ≤ dig x i + cnt σ a m i := by exact_mod_cast (hc' i).2
      rcases sign_cast (ε i) with h6 | h6
      · rw [h6] at h3
        linarith only [h3, h4]
      · rw [h6] at h3
        linarith only [h3, h5]
    have h7 : ∑ _i : Fin D, reach ε u (φ {u}) ≤ ∑ i : Fin D, (cnt σ a m i : ℝ) := sum_le_sum h2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, sum_cnt] at h7
    rw [le_div_iff₀ hD0]
    linarith only [h7]
  rw [suppEx_const] at h1
  exact h1

/-- Continue from one of the occupied sites. -/
private theorem add_EM_le (hq : 1 ≤ q) (hD : 1 ≤ D) (ε : Fin D → ℤˣ) (a m : ℕ) {u x : Fin (L ^ D)}
    {A : Finset (Fin (L ^ D))} (hx : x ∈ A) {r : ℝ}
    (hr : ∀ i, r ≤ (((ε i : ℤˣ) : ℤ) : ℝ) * ((dig x i : ℝ) - dig u i)) :
    r + EM q σ ε a m x ≤ suppEx q (slab L D σ a m) fun φ => reach ε u (φ A) := by
  have h1 : suppEx q (slab L D σ a m) (fun φ => r + reach ε x (φ {x})) ≤
      suppEx q (slab L D σ a m) fun φ => reach ε u (φ A) := by
    refine suppEx_mono_cone hq σ a m fun φ hφ hne _ => ?_
    have h2 : (φ {x}).Nonempty := hne _ (singleton_nonempty x)
    have h3 : r ≤ reach ε u {x} := (le_reach_iff hD (singleton_nonempty x)).2 ⟨x, mem_singleton_self x, hr⟩
    obtain ⟨y, hy, h4⟩ :=
      (le_reach_iff (ε := ε) (u := u) (r := reach ε u {x}) hD (singleton_nonempty x)).1 le_rfl
    rw [mem_singleton.1 hy] at h4
    have h5 := reach_comp hD hφ (mem_singleton_self x) h4 h2
    have h6 : reach ε u (φ {x}) ≤ reach ε u (φ A) := reach_mono hD ε u h2 (hφ (singleton_subset_iff.2 hx))
    change r + reach ε x (φ {x}) ≤ reach ε u (φ A)
    linarith only [h3, h5, h6]
  rw [suppEx_add, suppEx_const] at h1
  exact h1

/-- The layers `a + n, …, a + n + m - 1` act first, then the layers `a, …, a + n - 1`. -/
private theorem EM_add (hq : 1 ≤ q) (hD : 1 ≤ D) {ε : Fin D → ℤˣ} {a m n : ℕ} {u : Fin (L ^ D)} {c : ℝ}
    (h : ∀ x : Fin (L ^ D), (∀ i, dig x i ≤ dig u i + m ∧ dig u i ≤ dig x i + m) → c ≤ EM q σ ε a n x) :
    EM q σ ε (a + n) m u + c ≤ EM q σ ε a (n + m) u := by
  have h1 : suppEx q (slab L D σ (a + n) m) (fun φ => reach ε u (φ {u}) + c) ≤
      suppEx q (slab L D σ a (n + m)) fun φ => reach ε u (φ {u}) := by
    rw [slab_add L σ a n m, suppEx_append]
    refine suppEx_mono_cone hq σ (a + n) m fun φ _ hne hc => ?_
    obtain ⟨x, hx, hr⟩ :=
      (le_reach_iff (ε := ε) (u := u) (r := reach ε u (φ {u})) hD (hne _ (singleton_nonempty u))).1 le_rfl
    have h2 := add_EM_le (σ := σ) hq hD ε a n hx hr
    have h3 := h x fun i => near_of_cone hc hx i
    change reach ε u (φ {u}) + c ≤ suppEx q (slab L D σ a n) fun φ' => reach ε u (φ' (φ {u}))
    linarith only [h2, h3]
  rw [suppEx_add, suppEx_const] at h1
  exact h1

/-! ## The smallest and the largest mean reach -/

/-- The mean reaches of `n` layers from all starts far from the sides, for all signs, all grids and all first layers. -/
def means (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (n : ℕ) : Set ℝ :=
  {r | ∃ (L : ℕ) (ε : Fin D → ℤˣ) (a : ℕ) (u : Fin (L ^ D)), Deep n u ∧ r = EM q σ ε a n u}

/-- The smallest mean reach. -/
def lo (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (n : ℕ) : ℝ := sInf (means q D σ n)

/-- The largest mean reach. -/
def hi (q D : ℕ) (σ : ℕ → Fin D × Fin 2) (n : ℕ) : ℝ := sSup (means q D σ n)

theorem lo_le (hq : 1 ≤ q) (hD : 1 ≤ D) {m a : ℕ} {ε : Fin D → ℤˣ} {u : Fin (L ^ D)} (hu : Deep m u) :
    lo q D σ m ≤ EM q σ ε a m u := by
  have hb : BddBelow (means q D σ m) := by
    refine ⟨-(m : ℝ), fun r hr => ?_⟩
    obtain ⟨L', ε', a', u', -, rfl⟩ := hr
    exact (abs_le.1 (abs_EM_le hq hD ε' a' m u')).1
  exact csInf_le hb ⟨L, ε, a, u, hu, rfl⟩

theorem le_hi (hq : 1 ≤ q) (hD : 1 ≤ D) {m a : ℕ} {ε : Fin D → ℤˣ} {u : Fin (L ^ D)} (hu : Deep m u) :
    EM q σ ε a m u ≤ hi q D σ m := by
  have hb : BddAbove (means q D σ m) := by
    refine ⟨(m : ℝ), fun r hr => ?_⟩
    obtain ⟨L', ε', a', u', -, rfl⟩ := hr
    exact (abs_le.1 (abs_EM_le hq hD ε' a' m u')).2
  exact le_csSup hb ⟨L, ε, a, u, hu, rfl⟩

private theorem deep_centre (D n : ℕ) : Deep n (gridCentre D n) := by
  intro i
  have h1 : finFunctionFinEquiv.symm (gridCentre D n) = fun _ => (⟨n, by omega⟩ : Fin (2 * n + 1)) :=
    Equiv.symm_apply_apply _ _
  have h2 := congrArg (fun f : Fin D → Fin (2 * n + 1) => (f i : ℕ)) h1
  have h3 : dig (gridCentre D n) i = n := (GridSpeed.dig_eq (gridCentre D n) i).trans h2
  rw [h3]
  exact ⟨le_rfl, by omega⟩

private theorem means_nonempty (q : ℕ) (σ : ℕ → Fin D × Fin 2) (m : ℕ) : (means q D σ m).Nonempty :=
  ⟨_, 2 * m + 1, 1, 0, gridCentre D m, deep_centre D m, rfl⟩

private theorem le_lo {m : ℕ} {c : ℝ} (h : ∀ (L : ℕ) (ε : Fin D → ℤˣ) (a : ℕ) (u : Fin (L ^ D)), Deep m u →
    c ≤ EM q σ ε a m u) : c ≤ lo q D σ m := by
  change c ≤ sInf (means q D σ m)
  refine le_csInf (means_nonempty q σ m) fun r hr => ?_
  obtain ⟨L, ε, a, u, hu, rfl⟩ := hr
  exact h L ε a u hu

private theorem hi_le {m : ℕ} {c : ℝ} (h : ∀ (L : ℕ) (ε : Fin D → ℤˣ) (a : ℕ) (u : Fin (L ^ D)), Deep m u →
    EM q σ ε a m u ≤ c) : hi q D σ m ≤ c := by
  change sSup (means q D σ m) ≤ c
  refine csSup_le (means_nonempty q σ m) fun r hr => ?_
  obtain ⟨L, ε, a, u, hu, rfl⟩ := hr
  exact h L ε a u hu

private theorem lo_le_self (hq : 1 ≤ q) (hD : 1 ≤ D) (σ : ℕ → Fin D × Fin 2) (m : ℕ) : lo q D σ m ≤ m :=
  (lo_le (σ := σ) (a := 0) (ε := 1) hq hD (deep_centre D m)).trans (abs_le.1 (abs_EM_le hq hD 1 0 m _)).2

private theorem lo_le_hi (hq : 1 ≤ q) (hD : 1 ≤ D) (σ : ℕ → Fin D × Fin 2) (m : ℕ) : lo q D σ m ≤ hi q D σ m :=
  (lo_le (σ := σ) (a := 0) (ε := 1) hq hD (deep_centre D m)).trans (le_hi hq hD (deep_centre D m))

private theorem lo_add (hq : 1 ≤ q) (hD : 1 ≤ D) (σ : ℕ → Fin D × Fin 2) (m n : ℕ) :
    lo q D σ n + lo q D σ m ≤ lo q D σ (m + n) := by
  refine le_lo fun L ε a u hu => ?_
  have hun : Deep n u := fun i => by
    have h := hu i
    exact ⟨by omega, by omega⟩
  have h1 : lo q D σ n ≤ EM q σ ε (a + m) n u := lo_le hq hD hun
  have h2 : EM q σ ε (a + m) n u + lo q D σ m ≤ EM q σ ε a (m + n) u := by
    refine EM_add hq hD fun x hx => lo_le hq hD fun i => ?_
    have h := hu i
    have h' := hx i
    exact ⟨by omega, by omega⟩
  linarith only [h1, h2]

/-! ## The speed -/

/-- The speed of the support along the diagonals. -/
def speed (q D : ℕ) (σ : ℕ → Fin D × Fin 2) : ℝ := Filter.limUnder Filter.atTop fun n : ℕ => lo q D σ n / n

theorem tendsto_lo (hq : 1 ≤ q) (hD : 1 ≤ D) (σ : ℕ → Fin D × Fin 2) :
    Filter.Tendsto (fun n : ℕ => lo q D σ n / n) Filter.atTop (nhds (speed q D σ)) := by
  have hsub : Subadditive fun n : ℕ => -lo q D σ n := fun m n => by
    have h := lo_add hq hD σ m n
    change -lo q D σ (m + n) ≤ -lo q D σ m + -lo q D σ n
    linarith only [h]
  have hbdd : BddBelow (Set.range fun n : ℕ => -lo q D σ n / (n : ℝ)) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change (-1 : ℝ) ≤ -lo q D σ n / (n : ℝ)
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · rw [h0, Nat.cast_zero, div_zero]
      norm_num
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rw [le_div_iff₀ hn0]
      linarith only [lo_le_self hq hD σ n]
  have h' : Filter.Tendsto (fun n : ℕ => lo q D σ n / (n : ℝ)) Filter.atTop (nhds (-hsub.lim)) :=
    (hsub.tendsto_lim hbdd).neg.congr fun n => by
      ring
  have h1 : speed q D σ = -hsub.lim := Filter.Tendsto.limUnder_eq h'
  rw [h1]
  exact h'

/-! ## A site with prescribed parities -/

private theorem miss_le_one (hq : 1 ≤ q) (S : List (Edge n)) (T V : Finset (Fin n)) : miss q S T V ≤ 1 := by
  have h : miss q S T V ≤ suppEx q S fun _ => (1 : ℝ) := by
    unfold miss
    refine suppEx_mono_nested hq S fun φ _ _ => ?_
    split_ifs <;> norm_num
  rw [suppEx_const] at h
  exact h

private theorem slab_succ (L : ℕ) (σ : ℕ → Fin D × Fin 2) (a m : ℕ) :
    slab L D σ a (m + 1) = slab L D σ a m ++ brickLayer L D (σ (a + m)).1 (σ (a + m)).2 := by
  unfold slab
  rw [List.range'_concat, one_mul, List.flatMap_append, List.flatMap_singleton]

/-- Follow the end of each gate that has the prescribed parity. -/
private theorem exists_parity (hq : 1 ≤ q) (σ : ℕ → Fin D × Fin 2) (π : Fin D → Fin 2) (a m : ℕ) (x : Fin (L ^ D))
    (hx : Deep m x) : ∃ y : Fin (L ^ D),
      (∀ i, ((∃ k < m, (σ (a + k)).1 = i) ∨ dig x i % 2 = (π i).1) → dig y i % 2 = (π i).1) ∧
      (∀ i, dig y i ≤ dig x i + m ∧ dig x i ≤ dig y i + m) ∧
      miss q (slab L D σ a m) {x} {y} ≤ 1 - coefA q ^ m := by
  induction m generalizing x with
  | zero =>
    refine ⟨x, fun i h => h.resolve_left fun ⟨k, hk, _⟩ => Nat.not_lt_zero k hk,
      fun i => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩, ?_⟩
    have hm : Graphical.Meets (id ({x} : Finset (Fin (L ^ D)))) {x} :=
      ⟨x, mem_singleton_self x, mem_singleton_self x⟩
    have h1 : miss q ([] : List (Edge (L ^ D))) {x} {x} = 0 := by
      unfold miss
      rw [suppEx_nil]
      exact ite_eq_left hm
    have h2 : (1 : ℝ) - coefA q ^ 0 = 0 := by rw [pow_zero, sub_self]
    rw [h2]
    exact h1.le
  | succ m ih =>
    rcases hip : σ (a + m) with ⟨i, p⟩
    have hG : GridSpeed.IsBrick (i, p) (brickLayer L D i p) :=
      ⟨GridDBrick.brickLayer_pairwise i p, fun _ => Iff.rfl⟩
    have hxi := hx i
    rcases GridSpeed.gate_or_idle hG x with ⟨e, he, hxe, -, e2, e3⟩ | ⟨-, h | h⟩
    · -- `z` is the end of the gate with the prescribed parity
      obtain ⟨z, hz, hz1, hz2⟩ : ∃ z, (z = e.1.1 ∨ z = e.1.2) ∧ dig z i % 2 = (π i).1 ∧
          ∀ j, j ≠ i → dig z j = dig x j := by
        by_cases h : dig e.1.1 i % 2 = (π i).1
        · exact ⟨e.1.1, Or.inl rfl, h, fun j hj => (e3 j hj).1⟩
        · refine ⟨e.1.2, Or.inr rfl, ?_, fun j hj => (e3 j hj).2⟩
          have hp := (π i).2
          omega
      have hz3 : ∀ j, dig z j ≤ dig x j + 1 ∧ dig x j ≤ dig z j + 1 := by
        intro j
        by_cases hj : j = i
        · have hx' : dig x i = dig e.1.1 i ∨ dig x i = dig e.1.2 i :=
            hxe.imp (fun h => by rw [h]) fun h => by rw [h]
          have hz' : dig z i = dig e.1.1 i ∨ dig z i = dig e.1.2 i :=
            hz.imp (fun h => by rw [h]) fun h => by rw [h]
          rw [hj]
          exact ⟨by omega, by omega⟩
        · have h := hz2 j hj
          exact ⟨by omega, by omega⟩
      have hzD : Deep m z := fun j => by
        have h1 := hx j
        have h2 := hz3 j
        exact ⟨by omega, by omega⟩
      obtain ⟨y, y1, y2, y3⟩ := ih z hzD
      refine ⟨y, fun j hj => y1 j ?_, fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · exact Or.inr (by rw [hji]; exact hz1)
        · rcases hj with ⟨k, hk, hkj⟩ | hj
          · refine Or.inl ⟨k, lt_of_le_of_ne (by omega) fun hkm => ?_, hkj⟩
            rw [hkm, hip] at hkj
            exact hji hkj.symm
          · exact Or.inr (by rw [hz2 j hji]; exact hj)
      · have h1 := y2 j
        have h2 := hz3 j
        exact ⟨by omega, by omega⟩
      · have h1 : suppEx q (brickLayer L D i p) (fun φ => miss q (slab L D σ a m) (φ {x}) {y}) ≤
            coefA q * miss q (slab L D σ a m) {e.1.1, e.1.2} {y} + coefB q * miss q (slab L D σ a m) {e.1.1} {y} +
              coefB q * miss q (slab L D σ a m) {e.1.2} {y} :=
          GridSpeed.suppEx_touch (f := fun T => miss q (slab L D σ a m) T {y}) hq hxe _ hG.1 he
            (GridSpeed.miss_antitone hq (slab L D σ a m) {y})
        have hsub : ({z} : Finset (Fin (L ^ D))) ⊆ {e.1.1, e.1.2} := by
          refine singleton_subset_iff.2 ?_
          rcases hz with h | h
          · rw [h]
            exact mem_insert_self _ _
          · rw [h]
            exact mem_insert_of_mem (mem_singleton_self _)
        have h2 : miss q (slab L D σ a m) {e.1.1, e.1.2} {y} ≤ miss q (slab L D σ a m) {z} {y} :=
          GridSpeed.miss_antitone hq (slab L D σ a m) {y} hsub
        have a1 := mul_le_mul_of_nonneg_left (h2.trans y3) (Graphical.coefA_nonneg hq)
        have a2 := mul_le_mul_of_nonneg_left (miss_le_one hq (slab L D σ a m) {e.1.1} {y}) (Graphical.coefB_nonneg q)
        have a3 := mul_le_mul_of_nonneg_left (miss_le_one hq (slab L D σ a m) {e.1.2} {y}) (Graphical.coefB_nonneg q)
        have a4 := Graphical.coefA_add_two_coefB q
        rw [slab_succ, hip, GridSpeed.miss_append]
        refine h1.trans ?_
        rw [pow_succ]
        linarith only [a1, a2, a3, a4]
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)

/-! ## The largest mean reach is not much larger than the smallest -/

private theorem exists_shift (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) (a b : ℕ) :
    ∃ s < 2 * D, ∀ k, σ (a + s + k) = σ (b + k) := by
  have h1 : a % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
  have h2 : b % (2 * D) < 2 * D := Nat.mod_lt _ (by omega)
  have h3 := Nat.div_add_mod a (2 * D)
  have h4 := Nat.div_add_mod b (2 * D)
  have h5 : ∀ k, σ (b + k) = σ (b % (2 * D) + k) := fun k => by
    rw [show b + k = b % (2 * D) + k + 2 * D * (b / (2 * D)) by omega]
    exact GridDBrick.order_periodic hσ _ _
  by_cases hc : a % (2 * D) ≤ b % (2 * D)
  · refine ⟨b % (2 * D) - a % (2 * D), by omega, fun k => ?_⟩
    rw [h5 k, show a + (b % (2 * D) - a % (2 * D)) + k = b % (2 * D) + k + 2 * D * (a / (2 * D)) by omega]
    exact GridDBrick.order_periodic hσ _ _
  · refine ⟨b % (2 * D) + 2 * D - a % (2 * D), by omega, fun k => ?_⟩
    rw [h5 k, show a + (b % (2 * D) + 2 * D - a % (2 * D)) + k = b % (2 * D) + k + 2 * D * (a / (2 * D) + 1) by
      rw [mul_add, mul_one]; omega]
    exact GridDBrick.order_periodic hσ _ _

/-- Any start `u'` is almost as good as any other start `u`. The `n + 4 D` layers from `a'` act in this order: `m`
layers that lead to a site `y` with the parities of `u`, then `n` layers of the types of `b, …, b + n - 1`, then `s`
layers, where `m + s = 4 D`. -/
private theorem le_EM_of_deep (hq : 1 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) {n L' : ℕ} {ε ε' : Fin D → ℤˣ}
    {b a' : ℕ} {u : Fin (L ^ D)} {u' : Fin (L' ^ D)} (hu : Deep n u) (hu' : Deep (n + 4 * D) u') :
    lo q D σ n + coefA q ^ (4 * D) * (EM q σ ε b n u - lo q D σ n) - 4 * D ≤ EM q σ ε' a' (n + 4 * D) u' := by
  classical
  obtain ⟨s, hs, hsσ⟩ := exists_shift hD hσ a' b
  obtain ⟨m, hm⟩ : ∃ m, m = 4 * D - s := ⟨_, rfl⟩
  have hm1 : s + n + m = n + 4 * D := by omega
  -- the parities of the site `y`
  have hπ : ∀ i, ∃ p : Fin 2, (ε' i * ε i = 1 → p.1 = dig u i % 2) ∧ (ε' i * ε i = -1 → p.1 ≠ dig u i % 2) := by
    intro i
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (ε' i * ε i) with h | h
    · exact ⟨⟨dig u i % 2, by omega⟩, fun _ => rfl, fun h' => absurd (h.symm.trans h') hne⟩
    · refine ⟨⟨1 - dig u i % 2, by omega⟩, fun h' => absurd (h'.symm.trans h) hne, fun _ => ?_⟩
      change 1 - dig u i % 2 ≠ dig u i % 2
      omega
  choose π hπ1 hπ2 using hπ
  have hu1 : Deep m u' := fun i => by
    have h := hu' i
    exact ⟨by omega, by omega⟩
  obtain ⟨y, y1, y2, y3⟩ := exists_parity hq σ π (a' + (s + n)) m u' hu1
  have hy : ∀ i, dig y i % 2 = (π i).1 := fun i => by
    obtain ⟨k, hk, hk'⟩ := GridSpeed.exists_layer hσ (a' + (s + n)) (i, 0)
    exact y1 i (Or.inl ⟨k, by omega, by rw [hk']⟩)
  have hdeep : ∀ x : Fin (L' ^ D), (∀ i, dig x i ≤ dig u' i + m ∧ dig u' i ≤ dig x i + m) → Deep n x := by
    intro x hx i
    have h1 := hu' i
    have h2 := hx i
    exact ⟨by omega, by omega⟩
  obtain ⟨E, hE⟩ : ∃ E, E = EM q σ ε b n u := ⟨_, rfl⟩
  have hEy : EM q σ ε' (a' + s) n y = E := by
    have h1 : EM q σ (fun i => ε' i * ε i * ε i) (a' + s) n y = EM q σ ε b n u :=
      EM_move hq hD (hdeep y y2) hu (fun i => ε' i * ε i) ε
        (fun i => ⟨fun h => (hy i).trans (hπ1 i h), fun h h' => hπ2 i h ((hy i).symm.trans h')⟩) fun k _ => hsσ k
    have h2 : (fun i => ε' i * ε i * ε i) = ε' := funext fun i => by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    exact (congrArg (fun δ => EM q σ δ (a' + s) n y) h2.symm).trans (h1.trans hE.symm)
  have hsplit : slab L' D σ a' (n + 4 * D) = slab L' D σ a' (s + n) ++ slab L' D σ (a' + (s + n)) m := by
    rw [← hm1]
    exact slab_add L' σ a' (s + n) m
  have h1 : suppEx q (slab L' D σ (a' + (s + n)) m) (fun φ => (E - 4 * D) -
      (E - lo q D σ n) * (if Graphical.Meets (φ {u'}) {y} then (0 : ℝ) else 1)) ≤
        EM q σ ε' a' (n + 4 * D) u' := by
    unfold EM
    rw [hsplit, suppEx_append]
    refine suppEx_mono_cone hq σ (a' + (s + n)) m fun φ _ hne hc => ?_
    change _ ≤ suppEx q (slab L' D σ a' (s + n)) fun φ' => reach ε' u' (φ' (φ {u'}))
    have hx : ∀ x ∈ φ {u'}, EM q σ ε' (a' + s) n x - 4 * D ≤
        suppEx q (slab L' D σ a' (s + n)) fun φ' => reach ε' u' (φ' (φ {u'})) := by
      intro x hx
      have h1 := add_EM_le (σ := σ) hq hD ε' a' (s + n) hx fun i => neg_le_of_near ε' (near_of_cone hc hx i)
      have h2 : EM q σ ε' (a' + s) n x + -(s : ℝ) ≤ EM q σ ε' a' (s + n) x :=
        EM_add hq hD fun z _ => (abs_le.1 (abs_EM_le hq hD ε' a' s z)).1
      have h3 : (m : ℝ) + s = 4 * D := by exact_mod_cast (by omega : m + s = 4 * D)
      linarith only [h1, h2, h3]
    by_cases hy' : Graphical.Meets (φ {u'}) {y}
    · have h4 := hx y ((Graphical.meets_singleton _ _).1 hy')
      rw [hEy] at h4
      rw [ite_eq_left hy']
      linarith only [h4]
    · obtain ⟨x, hxφ⟩ := hne {u'} (singleton_nonempty u')
      have h4 := hx x hxφ
      have h5 : lo q D σ n ≤ EM q σ ε' (a' + s) n x := lo_le hq hD (hdeep x fun i => near_of_cone hc hxφ i)
      rw [ite_eq_right hy']
      linarith only [h4, h5]
  have h2 : suppEx q (slab L' D σ (a' + (s + n)) m) (fun φ => (E - 4 * D) -
      (E - lo q D σ n) * (if Graphical.Meets (φ {u'}) {y} then (0 : ℝ) else 1)) =
        (E - 4 * D) - (E - lo q D σ n) * miss q (slab L' D σ (a' + (s + n)) m) {u'} {y} := by
    unfold miss
    rw [suppEx_sub, suppEx_const, suppEx_const_mul]
  rw [h2] at h1
  have h5 : lo q D σ n ≤ E := by
    rw [hE]
    exact lo_le hq hD hu
  have hA := Graphical.coefA_nonneg hq
  have hA1 : coefA q ≤ 1 := by
    linarith only [Graphical.coefA_add_two_coefB q, Graphical.coefB_nonneg q]
  have h6 : coefA q ^ (4 * D) ≤ coefA q ^ m := pow_le_pow_of_le_one hA hA1 (by omega)
  have h7 : miss q (slab L' D σ (a' + (s + n)) m) {u'} {y} ≤ 1 - coefA q ^ (4 * D) :=
    y3.trans (by linarith only [h6])
  have h8 := mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 h5)
  rw [← hE]
  linarith only [h1, h8]

private theorem coefA_pos (hq : 2 ≤ q) : 0 < coefA q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold coefA
  exact div_pos (by nlinarith only [h]) (by positivity)

private theorem hi_step (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) (n : ℕ) {c : ℝ}
    (hc : c = coefA q ^ (4 * D)) :
    lo q D σ n + c * (hi q D σ n - lo q D σ n) - 4 * D ≤ lo q D σ (n + 4 * D) := by
  have hc0 : 0 < c := by
    rw [hc]
    exact pow_pos (coefA_pos hq) _
  refine le_lo fun L' ε' a' u' hu' => ?_
  obtain ⟨M, hM⟩ : ∃ M, M = EM q σ ε' a' (n + 4 * D) u' := ⟨_, rfl⟩
  rw [← hM]
  obtain ⟨X, hX⟩ : ∃ X, X = (M - lo q D σ n + 4 * D) / c := ⟨_, rfl⟩
  have h1 : hi q D σ n ≤ X + lo q D σ n := hi_le fun L ε b u hu => by
    have h := le_EM_of_deep (q := q) (ε := ε) (ε' := ε') (b := b) (a' := a') (by omega) hD hσ hu hu'
    rw [← hc, ← hM] at h
    rw [← sub_le_iff_le_add, hX, le_div_iff₀ hc0]
    linarith only [h]
  have h2 : X * c = M - lo q D σ n + 4 * D := by
    rw [hX]
    exact div_mul_cancel₀ _ hc0.ne'
  have h3 := mul_le_mul_of_nonneg_right h1 hc0.le
  linarith only [h2, h3]

theorem tendsto_hi (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) :
    Filter.Tendsto (fun n : ℕ => hi q D σ n / n) Filter.atTop (nhds (speed q D σ)) := by
  have hq1 : 1 ≤ q := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = coefA q ^ (4 * D) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact pow_pos (coefA_pos hq) _
  have hl := tendsto_lo hq1 hD σ
  have hl' : Filter.Tendsto (fun n : ℕ => lo q D σ (n + 4 * D) / ((n + 4 * D : ℕ) : ℝ)) Filter.atTop
      (nhds (speed q D σ)) :=
    (Filter.tendsto_add_atTop_iff_nat (f := fun n : ℕ => lo q D σ n / (n : ℝ)) (4 * D)).2 hl
  have h8 := tendsto_const_div_atTop_nhds_zero_nat (8 * D : ℝ)
  have hU := hl.add (((hl'.sub hl).add h8).div_const c)
  rw [show speed q D σ + (speed q D σ - speed q D σ + 0) / c = speed q D σ by simp] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hU
    (Filter.Eventually.of_forall fun n => div_le_div_of_nonneg_right (lo_le_hi hq1 hD σ n) (Nat.cast_nonneg n))
    ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_)
  change hi q D σ n / (n : ℝ) ≤ lo q D σ n / (n : ℝ) +
    (lo q D σ (n + 4 * D) / ((n + 4 * D : ℕ) : ℝ) - lo q D σ n / (n : ℝ) + 8 * D / (n : ℝ)) / c
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hs := hi_step hq hD hσ n hc
  have h1 := lo_le_self hq1 hD σ (n + 4 * D)
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((n + 4 * D : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN' : N = n + 4 * D := by exact_mod_cast hN
  have hN0 : 0 < N := by linarith only [hN', hn0, hD0]
  rw [← hN] at h1 ⊢
  -- `n` times the quotients
  obtain ⟨t, ht⟩ : ∃ t, t = lo q D σ (n + 4 * D) / N := ⟨_, rfl⟩
  obtain ⟨l, hl0⟩ : ∃ l, l = lo q D σ n / (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = hi q D σ n / (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 8 * D / (n : ℝ) := ⟨_, rfl⟩
  rw [← ht, ← hl0, ← hx, ← hκ]
  have e1 : t * N = lo q D σ (n + 4 * D) := by
    rw [ht]
    exact div_mul_cancel₀ _ hN0.ne'
  have e2 : l * n = lo q D σ n := by
    rw [hl0]
    exact div_mul_cancel₀ _ hn0.ne'
  have e3 : x * n = hi q D σ n := by
    rw [hx]
    exact div_mul_cancel₀ _ hn0.ne'
  have e4 : κ * n = 8 * D := by
    rw [hκ]
    exact div_mul_cancel₀ _ hn0.ne'
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hN0]
    exact h1
  have h5 : c * (x - l) * n ≤ (t - l + κ) * n := by
    rw [← e1, ← e2, ← e3, hN'] at hs
    have h6 := mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ 4 * D by linarith only [hD0])
    linarith only [hs, h6, e4]
  have h7 := le_of_mul_le_mul_right h5 hn0
  have h9 : x - l ≤ (t - l + κ) / c := by
    rw [le_div_iff₀ hc0]
    linarith only [h7]
  linarith only [h9]

theorem speed_le (hq : 1 ≤ q) (hD : 1 ≤ D) (σ : ℕ → Fin D × Fin 2) : speed q D σ ≤ 1 / D := by
  refine le_of_tendsto' (tendsto_lo hq hD σ) fun n => ?_
  change lo q D σ n / (n : ℝ) ≤ 1 / (D : ℝ)
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have h1 : lo q D σ n ≤ (n : ℝ) / D :=
    (lo_le (a := 0) (ε := 1) hq hD (deep_centre D n)).trans (EM_le_div hq hD 1 0 n _)
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h2 : (1 : ℝ) / D * n = (n : ℝ) / D := by ring
    rw [div_le_iff₀ hn0, h2]
    exact h1

/-! ## The speed of the statement -/

private theorem frontMean_eq (S : List (Edge ((2 * n + 1) ^ D))) : frontMean q D n S =
    suppEx q S fun φ => reach 1 (gridCentre D n) (φ {gridCentre D n}) := by
  have h1 : frontMean q D n S = suppEx q S fun φ => gridReach (gridCentre D n) (φ {gridCentre D n}) :=
    Graphical.suppKernel_sum q S.get {gridCentre D n} (gridReach (gridCentre D n))
  exact h1.trans (congrArg (suppEx q S) (funext fun φ => gridReach_eq _ _))

private theorem tendsto_centre (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) (a : ℕ → ℕ) :
    Filter.Tendsto (fun n : ℕ => EM q σ 1 (a n) n (gridCentre D n) / (n : ℝ)) Filter.atTop
      (nhds (speed q D σ)) := by
  have hq1 : 1 ≤ q := by omega
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_lo hq1 hD σ) (tendsto_hi hq hD hσ)
    (fun n => div_le_div_of_nonneg_right (lo_le hq1 hD (deep_centre D n)) (Nat.cast_nonneg n))
    fun n => div_le_div_of_nonneg_right (le_hi hq1 hD (deep_centre D n)) (Nat.cast_nonneg n)

theorem isFrontSpeed_fwd (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) :
    IsFrontSpeed q D (fun n => brickwork (2 * n + 1) D n σ) (speed q D σ) := by
  have h : ∀ n : ℕ, EM q σ 1 0 n (gridCentre D n) = frontMean q D n (brickwork (2 * n + 1) D n σ) := fun n => by
    rw [frontMean_eq, brickwork_eq_slab]
    rfl
  exact (tendsto_centre hq hD hσ fun _ => 0).congr fun n => congrArg (fun r : ℝ => r / (n : ℝ)) (h n)

theorem isFrontSpeed_back (hq : 2 ≤ q) (hD : 1 ≤ D) (hσ : IsBrickOrder D σ) :
    IsFrontSpeed q D (fun n => (brickwork (2 * n + 1) D n σ).reverse) (speed q D (backOrder D σ)) := by
  have h : ∀ n : ℕ, EM q (backOrder D σ) 1 ((2 * D - 1) * (n - 1)) n (gridCentre D n) =
      frontMean q D n (brickwork (2 * n + 1) D n σ).reverse := fun n => by
    rw [frontMean_eq, suppEx_reverse q (2 * n + 1) hD hσ n]
    rfl
  exact (tendsto_centre hq hD (isBrickOrder_back hσ) fun n => (2 * D - 1) * (n - 1)).congr
    fun n => congrArg (fun r : ℝ => r / (n : ℝ)) (h n)

end StrongDesign.GridFront

end
