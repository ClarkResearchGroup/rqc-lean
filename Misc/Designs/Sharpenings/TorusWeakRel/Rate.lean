import Misc.Designs.Sharpenings.TorusWeakRel.Values

/-!
# The decay rate of the set process on the infinite grid

`supWeight q σ T` is the largest weight that a finite set can keep over `T` layers, and `decayRate q σ` is the infimum
of its `N`-th roots at `T = N`, over all whole numbers `N / (2 D)` of periods.

* `decayRate_pos`, `decayRate_lt_one`: the rate is strictly between `0` and `1`. A set of at most two sites keeps the
  fraction `(q/(q² + 1))²` in each layer, and four layers cost every set a factor `4/5`.
* `rate_pow_le_sup`, `exists_sup_le`: `supWeight` is at least `decayRate ^ (T + 2 D)`, and at most `C β ^ T` for every
  `β` above the rate.
* `isDecayRate_decayRate`: the rate is the limit in the definition `IsDecayRate`.

The upper estimate holds because `supWeight` is submultiplicative over whole periods (`supWeight_add_le`).
-/

open Finset

noncomputable section

namespace StrongDesign.TorusWeak

open Filter Topology
open StrongKDesign (layerStep setWeight)

/-! ## Powers and roots -/

private theorem le_root {x s : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : N ≠ 0) (h : x ^ N ≤ s) : x ≤ s ^ (1 / (N : ℝ)) := by
  rw [one_div]
  exact (Real.pow_rpow_inv_natCast hx hN).symm.trans_le
    (Real.rpow_le_rpow (pow_nonneg hx N) h (inv_nonneg.2 (Nat.cast_nonneg N)))

private theorem root_le {x s : ℝ} {N : ℕ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hN : N ≠ 0) (h : s ≤ x ^ N) :
    s ^ (1 / (N : ℝ)) ≤ x := by
  rw [one_div]
  exact (Real.rpow_le_rpow hs h (inv_nonneg.2 (Nat.cast_nonneg N))).trans_eq (Real.pow_rpow_inv_natCast hx hN)

private theorem root_pow {s : ℝ} {N : ℕ} (hs : 0 ≤ s) (hN : N ≠ 0) : (s ^ (1 / (N : ℝ))) ^ N = s := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hs hN

/-- A constant factor is absorbed by a larger base. -/
private theorem const_mul_pow_le (C : ℝ) {x μ : ℝ} (hx : 0 < x) (hμ : x < μ) :
    ∃ T : ℕ, ∀ t, T ≤ t → C * x ^ t ≤ μ ^ t := by
  have h1 : 1 < μ / x := (one_lt_div hx).2 hμ
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt C h1
  refine ⟨T, fun t ht => ?_⟩
  have h2 : C ≤ (μ / x) ^ t := hT.le.trans (pow_le_pow_right₀ h1.le ht)
  calc C * x ^ t ≤ (μ / x) ^ t * x ^ t := mul_le_mul_of_nonneg_right h2 (pow_nonneg hx.le t)
    _ = μ ^ t := by rw [← mul_pow, div_mul_cancel₀ _ hx.ne']

/-! ## Sets of at most two sites -/

section Small

variable {V : Type} [DecidableEq V]

/-- In one layer a set of at most two sites keeps the weight `c²` on such sets. -/
private theorem step_low {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (p : V → V) {f : Finset V → ℝ} {m : ℝ}
    (hf0 : ∀ A, 0 ≤ f A) (hm : 0 ≤ m) (hf : ∀ A : Finset V, A.Nonempty → A.card ≤ 2 → m ≤ f A) {A : Finset V}
    (hA : A.Nonempty) (hA2 : A.card ≤ 2) : c ^ 2 * m ≤ layerStep c p f A := by
  have hsub : cf p A ⊆ A := filter_subset _ _
  obtain ⟨S, hS, h2⟩ : ∃ S ∈ (cf p A).powerset, m ≤ f ((A \ cf p A) ∪ S ∪ S.image p) := by
    by_cases h : A ⊆ cf p A
    · obtain ⟨x, hx⟩ := hA
      have e1 : A \ cf p A = ∅ := sdiff_eq_empty_iff_subset.2 h
      have e : (A \ cf p A) ∪ {x} ∪ ({x} : Finset V).image p = ({x} : Finset V) ∪ {p x} := by
        rw [e1, empty_union, image_singleton]
      have h3 : (({x} : Finset V) ∪ {p x}).card ≤ 2 :=
        (card_union_le ({x} : Finset V) {p x}).trans (by simp)
      have h4 : (({x} : Finset V) ∪ {p x}).Nonempty := ⟨x, mem_union_left _ (mem_singleton_self x)⟩
      exact ⟨{x}, mem_powerset.2 (singleton_subset_iff.2 (h hx)), (hf _ h4 h3).trans_eq (congrArg f e.symm)⟩
    · have e : (A \ cf p A) ∪ ∅ ∪ (∅ : Finset V).image p = A \ cf p A := by
        rw [image_empty, union_empty, union_empty]
      have h3 : (A \ cf p A).card ≤ 2 := (card_le_card sdiff_subset).trans hA2
      exact ⟨∅, mem_powerset.2 (empty_subset _), (hf _ (sdiff_nonempty.2 h) h3).trans_eq (congrArg f e.symm)⟩
  have h1 : c ^ 2 ≤ c ^ (cf p A).card := pow_le_pow_of_le_one hc hc1 ((card_le_card hsub).trans hA2)
  rw [step_eq]
  calc c ^ 2 * m ≤ c ^ (cf p A).card * f ((A \ cf p A) ∪ S ∪ S.image p) :=
        mul_le_mul h1 h2 hm (pow_nonneg hc _)
    _ ≤ c ^ (cf p A).card * ∑ S ∈ (cf p A).powerset, f ((A \ cf p A) ∪ S ∪ S.image p) :=
        mul_le_mul_of_nonneg_left (single_le_sum (f := fun S => f ((A \ cf p A) ∪ S ∪ S.image p))
          (fun _ _ => hf0 _) hS) (pow_nonneg hc _)

private theorem run_low {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (ps : List (V → V)) :
    ∀ A : Finset V, A.Nonempty → A.card ≤ 2 → (c ^ 2) ^ ps.length ≤ run c ps ne A := by
  induction ps with
  | nil =>
    intro A hA _
    have h1 : ne A = 1 := ite_eq_right hA.ne_empty
    show (c ^ 2) ^ 0 ≤ ne A
    exact ((pow_zero _).trans h1.symm).le
  | cons p ps ih =>
    intro A hA hA2
    show (c ^ 2) ^ (ps.length + 1) ≤ layerStep c p (run c ps ne) A
    rw [pow_succ']
    exact step_low hc hc1 p (run_nonneg hc ps ne_nonneg) (pow_nonneg (sq_nonneg c) _) ih hA hA2

end Small

/-! ## The largest weight -/

/-- The largest weight that a finite set can keep over `T` layers. -/
def supWeight (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) (T : ℕ) : ℝ := ⨆ A, setWeight q σ T A

/-- The rate per layer. It is the limit of the definition `IsDecayRate`, written as an infimum over whole periods. -/
def decayRate (q : ℕ) {D : ℕ} (σ : ℕ → Fin D × Fin 2) : ℝ :=
  ⨅ P : ℕ, supWeight q σ (2 * D * (P + 1)) ^ (1 / ((2 * D * (P + 1) : ℕ) : ℝ))

section Rate

variable {q D : ℕ} {σ : ℕ → Fin D × Fin 2}

private theorem two_hop_le_one (hq : 2 ≤ q) : 2 * hop q ≤ 1 := (two_hop_le hq).trans (by norm_num)

private theorem setWeight_le_one (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) (T : ℕ) (A : Finset (Fin D → ℤ)) :
    setWeight q σ T A ≤ 1 := by
  rw [setWeight_eq]
  exact (run_ne_le (hop_pos hq).le (two_hop_le_one hq) (dirs σ 0 T) A).trans (ne_le_one A)

theorem setWeight_le_sup (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) (T : ℕ) (A : Finset (Fin D → ℤ)) :
    setWeight q σ T A ≤ supWeight q σ T := by
  have hb : BddAbove (Set.range fun A => setWeight q σ T A) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact setWeight_le_one hq σ T B
  exact le_ciSup hb A

private theorem supWeight_nonneg (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) (T : ℕ) : 0 ≤ supWeight q σ T := by
  refine le_trans ?_ (setWeight_le_sup hq σ T ∅)
  rw [setWeight_eq]
  exact run_nonneg (hop_pos hq).le (dirs σ 0 T) ne_nonneg ∅

private theorem supWeight_le_one (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) (T : ℕ) : supWeight q σ T ≤ 1 :=
  ciSup_le fun A => setWeight_le_one hq σ T A

private theorem supWeight_mono (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) {T N : ℕ} (h : T ≤ N) :
    supWeight q σ N ≤ supWeight q σ T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ciSup_le fun A => ?_
  have h1 := run_ne_append_le (hop_pos hq).le (two_hop_le_one hq) (dirs σ 0 T) (dirs σ (0 + T) m) A
  rw [← dirs_add, ← setWeight_eq, ← setWeight_eq] at h1
  exact h1.trans (setWeight_le_sup hq σ T A)

/-- Whole periods can be split off. -/
private theorem supWeight_add_le (hq : 2 ≤ q) (hσ : Paired D σ) (k T : ℕ) :
    supWeight q σ (2 * D * k + T) ≤ supWeight q σ T * supWeight q σ (2 * D * k) := by
  refine ciSup_le fun A => ?_
  have hB : ∀ B, run (hop q) (dirs σ 0 T) ne B ≤ supWeight q σ T := fun B =>
    (congrFun (setWeight_eq q σ T) B).symm.trans_le (setWeight_le_sup hq σ T B)
  have h1 := run_ne_mul_le (hop_pos hq).le (dirs σ 0 (2 * D * k)) (dirs σ 0 T) hB A
  have e : dirs σ 0 (2 * D * k) ++ dirs σ 0 T = dirs σ 0 (2 * D * k + T) := by
    rw [dirs_add σ 0 (2 * D * k) T, Nat.zero_add (2 * D * k), dirs_period hσ k T]
  rw [e, ← setWeight_eq, ← setWeight_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (setWeight_le_sup hq σ _ A) (supWeight_nonneg hq σ T))

private theorem pow_le_supWeight (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) (T : ℕ) :
    (hop q ^ 2) ^ T ≤ supWeight q σ T := by
  have h1 : hop q ≤ 1 := by linarith only [two_hop_le_one hq, hop_pos hq]
  have h2 := run_low (hop_pos hq).le h1 (dirs σ 0 T) {(0 : Fin D → ℤ)} (singleton_nonempty _)
    ((card_singleton _).trans_le one_le_two)
  rw [length_dirs, ← setWeight_eq] at h2
  exact h2.trans (setWeight_le_sup hq σ T _)

private theorem supWeight_le (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {T : ℕ} (hT : 4 ≤ T) :
    supWeight q σ T ≤ 4 / 5 := by
  refine ciSup_le fun A => ?_
  rw [setWeight_eq]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h0 : ne (∅ : Finset (Fin D → ℤ)) = 0 := ite_eq_left rfl
    rw [run_empty, h0]
    norm_num
  · obtain ⟨i, -⟩ : ∃ i : Fin D, i.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
    have h1 : run (hop q) (dirs σ 0 T) ne A ≤ run (hop q) (dirs σ 0 T) (fun _ => 1) A :=
      run_mono (hop_pos hq).le (dirs σ 0 T) (fun B => ne_le_one B) A
    have h2 := mass_le hq hD hσ hT i A
    have h3 : 0 < vals i A := Finset.card_pos.2 (hA.image _)
    have h4 : (2 * hop q) ^ vals i A ≤ 2 * hop q :=
      pow_le_of_le_one (mul_nonneg zero_le_two (hop_pos hq).le) (two_hop_le_one hq) h3.ne'
    exact h1.trans (h2.trans (h4.trans (two_hop_le hq)))

/-! ## The rate -/

private theorem period_ne_zero (hD : 2 ≤ D) (P : ℕ) : 2 * D * (P + 1) ≠ 0 :=
  Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero P)

private theorem decayRate_le_root (hq : 2 ≤ q) (σ : ℕ → Fin D × Fin 2) (P : ℕ) :
    decayRate q σ ≤ supWeight q σ (2 * D * (P + 1)) ^ (1 / ((2 * D * (P + 1) : ℕ) : ℝ)) := by
  have hb : BddBelow (Set.range fun P : ℕ =>
      supWeight q σ (2 * D * (P + 1)) ^ (1 / ((2 * D * (P + 1) : ℕ) : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact Real.rpow_nonneg (supWeight_nonneg hq σ _) _
  exact ciInf_le hb P

theorem decayRate_pos (hq : 2 ≤ q) (hD : 2 ≤ D) (_hσ : Paired D σ) : 0 < decayRate q σ := by
  have h : hop q ^ 2 ≤ decayRate q σ := by
    refine le_ciInf fun P => ?_
    exact le_root (sq_nonneg _) (period_ne_zero hD P) (pow_le_supWeight hq σ _)
  exact (pow_pos (hop_pos hq) 2).trans_le h

theorem decayRate_lt_one (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) : decayRate q σ < 1 := by
  have h0 := decayRate_le_root hq σ 0
  have h4 : 4 ≤ 2 * D * (0 + 1) := by omega
  have h1 : supWeight q σ (2 * D * (0 + 1)) < 1 := (supWeight_le hq hD hσ h4).trans_lt (by norm_num)
  have h2 : (0 : ℝ) < ((2 * D * (0 + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  exact h0.trans_lt (Real.rpow_lt_one (supWeight_nonneg hq σ _) h1 (one_div_pos.2 h2))

theorem rate_pow_le_sup (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) (T : ℕ) :
    decayRate q σ ^ (T + 2 * D) ≤ supWeight q σ T := by
  have hb0 := (decayRate_pos hq hD hσ).le
  -- `N = 2 D (P + 1)` layers with `T ≤ N ≤ T + 2 D`
  obtain ⟨P, h1, h2⟩ : ∃ P, T ≤ 2 * D * (P + 1) ∧ 2 * D * P ≤ T :=
    ⟨T / (2 * D), (Nat.lt_mul_div_succ T (by omega : 0 < 2 * D)).le, Nat.mul_div_le T (2 * D)⟩
  have h3 : 2 * D * (P + 1) ≤ T + 2 * D := (Nat.mul_succ (2 * D) P).le.trans (Nat.add_le_add_right h2 _)
  calc decayRate q σ ^ (T + 2 * D) ≤ decayRate q σ ^ (2 * D * (P + 1)) :=
        pow_le_pow_of_le_one hb0 (decayRate_lt_one hq hD hσ).le h3
    _ ≤ (supWeight q σ (2 * D * (P + 1)) ^ (1 / ((2 * D * (P + 1) : ℕ) : ℝ))) ^ (2 * D * (P + 1)) :=
        pow_le_pow_left₀ hb0 (decayRate_le_root hq σ P) _
    _ = supWeight q σ (2 * D * (P + 1)) := root_pow (supWeight_nonneg hq σ _) (period_ne_zero hD P)
    _ ≤ supWeight q σ T := supWeight_mono hq σ h1

theorem exists_sup_le (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) {β : ℝ} (hβ : decayRate q σ < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, supWeight q σ T ≤ C * β ^ T := by
  have hβ0 : 0 < β := (decayRate_pos hq hD hσ).trans hβ
  rcases le_or_gt 1 β with h1 | h1
  · refine ⟨1, one_pos, fun T => ?_⟩
    rw [one_mul]
    exact (supWeight_le_one hq σ T).trans (one_le_pow₀ h1)
  -- `N` layers, a whole number of periods, after which the weight is at most `β ^ N`
  obtain ⟨P, hP⟩ : ∃ P : ℕ, supWeight q σ (2 * D * (P + 1)) ^ (1 / ((2 * D * (P + 1) : ℕ) : ℝ)) < β := by
    by_contra h
    have h2 : β ≤ decayRate q σ := by
      refine le_ciInf fun P => ?_
      exact not_lt.1 fun h' => h ⟨P, h'⟩
    exact absurd hβ (not_lt.2 h2)
  have hs : supWeight q σ (2 * D * (P + 1)) ≤ β ^ (2 * D * (P + 1)) :=
    (root_pow (supWeight_nonneg hq σ _) (period_ne_zero hD P)).symm.trans_le
      (pow_le_pow_left₀ (Real.rpow_nonneg (supWeight_nonneg hq σ _) _) hP.le _)
  have hadd := supWeight_add_le hq hσ (P + 1)
  have hN0 := Nat.pos_of_ne_zero (period_ne_zero hD P)
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * D * (P + 1) := ⟨_, rfl⟩
  rw [← hN] at hs hadd hN0
  have key : ∀ m r : ℕ, supWeight q σ (N * m + r) ≤ (β ^ N) ^ m := by
    intro m
    induction m with
    | zero =>
      intro r
      rw [pow_zero]
      exact supWeight_le_one hq σ _
    | succ m ih =>
      intro r
      rw [show N * (m + 1) + r = N + (N * m + r) by ring, pow_succ]
      exact (hadd _).trans (mul_le_mul (ih r) hs (supWeight_nonneg hq σ N) (pow_nonneg (pow_nonneg hβ0.le N) m))
  have hβN : 0 < β ^ N := pow_pos hβ0 N
  refine ⟨(β ^ N)⁻¹, inv_pos.2 hβN, fun T => ?_⟩
  have h2 := key (T / N) (T % N)
  rw [Nat.div_add_mod] at h2
  rw [inv_mul_eq_div, le_div_iff₀ hβN]
  calc supWeight q σ T * β ^ N ≤ (β ^ N) ^ (T / N) * β ^ N := mul_le_mul_of_nonneg_right h2 hβN.le
    _ = β ^ (N * (T / N + 1)) := by rw [← pow_succ, ← pow_mul]
    _ ≤ β ^ T := pow_le_pow_of_le_one hβ0.le h1.le (Nat.lt_mul_div_succ T hN0).le

theorem isDecayRate_decayRate (hq : 2 ≤ q) (hD : 2 ≤ D) (hσ : Paired D σ) :
    StrongKDesign.IsDecayRate q σ (decayRate q σ) := by
  have hb0 := decayRate_pos hq hD hσ
  show Tendsto (fun T : ℕ => supWeight q σ T ^ (1 / (T : ℝ))) atTop (𝓝 (decayRate q σ))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ν, h1, h2⟩ := exists_between (max_lt ha hb0)
    have hν0 : 0 < ν := (le_max_right a 0).trans_lt h1
    have hbD : 0 < decayRate q σ ^ (2 * D) := pow_pos hb0 _
    obtain ⟨T, hT⟩ := const_mul_pow_le (decayRate q σ ^ (2 * D))⁻¹ hν0 h2
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
    have h3 : ν ^ t ≤ decayRate q σ ^ (t + 2 * D) := by
      rw [Nat.add_comm t (2 * D), pow_add]
      exact (inv_mul_le_iff₀ hbD).1 (hT t ((le_max_left T 1).trans ht))
    have h4 : ν ≤ supWeight q σ t ^ (1 / (t : ℝ)) :=
      le_root hν0.le (by omega) (h3.trans (rate_pow_le_sup hq hD hσ t))
    exact ((le_max_left a 0).trans_lt h1).trans_le h4
  · obtain ⟨μ, h1, h2⟩ := exists_between ha
    obtain ⟨β, h3, h4⟩ := exists_between h1
    have hβ0 : 0 < β := hb0.trans h3
    obtain ⟨C, -, hC⟩ := exists_sup_le hq hD hσ h3
    obtain ⟨T, hT⟩ := const_mul_pow_le C hβ0 h4
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
    have h5 : supWeight q σ t ^ (1 / (t : ℝ)) ≤ μ :=
      root_le (supWeight_nonneg hq σ t) (hβ0.trans h4).le (by omega)
        ((hC t).trans (hT t ((le_max_left T 1).trans ht)))
    exact h5.trans_lt h2

end Rate

end StrongDesign.TorusWeak

end
