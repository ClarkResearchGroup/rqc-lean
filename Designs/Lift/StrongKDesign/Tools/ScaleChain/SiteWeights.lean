import StrongKDesign.Tools.SetChain.Basic

/-!
# Site weights: products over a set, and the minimal function of a set of sites

`G` is a finite graph, `SetChain.bd G A` the set
of ordered pairs `(x, y)` of adjacent sites with `x ∈ A`, `y ∉ A`, and `lap G f x = ∑_{y ∼ x} (f y − f x)`.

## Main definitions

* `Fb b = b − 1 / b`, and `invF`, its inverse on the positive reals.
* `prodW b A = ∏_{x ∈ A} b x`.
* `minFn G Z η`: the pointwise infimum of all `u : V → [0, 1]` with `u = 1` on `Z` and `lap G u ≤ η` everywhere.

## Main results

* `bd_weight_ge`: if `lap G (Fb ∘ b) ≤ η` with `η` small, then
  `∑_{(x, y) ∈ ∂B} (1 − (lam / 2) (b y + 1 / b x)) ≥ (g₁ / 2) |∂B|` for all `B` with at most `K` sites.
* `minFn_mem`, `minFn_eq_one`, `lap_minFn_le`, `minFn_mono`, `minFn_empty`, `lap_minFn_eq`: the minimal function is
  admissible, monotone in `Z`, and its Laplacian equals `η` where it is positive outside `Z`.
* `card_supp_minFn_le`, `vol_minFn_le`: at most `|Z| + |∂Z| / η` sites have `minFn > 0`, and
  `∑ₓ deg x · minFn x ≤ |supp|² + |Z|² + |∂Z|`.
* `exists_ratio`: the two families of weights that are made from one function `u` differ by a factor `r < 1`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

/-! ### The function `b − 1 / b` and its inverse -/

/-- `b − 1 / b`. -/
def Fb (b : ℝ) : ℝ := b - 1 / b

/-- The inverse of `Fb` on the positive reals. -/
def invF (t : ℝ) : ℝ := (t + √(t ^ 2 + 4)) / 2

theorem Fb_one : Fb 1 = 0 := by norm_num [Fb]

theorem Fb_strictMonoOn : StrictMonoOn Fb (Set.Ioi 0) := by
  intro a ha b _ hab
  have := one_div_lt_one_div_of_lt (Set.mem_Ioi.mp ha) hab
  simp only [Fb]
  linarith

theorem invF_pos (t : ℝ) : 0 < invF t := by
  have h : |t| < √(t ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have := neg_abs_le t
  rw [invF]
  linarith

theorem Fb_invF (t : ℝ) : Fb (invF t) = t := by
  have h := invF_pos t
  have hs : √(t ^ 2 + 4) ^ 2 = t ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hq : invF t ^ 2 = t * invF t + 1 := by
    simp only [invF]
    linear_combination hs / 4
  rw [Fb, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff h.ne']
  linear_combination hq

theorem invF_Fb {b : ℝ} (hb : 0 < b) : invF (Fb b) = b :=
  Fb_strictMonoOn.injOn (Set.mem_Ioi.mpr (invF_pos _)) (Set.mem_Ioi.mpr hb) (Fb_invF _)

theorem invF_strictMono : StrictMono invF := by
  intro s t hst
  rw [← Fb_strictMonoOn.lt_iff_lt (Set.mem_Ioi.mpr (invF_pos s)) (Set.mem_Ioi.mpr (invF_pos t)), Fb_invF,
    Fb_invF]
  exact hst

theorem invF_zero : invF 0 = 1 := by
  rw [← Fb_one, invF_Fb one_pos]

theorem continuous_invF : Continuous invF := by
  unfold invF
  fun_prop

/-- The ratio `b⁻ ≤ (1 − c') b`. -/
theorem exists_ratio {σ β' β : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hβ' : 1 ≤ β') (hβ : β' < β) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      invF (Fb σ + (Fb β' - Fb σ) * u) ≤ r * invF (Fb β * u) := by
  have hFσ : Fb σ < 0 := Fb_one ▸ Fb_strictMonoOn (Set.mem_Ioi.mpr hσ) (Set.mem_Ioi.mpr one_pos) hσ1
  have hFβ : Fb β' < Fb β :=
    Fb_strictMonoOn (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hβ
  have hlt : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Fb σ + (Fb β' - Fb σ) * u < Fb β * u := by
    intro u h0 h1
    rcases h1.lt_or_eq with h | rfl
    · have h2 := mul_neg_of_neg_of_pos hFσ (sub_pos.mpr h)
      have h3 := mul_le_mul_of_nonneg_right hFβ.le h0
      linarith
    · linarith
  have hcont : Continuous fun u : ℝ => invF (Fb σ + (Fb β' - Fb σ) * u) / invF (Fb β * u) :=
    (continuous_invF.comp (by fun_prop)).div (continuous_invF.comp (by fun_prop)) fun u => (invF_pos _).ne'
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨_, div_pos (invF_pos _) (invF_pos _),
    (div_lt_one (invF_pos _)).mpr (invF_strictMono (hlt u₀ hu₀.1 hu₀.2)), fun u h0 h1 => ?_⟩
  exact (div_le_iff₀ (invF_pos _)).mp (hmax (Set.mem_Icc.mpr ⟨h0, h1⟩))

/-! ### Products of site weights -/

variable {V : Type*}

/-- The product of the site weights over a set. -/
def prodW (b : V → ℝ) (A : Finset V) : ℝ := ∏ x ∈ A, b x

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph Laplacian `∑_{y ∼ x} (f y − f x)`. -/
def lap (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ nbr G x, (f y - f x)

theorem lap_eq (f : V → ℝ) (x : V) : lap G f x = ∑ y ∈ nbr G x, f y - (deg G x : ℝ) * f x := by
  rw [lap, sum_sub_distrib, sum_const, nsmul_eq_mul, deg]

theorem lap_const (c : ℝ) (x : V) : lap G (fun _ => c) x = 0 := by
  simp [lap]

section Weights

variable [DecidableEq V]

/-- The edge inequality for the weight `b`: if `lap G (Fb ∘ b) ≤ η` with `η` small, then the sum of
`1 − (lam / 2) (b y + 1 / b x)` over the boundary pairs of a set with at most `K` sites is at least a constant times the
size of the boundary. -/
theorem bd_weight_ge {lam σ β g₁ η c : ℝ} {K : ℕ} {b : V → ℝ} (hlam : 0 ≤ lam) (hη : 0 ≤ η)
    (hg₁ : 0 ≤ g₁)
    (hb : ∀ x, σ ≤ b x ∧ b x ≤ β) (he : ∀ s, σ ≤ s → s ≤ β → g₁ ≤ 1 - lam / 2 * (s + 1 / s))
    (hlap : ∀ x, lap G (fun z => Fb (b z)) x ≤ η) (hηK : lam * K * η ≤ 2 * g₁ * c)
    {B : Finset V} (hB : B.card ≤ K) (hc : c ≤ (bd G B).card) :
    g₁ / 2 * (bd G B).card ≤ ∑ p ∈ bd G B, (1 - lam / 2 * (b p.2 + 1 / b p.1)) := by
  have h1 : ∑ p ∈ bd G B, (g₁ - lam / 4 * (Fb (b p.2) - Fb (b p.1))) ≤
      ∑ p ∈ bd G B, (1 - lam / 2 * (b p.2 + 1 / b p.1)) := by
    refine sum_le_sum fun p _ => ?_
    have hx := he _ (hb p.1).1 (hb p.1).2
    have hy := he _ (hb p.2).1 (hb p.2).2
    simp only [Fb]
    linarith
  have h2 : ∑ p ∈ bd G B, (Fb (b p.2) - Fb (b p.1)) ≤ K * η := by
    rw [← sum_nbr_sub_eq_bd G B fun z => Fb (b z)]
    calc ∑ x ∈ B, lap G (fun z => Fb (b z)) x ≤ ∑ _x ∈ B, η := sum_le_sum fun x _ => hlap x
      _ = B.card * η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * η := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hη
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ lam / 4)
  have h4 := mul_le_mul_of_nonneg_left hc hg₁
  linarith

end Weights

/-! ### The minimal function -/

/-- The functions over which `minFn` takes the infimum. -/
def Adm (Z : Finset V) (η : ℝ) (u : V → ℝ) : Prop :=
  (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ z ∈ Z, u z = 1) ∧ ∀ z, lap G u z ≤ η

/-- The minimal function: the pointwise infimum of all `u : V → [0, 1]` with `u = 1` on `Z` and `lap G u ≤ η`. -/
def minFn (Z : Finset V) (η : ℝ) (x : V) : ℝ :=
  sInf {t | ∃ u : V → ℝ, (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ z ∈ Z, u z = 1) ∧ (∀ z, lap G u z ≤ η) ∧ u x = t}

variable {G}

theorem adm_one {η : ℝ} (hη : 0 ≤ η) (Z : Finset V) : Adm G Z η fun _ => 1 :=
  ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, fun z => (lap_const G 1 z).trans_le hη⟩

theorem minFn_le {Z : Finset V} {η : ℝ} {u : V → ℝ} (hu : Adm G Z η u) (x : V) : minFn G Z η x ≤ u x :=
  csInf_le ⟨0, fun _ ⟨_, h, _, _, e⟩ => e ▸ (h x).1⟩ ⟨u, hu.1, hu.2.1, hu.2.2, rfl⟩

theorem le_minFn {Z : Finset V} {η : ℝ} (hη : 0 ≤ η) {x : V} {t : ℝ} (h : ∀ u, Adm G Z η u → t ≤ u x) :
    t ≤ minFn G Z η x :=
  have h1 := adm_one (G := G) hη Z
  le_csInf ⟨1, _, h1.1, h1.2.1, h1.2.2, rfl⟩
    fun _ ⟨u, h1, h2, h3, e⟩ => e ▸ h u ⟨h1, h2, h3⟩

variable (G)

theorem minFn_mem {η : ℝ} (hη : 0 ≤ η) (Z : Finset V) (x : V) : 0 ≤ minFn G Z η x ∧ minFn G Z η x ≤ 1 :=
  ⟨le_minFn hη fun _ hu => (hu.1 x).1, minFn_le (adm_one hη Z) x⟩

theorem minFn_eq_one {η : ℝ} (hη : 0 ≤ η) {Z : Finset V} {x : V} (hx : x ∈ Z) : minFn G Z η x = 1 :=
  le_antisymm (minFn_mem G hη Z x).2 (le_minFn hη fun _ hu => (hu.2.1 x hx).ge)

theorem lap_minFn_le {η : ℝ} (hη : 0 ≤ η) (Z : Finset V) (x : V) : lap G (minFn G Z η) x ≤ η := by
  rcases Nat.eq_zero_or_pos (deg G x) with h | h
  · rw [lap, card_eq_zero.mp h, sum_empty]
    exact hη
  have hd : (0 : ℝ) < deg G x := by exact_mod_cast h
  have key : (∑ y ∈ nbr G x, minFn G Z η y - η) / deg G x ≤ minFn G Z η x := by
    refine le_minFn hη fun u hu => ?_
    rw [div_le_iff₀ hd]
    have h1 := hu.2.2 x
    rw [lap_eq] at h1
    have h2 := sum_le_sum fun y (_ : y ∈ nbr G x) => minFn_le hu y
    linarith
  rw [div_le_iff₀ hd] at key
  rw [lap_eq]
  linarith

theorem adm_minFn {η : ℝ} (hη : 0 ≤ η) (Z : Finset V) : Adm G Z η (minFn G Z η) :=
  ⟨minFn_mem G hη Z, fun _ hz => minFn_eq_one G hη hz, lap_minFn_le G hη Z⟩

theorem minFn_mono {η : ℝ} (hη : 0 ≤ η) {Z Z' : Finset V} (h : Z ⊆ Z') (x : V) :
    minFn G Z η x ≤ minFn G Z' η x :=
  le_minFn hη fun _ hu => minFn_le ⟨hu.1, fun z hz => hu.2.1 z (h hz), hu.2.2⟩ x

theorem minFn_empty {η : ℝ} (hη : 0 ≤ η) (x : V) : minFn G ∅ η x = 0 :=
  le_antisymm (minFn_le (u := fun _ => 0) ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ hz => absurd hz (notMem_empty _),
    fun z => (lap_const G 0 z).trans_le hη⟩ x) (minFn_mem G hη ∅ x).1

/-- Outside `Z` the Laplacian equals `η` where the minimal function is positive (lowering argument). -/
theorem lap_minFn_eq {η : ℝ} (hη : 0 ≤ η) {Z : Finset V} {x : V} (hx : x ∉ Z) (h0 : 0 < minFn G Z η x) :
    lap G (minFn G Z η) x = η := by
  classical
  refine le_antisymm (lap_minFn_le G hη Z x) (le_of_not_gt fun hlt => ?_)
  set m := minFn G Z η with hm
  -- the amount by which the value at `x` can be lowered
  set ε := min (m x) ((η - lap G m x) / (deg G x + 1)) with hε
  have hd : (0 : ℝ) < deg G x + 1 := by positivity
  have hε0 : 0 < ε := lt_min h0 (div_pos (sub_pos.mpr hlt) hd)
  have hεd : ε * (deg G x + 1) ≤ η - lap G m x := (le_div_iff₀ hd).mp (min_le_right _ _)
  set v := Function.update m x (m x - ε) with hv
  have hvx : v x = m x - ε := Function.update_self ..
  have hvy : ∀ y, y ≠ x → v y = m y := fun y hy => Function.update_of_ne hy ..
  have hvle : ∀ y, v y ≤ m y := fun y => by
    rcases eq_or_ne y x with rfl | hy
    · linarith
    · exact (hvy y hy).le
  have hadm : Adm G Z η v := by
    refine ⟨fun z => ⟨?_, (hvle z).trans (minFn_mem G hη Z z).2⟩, fun z hz => ?_, fun z => ?_⟩
    · rcases eq_or_ne z x with rfl | hz
      · linarith [min_le_left (m z) ((η - lap G m z) / (deg G z + 1))]
      · rw [hvy z hz]; exact (minFn_mem G hη Z z).1
    · rw [hvy z fun h => hx (h ▸ hz)]; exact minFn_eq_one G hη hz
    · have h1 := sum_le_sum fun y (_ : y ∈ nbr G z) => hvle y
      rcases eq_or_ne z x with rfl | hz
      · have h2 := lap_eq G m z
        rw [lap_eq, hvx]
        linarith
      · have h2 := lap_minFn_le G hη Z z
        rw [← hm, lap_eq] at h2
        rw [lap_eq, hvy z hz]
        linarith
  have := minFn_le hadm x
  linarith

section Count

variable [DecidableEq V]

theorem sum_lap (A : Finset V) (f : V → ℝ) : ∑ x ∈ A, lap G f x = ∑ p ∈ bd G A, (f p.2 - f p.1) :=
  sum_nbr_sub_eq_bd G A f

theorem sum_lap_univ (f : V → ℝ) : ∑ x, lap G f x = 0 := by
  rw [sum_lap, bd, compl_univ, product_empty, filter_empty, sum_empty]

omit [DecidableEq V] in
theorem subset_supp_minFn {η : ℝ} (hη : 0 ≤ η) (Z : Finset V) :
    Z ⊆ univ.filter fun x => 0 < minFn G Z η x := fun x hx =>
  mem_filter.mpr ⟨mem_univ x, by rw [minFn_eq_one G hη hx]; exact one_pos⟩

theorem card_supp_minFn_le {η : ℝ} (hη : 0 < η) (Z : Finset V) :
    ((univ.filter fun x => 0 < minFn G Z η x).card : ℝ) ≤ Z.card + (bd G Z).card / η := by
  set S := univ.filter fun x => 0 < minFn G Z η x with hS
  have hZS : Z ⊆ S := subset_supp_minFn G hη.le Z
  have h0 := sum_lap_univ G (minFn G Z η)
  rw [← sum_add_sum_compl S, ← sum_sdiff hZS] at h0
  have h1 : ∑ x ∈ S \ Z, lap G (minFn G Z η) x = (S \ Z).card * η := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h, h'⟩ := mem_sdiff.mp hx
    exact lap_minFn_eq G hη.le h' (mem_filter.mp h).2
  have h2 : 0 ≤ ∑ x ∈ Sᶜ, lap G (minFn G Z η) x := by
    refine sum_nonneg fun x hx => sum_nonneg fun y _ => ?_
    have hx0 : ¬ 0 < minFn G Z η x := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ x, h⟩)
    linarith [(minFn_mem G hη.le Z y).1]
  have h3 : -((bd G Z).card : ℝ) ≤ ∑ x ∈ Z, lap G (minFn G Z η) x := by
    rw [sum_lap, ← mul_neg_one, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => by linarith [(minFn_mem G hη.le Z p.2).1, (minFn_mem G hη.le Z p.1).2]
  have h4 : ((S \ Z).card : ℝ) ≤ (bd G Z).card / η := by
    rw [le_div_iff₀ hη]; linarith
  have h5 : ((S \ Z).card : ℝ) + Z.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card hZS
  linarith

/-- The degrees of the sites of `Z` add up to at most `|Z|² + |∂Z|`. -/
theorem sum_deg_le (Z : Finset V) : ∑ x ∈ Z, (deg G x : ℝ) ≤ (Z.card : ℝ) ^ 2 + (bd G Z).card := by
  have h : ∀ x ∈ Z, (deg G x : ℝ) ≤ Z.card + ∑ y ∈ Zᶜ, if G.Adj x y then (1 : ℝ) else 0 := by
    intro x _
    have e : (deg G x : ℝ) = ∑ y, if G.Adj x y then (1 : ℝ) else 0 := by
      rw [sum_boole, deg, nbr]
    rw [e, ← sum_add_sum_compl Z]
    refine add_le_add ?_ le_rfl
    rw [sum_boole]
    exact_mod_cast card_filter_le _ _
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← sum_bd G Z fun _ _ => 1]
  simp [sq]

theorem vol_minFn_le {η : ℝ} (hη : 0 ≤ η) (Z : Finset V) :
    ∑ x, (deg G x : ℝ) * minFn G Z η x ≤
      ((univ.filter fun x => 0 < minFn G Z η x).card : ℝ) ^ 2 + (Z.card : ℝ) ^ 2 + (bd G Z).card := by
  set S := univ.filter fun x => 0 < minFn G Z η x with hS
  have hZS : Z ⊆ S := subset_supp_minFn G hη Z
  have hout : ∀ x ∉ S, minFn G Z η x = 0 := fun x hx =>
    le_antisymm (not_lt.mp fun h => hx (mem_filter.mpr ⟨mem_univ x, h⟩)) (minFn_mem G hη Z x).1
  have hnbr : ∀ x, ∑ y ∈ nbr G x, minFn G Z η y ≤ S.card := fun x =>
    calc ∑ y ∈ nbr G x, minFn G Z η y ≤ ∑ y, minFn G Z η y :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (minFn_mem G hη Z y).1
      _ = ∑ y ∈ S, minFn G Z η y := (sum_subset (subset_univ S) fun y _ hy => hout y hy).symm
      _ ≤ ∑ _y ∈ S, 1 := sum_le_sum fun y _ => (minFn_mem G hη Z y).2
      _ = S.card := by simp
  have h1 : ∑ x ∈ S \ Z, (deg G x : ℝ) * minFn G Z η x ≤ (S.card : ℝ) ^ 2 := by
    calc ∑ x ∈ S \ Z, (deg G x : ℝ) * minFn G Z η x ≤ ∑ _x ∈ S \ Z, (S.card : ℝ) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨h, h'⟩ := mem_sdiff.mp hx
          have h2 := lap_minFn_eq G hη h' (mem_filter.mp h).2
          rw [lap_eq] at h2
          linarith [hnbr x]
      _ = (S \ Z).card * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.card * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (Nat.cast_nonneg _)
      _ = (S.card : ℝ) ^ 2 := (sq _).symm
  have h2 : ∑ x ∈ Z, (deg G x : ℝ) * minFn G Z η x = ∑ x ∈ Z, (deg G x : ℝ) :=
    sum_congr rfl fun x hx => by rw [minFn_eq_one G hη hx, mul_one]
  have h3 : ∑ x ∈ Sᶜ, (deg G x : ℝ) * minFn G Z η x = 0 :=
    sum_eq_zero fun x hx => by rw [hout x (mem_compl.mp hx), mul_zero]
  rw [← sum_add_sum_compl S, ← sum_sdiff hZS, h2, h3]
  linarith [sum_deg_le G Z]

end Count

end StrongKDesign.ScaleChain

end
