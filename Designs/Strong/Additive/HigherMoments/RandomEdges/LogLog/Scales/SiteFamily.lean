import Designs.Graphs.CutClasses
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.SiteWeights

/-!
# The family of site weights of the scale argument

`G` is a finite graph in which every cut has at least `c` edges, `K` a size cut-off and `2 ^ J` about `K`. For each scale
`j < J` the sites whose class at cut level `2 ^ j * c` has at most `K` sites form a set `smallUnion G c K J j`; for
`j ≥ J` this set is everything. The minimal function `minFn` of that set, at a slope `η`, is turned into site weights by
the two real functions `upW` and `loW`.

## Main results

* `card_smallSites_le`, `card_bd_smallSites_le`: `smallSites G κ K` has at most `K r` sites and at most `κ r` boundary
  edges, `r` the number of classes at cut level `κ`.
* `vol_smallSites_le`: the volume of its minimal function at slope `c₁ c / K` is at most a constant times
  `c (K r 2 ^ i)²` for `κ = 2 ^ i c`.
* `scaleU_zero`, `scaleU_top`, `scaleU_mono`: the minimal functions increase with the scale, from `0` to `1`.
* `le_card_bd_of_scaleU_ne`: a set of fewer than `K` sites on which the functions of the scales `j` and `j + 1` differ has
  at least `2 ^ j c` boundary edges.
* `add_inv_le`: `s + 1 / s ≤ β + 1 / β` for `1 / β ≤ s ≤ β`.
* `upW_mem`, `loW_mem`, `upW_sub_one_le`, `lap_upW_le`, `lap_loW_le`: range and Laplacian of the two weights.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

/-! ### Small classes -/

section Small

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The union of the classes at cut level `κ` that have at most `K` sites. -/
def smallSites (κ K : ℕ) : Finset V := univ.filter fun x => (cls G κ x).card ≤ K

variable {G}

theorem mem_smallSites {κ K : ℕ} {x : V} : x ∈ smallSites G κ K ↔ (cls G κ x).card ≤ K := by
  simp [smallSites]

theorem smallSites_mono {κ κ' : ℕ} (h : κ ≤ κ') (K : ℕ) : smallSites G κ K ⊆ smallSites G κ' K := by
  intro x hx
  rw [mem_smallSites] at hx ⊢
  exact (card_le_card fun y hy => mem_cls.2 (linked_anti h (mem_cls.1 hy))).trans hx

variable (G)

theorem card_smallSites_le (κ K : ℕ) : (smallSites G κ K).card ≤ K * (classes G κ).card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := cls G κ) (fun x _ => cls_mem_classes κ x) K ?_
  intro S _
  rcases (filter (fun x => cls G κ x = S) (smallSites G κ K)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  refine (card_le_card fun y hy => ?_).trans (h2 ▸ mem_smallSites.1 h1)
  rw [← (mem_filter.1 hy).2]
  exact self_mem_cls κ y

theorem card_bd_smallSites_le (κ K : ℕ) :
    (bd G (smallSites G κ K)).card ≤ κ * (classes G κ).card := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun p _ => hV.elim p.1)]
    exact Nat.zero_le _
  refine le_trans ?_ ((card_crossEdges_le G κ).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  refine card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_bd.1 (mem_coe.1 hp)
    refine mem_coe.2 (mem_crossEdges.2 ⟨h3, fun h => h2 ?_⟩)
    rw [mem_smallSites] at h1 ⊢
    rwa [← cls_eq_iff.2 h]
  · intro p hp p' hp' h
    have a := mem_bd.1 (mem_coe.1 hp)
    have b := mem_bd.1 (mem_coe.1 hp')
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ a.1) b.2.1

/-- The volume of the minimal function of the small classes at cut level `2 ^ i * c`. -/
theorem vol_smallSites_le [Nonempty V] {c K : ℕ} (hc : 1 ≤ c) (hK : 1 ≤ K) {c₁ : ℝ} (hc₁ : 0 < c₁) (i : ℕ) :
    ∑ x, (deg G x : ℝ) * minFn G (smallSites G (2 ^ i * c) K) (c₁ * c / K) x ≤
      c * (((1 + 1 / c₁) ^ 2 + 2) * (K * (classes G (2 ^ i * c)).card * 2 ^ i) ^ 2) := by
  set Z := smallSites G (2 ^ i * c) K
  set r := (classes G (2 ^ i * c)).card with hr
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hr' : (1 : ℝ) ≤ r := by
    exact_mod_cast card_pos.2 ⟨_, cls_mem_classes (2 ^ i * c) (Classical.arbitrary V)⟩
  have h2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hη : 0 < c₁ * c / K := by positivity
  have hZ : (Z.card : ℝ) ≤ K * r := by exact_mod_cast card_smallSites_le G (2 ^ i * c) K
  have hB : ((bd G Z).card : ℝ) ≤ 2 ^ i * c * r := by exact_mod_cast card_bd_smallSites_le G (2 ^ i * c) K
  set S : ℝ := K * r * 2 ^ i with hS
  have hKr : 1 ≤ (K : ℝ) * r := one_le_mul_of_one_le_of_one_le hK' hr'
  have hS1 : (K : ℝ) * r ≤ S := le_mul_of_one_le_right (by positivity) h2
  have hS2 : 1 ≤ S := hKr.trans hS1
  have hN := card_supp_minFn_le G hη Z
  have hv := vol_minFn_le G hη.le Z
  set N : ℝ := ((univ.filter fun x => 0 < minFn G Z (c₁ * c / K) x).card : ℝ)
  have hq : ((bd G Z).card : ℝ) / (c₁ * c / K) ≤ S * (1 / c₁) := by
    rw [div_le_iff₀ hη]
    refine hB.trans (le_of_eq ?_)
    rw [hS]
    field_simp
  have hN2 : N ≤ S * (1 + 1 / c₁) := by linarith
  have hN3 : N ^ 2 ≤ (S * (1 + 1 / c₁)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN2 2
  have hZ3 : (Z.card : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hZ.trans hS1) 2
  have hSS : S ≤ S ^ 2 := by nlinarith only [hS2]
  have hB2 : ((bd G Z).card : ℝ) ≤ c * S ^ 2 := by
    refine hB.trans ?_
    have h3 : (2 : ℝ) ^ i * c * r ≤ c * S := by
      have h4 : (2 : ℝ) ^ i * c * r * 1 ≤ 2 ^ i * c * r * K := mul_le_mul_of_nonneg_left hK' (by positivity)
      rw [hS]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hSS (by positivity))
  have h5 : (S * (1 + 1 / c₁)) ^ 2 + S ^ 2 ≤ c * ((S * (1 + 1 / c₁)) ^ 2 + S ^ 2) :=
    le_mul_of_one_le_left (by positivity) hc'
  calc _ ≤ N ^ 2 + (Z.card : ℝ) ^ 2 + (bd G Z).card := hv
    _ ≤ c * ((S * (1 + 1 / c₁)) ^ 2 + S ^ 2) + c * S ^ 2 := by linarith
    _ = _ := by ring

/-! ### The minimal functions of the scales -/

/-- The set on which the function of scale `j` equals `1`. -/
def smallUnion (c K J j : ℕ) : Finset V := if j < J then smallSites G (2 ^ j * c) K else univ

/-- The minimal function of scale `j` at slope `η`. -/
def scaleU (c K J : ℕ) (η : ℝ) (j : ℕ) (x : V) : ℝ := minFn G (smallUnion G c K J j) η x

theorem smallUnion_mono (c K J : ℕ) {i j : ℕ} (h : i ≤ j) : smallUnion G c K J i ⊆ smallUnion G c K J j := by
  unfold smallUnion
  split_ifs with h1 h2
  · exact smallSites_mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)) K
  · exact subset_univ _
  · omega
  · exact Subset.rfl

variable {η : ℝ}

theorem scaleU_mem (hη : 0 ≤ η) (c K J j : ℕ) (x : V) :
    0 ≤ scaleU G c K J η j x ∧ scaleU G c K J η j x ≤ 1 := minFn_mem G hη _ x

theorem scaleU_mono (hη : 0 ≤ η) (c K J : ℕ) {i j : ℕ} (h : i ≤ j) (x : V) :
    scaleU G c K J η i x ≤ scaleU G c K J η j x := minFn_mono G hη (smallUnion_mono G c K J h) x

theorem scaleU_top (hη : 0 ≤ η) (c K J : ℕ) (x : V) : scaleU G c K J η J x = 1 :=
  minFn_eq_one G hη (by simp [smallUnion])

theorem scaleU_zero (hη : 0 ≤ η) {c K J : ℕ} (hJ : 0 < J) (hK : K < Fintype.card V)
    (hc : ∀ A : Finset V, A.Nonempty → A ≠ univ → c ≤ (bd G A).card) (x : V) : scaleU G c K J η 0 x = 0 := by
  have h : smallUnion G c K J 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rw [smallUnion, ite_eq_left hJ, mem_smallSites, pow_zero, one_mul, cls_eq_univ hc, card_univ] at hy
    omega
  rw [scaleU, h, minFn_empty G hη]

theorem lap_scaleU_le (hη : 0 ≤ η) (c K J j : ℕ) (x : V) : lap G (scaleU G c K J η j) x ≤ η :=
  lap_minFn_le G hη _ x

theorem le_card_bd_of_scaleU_ne (hη : 0 ≤ η) {c K J j : ℕ} (hj : j < J) {A : Finset V} (hA : A.card < K) {x : V}
    (hx : x ∈ A) (hne : scaleU G c K J η j x ≠ scaleU G c K J η (j + 1) x) : 2 ^ j * c ≤ (bd G A).card := by
  by_contra hlt
  have h1 := card_le_card (cls_subset_of_card_bd_lt (not_le.1 hlt) hx)
  have h2 : x ∈ smallUnion G c K J j := by
    rw [smallUnion, ite_eq_left hj, mem_smallSites]
    omega
  refine hne ?_
  rw [scaleU, scaleU, minFn_eq_one G hη h2, minFn_eq_one G hη (smallUnion_mono G c K J (Nat.le_succ j) h2)]

omit [DecidableEq V] in
theorem lap_affine (a s : ℝ) (u : V → ℝ) (x : V) : lap G (fun z => a + s * u z) x = s * lap G u x := by
  rw [lap, lap, mul_sum]
  exact sum_congr rfl fun y _ => by ring

end Small

/-! ### The two weights made from a function with values in `[0, 1]` -/

/-- The larger weight, with `Fb (upW β u) = Fb β * u`. -/
def upW (β u : ℝ) : ℝ := invF (Fb β * u)

/-- The smaller weight: `Fb (loW β b u)` goes from `Fb (1 / β)` at `u = 0` to `Fb b` at `u = 1`. -/
def loW (β b u : ℝ) : ℝ := invF (Fb (1 / β) + (Fb b - Fb (1 / β)) * u)

theorem add_inv_le {β s : ℝ} (hβ : 0 < β) (h1 : 1 / β ≤ s) (h2 : s ≤ β) : s + 1 / s ≤ β + 1 / β := by
  have hs : 0 < s := (by positivity : 0 < 1 / β).trans_le h1
  have h3 : 1 ≤ s * β := (div_le_iff₀ hβ).1 h1
  have h4 : β + 1 / β - (s + 1 / s) = (β - s) * (s * β - 1) / (s * β) := by
    field_simp
    ring
  have h5 : 0 ≤ (β - s) * (s * β - 1) / (s * β) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  linarith

theorem Fb_nonneg {b : ℝ} (hb : 1 ≤ b) : 0 ≤ Fb b := by
  rw [← Fb_one]
  exact Fb_strictMonoOn.monotoneOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by linarith)) hb

theorem Fb_one_div (β : ℝ) : Fb (1 / β) = -Fb β := by
  rw [Fb, Fb, one_div_one_div]
  ring

theorem upW_zero (β : ℝ) : upW β 0 = 1 := by rw [upW, mul_zero, invF_zero]

theorem upW_one {β : ℝ} (hβ : 0 < β) : upW β 1 = β := by rw [upW, mul_one, invF_Fb hβ]

theorem loW_one {β b : ℝ} (hb : 0 < b) : loW β b 1 = b := by
  rw [loW, mul_one, add_sub_cancel, invF_Fb hb]

theorem upW_mono {β : ℝ} (hβ : 1 ≤ β) {u v : ℝ} (h : u ≤ v) : upW β u ≤ upW β v :=
  invF_strictMono.monotone (mul_le_mul_of_nonneg_left h (Fb_nonneg hβ))

theorem upW_mem {β : ℝ} (hβ : 1 ≤ β) {u : ℝ} (h : 0 ≤ u ∧ u ≤ 1) : 1 ≤ upW β u ∧ upW β u ≤ β :=
  ⟨(upW_zero β).symm.trans_le (upW_mono hβ h.1), (upW_mono hβ h.2).trans_eq (upW_one (by linarith))⟩

theorem loW_slope {β b : ℝ} (hβ : 1 ≤ β) (hb : 1 ≤ b) : 0 ≤ Fb b - Fb (1 / β) := by
  rw [Fb_one_div]
  linarith [Fb_nonneg hβ, Fb_nonneg hb]

theorem loW_mono {β b : ℝ} (hβ : 1 ≤ β) (hb : 1 ≤ b) {u v : ℝ} (h : u ≤ v) : loW β b u ≤ loW β b v :=
  invF_strictMono.monotone (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (loW_slope hβ hb)))

theorem loW_mem {β b : ℝ} (hβ : 1 ≤ β) (hb : 1 ≤ b) {u : ℝ} (h : 0 ≤ u ∧ u ≤ 1) :
    1 / β ≤ loW β b u ∧ loW β b u ≤ b := by
  have hβ0 : 0 < β := by linarith
  refine ⟨?_, (loW_mono hβ hb h.2).trans_eq (loW_one (by linarith))⟩
  refine le_trans (le_of_eq ?_) (loW_mono hβ hb h.1)
  rw [loW, mul_zero, add_zero, invF_Fb (by positivity)]

theorem upW_sub_one_le {β : ℝ} (hβ : 1 ≤ β) {u : ℝ} (h : 0 ≤ u ∧ u ≤ 1) : upW β u - 1 ≤ Fb β * u := by
  have h1 := (upW_mem hβ h).1
  have h2 : Fb (upW β u) = Fb β * u := Fb_invF _
  have h3 : 1 / upW β u ≤ 1 := (div_le_one (by linarith)).2 h1
  rw [Fb] at h2
  linarith

section Lap

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem lap_upW_le {β η : ℝ} (hβ : 1 ≤ β) (hη : 0 ≤ η) {u : V → ℝ} (hu : ∀ x, lap G u x ≤ η) (x : V) :
    lap G (fun z => Fb (upW β (u z))) x ≤ 2 * Fb β * η := by
  have h : (fun z => Fb (upW β (u z))) = fun z => 0 + Fb β * u z := by
    funext z
    rw [upW, Fb_invF, zero_add]
  rw [h, lap_affine]
  have h1 := mul_le_mul_of_nonneg_left (hu x) (Fb_nonneg hβ)
  have h2 := mul_nonneg (Fb_nonneg hβ) hη
  linarith

theorem lap_loW_le {β b η : ℝ} (hb : 1 ≤ b) (hbβ : b ≤ β) (hη : 0 ≤ η) {u : V → ℝ} (hu : ∀ x, lap G u x ≤ η)
    (x : V) : lap G (fun z => Fb (loW β b (u z))) x ≤ 2 * Fb β * η := by
  have h : (fun z => Fb (loW β b (u z))) = fun z => Fb (1 / β) + (Fb b - Fb (1 / β)) * u z := by
    funext z
    rw [loW, Fb_invF]
  rw [h, lap_affine]
  refine (mul_le_mul_of_nonneg_left (hu x) (loW_slope (hb.trans hbβ) hb)).trans
    (mul_le_mul_of_nonneg_right ?_ hη)
  have h1 : Fb b ≤ Fb β :=
    Fb_strictMonoOn.monotoneOn (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith)) hbβ
  rw [Fb_one_div]
  linarith

end Lap

/-! ### Products -/

section Prod

variable {V : Type*} {b b' : V → ℝ}

theorem prodW_le_prodW (h0 : ∀ x, 0 ≤ b x) (h : ∀ x, b x ≤ b' x) (A : Finset V) : prodW b A ≤ prodW b' A :=
  prod_le_prod₀ (fun x _ => h0 x) fun x _ => h x

theorem prodW_le_pow_mul {r : ℝ} (h0 : ∀ x, 0 ≤ b x) (h : ∀ x, b x ≤ r * b' x) (A : Finset V) :
    prodW b A ≤ r ^ A.card * prodW b' A := by
  rw [prodW, prodW, ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun x _ => h0 x) fun x _ => h x

theorem prodW_eq_pow {β : ℝ} (h : ∀ x, b x = β) (A : Finset V) : prodW b A = β ^ A.card := by
  rw [prodW, prod_congr rfl fun x _ => h x, prod_const]

end Prod

end StrongKDesign.ScaleChain

end
