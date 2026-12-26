import Designs.Graphs.IntervalBlocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepSums

/-!
# Stops and sources of the one-gate inequality

Bounds from one start or one state. The sums over all starts are in `LogLogPolynomialInK/Loads.lean`. `E` is the number
of edges.

## Main results

* `stop_const_le`: the bound on stops for a constant weight in `[1, β]`, from one start.
* `stop_class_one`: the stops that fill one class.
* `srcS_le`: the entropy source at one state, in terms of the edge entropies `jj`.
* `succ_sq_mul_pow_le`: `(a + 1)² x^a ≤ 4` for `0 ≤ x ≤ 1/2`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-! ## Exits -/

/-- `(a + 1)² x^a ≤ 4` for `0 ≤ x ≤ 1/2`. -/
theorem succ_sq_mul_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (a : ℕ) : ((a : ℝ) + 1) ^ 2 * x ^ a ≤ 4 := by
  have key : ∀ a : ℕ, (a + 1) ^ 2 ≤ 4 * 2 ^ a := by
    intro a
    induction a with
    | zero => norm_num
    | succ a ih =>
      rcases a with _ | _ | a
      · norm_num
      · norm_num
      · have h : (a + 1 + 1 + 1 + 1) ^ 2 ≤ 2 * (a + 1 + 1 + 1) ^ 2 := by
          nlinarith only [Nat.zero_le (a ^ 2), Nat.zero_le a]
        have e : 4 * 2 ^ (a + 1 + 1 + 1) = 2 * (4 * 2 ^ (a + 1 + 1)) := by ring
        rw [e]
        exact h.trans (Nat.mul_le_mul_left 2 ih)
  have h2 : ((a : ℝ) + 1) ^ 2 ≤ 4 * 2 ^ a := by exact_mod_cast key a
  calc _ ≤ 4 * 2 ^ a * (1 / 2) ^ a :=
        mul_le_mul h2 (pow_le_pow_left₀ h0 h1 a) (pow_nonneg h0 a) (by positivity)
    _ = 4 := by rw [mul_assoc, ← mul_pow]; norm_num

/-! ## Constant weights -/

/-- `b + 1/b` increases on `[1, ∞)`. -/
theorem add_inv_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : x + 1 / x ≤ y + 1 / y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [← sub_nonneg]
  have e : y + 1 / y - (x + 1 / x) = (y - x) * (x * y - 1) / (x * y) := by field_simp; ring
  rw [e]
  have : 1 ≤ x * y := by nlinarith only [hx, hxy]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

/-- The weight condition for constants in `[1, β]` follows from the one for `β`. -/
theorem weight_const_of_le (hd : d.Valid) {g β x : ℝ} (hx : 1 ≤ x) (hxβ : x ≤ β) (A : Finset (Fin n))
    (h : g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β))) :
    g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (x + 1 / x)) := by
  refine h.trans (sum_le_sum fun p _ => ?_)
  have := mul_le_mul_of_nonneg_left (add_inv_mono hx hxβ) (by linarith [hd.lam_pos] : 0 ≤ d.lam / 2)
  linarith

omit [DecidableRel G.Adj] in
/-- The product weight with constant factor `x` is `x^|A|`. -/
theorem prodW_const (x : ℝ) (A : Finset (Fin n)) : prodW (fun _ => x) A = x ^ A.card := by
  rw [prodW, prod_const]

open Classical in
/-- `stop_sum_le` for a constant weight in `[1, β]`. -/
theorem stop_const_le (hd : d.Valid) {g β x mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hx : 1 ≤ x) (hxβ : x ≤ β)
    (hmu0 : 0 < mu) (hmu : mu ≤ g / 2)
    (hwc : ∀ A : Finset (Fin n), g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β)))
    {c K κ : ℕ} (hgeo : Geo d G c K) (hκ : c ≤ κ) (m : ℕ) {s : State (Fin n)}
    (hs : Act G κ K s.1) :
    gLev G κ K d.lam G.edgeFinset.card mu (fun t => x ^ t.1.card) m s ≤
        2 * G.edgeFinset.card / (g * κ) * x ^ s.1.card ∧
      gLev G κ K d.lam G.edgeFinset.card mu (fun t => d.lam / (2 * G.edgeFinset.card) *
        ∑ p ∈ (bd G t.1).filter (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 t.1)),
          x ^ (insert p.2 t.1).card) m s ≤ x ^ s.1.card := by
  have h := stop_sum_le (G := G) (lam := d.lam) (E := G.edgeFinset.card) (mu := mu) (g := g) (κ := κ) (K := K)
    (b := fun _ : Fin n => x) hd.lam_pos.le hgeo.E_pos (hgeo.c1.trans hκ) hg bd_le_E hmu0.le hmu
    (fun _ => by linarith)
    (fun A _ => weight_const_of_le hd hx hxβ A (hwc A)) m hs
  simp only [prodW_const] at h
  exact h

/-! ## Stops -/

/-- A class that contains a site of the class `S` is `S`. -/
theorem class_eq {κ : ℕ} {S : Finset (Fin n)} (hS : S ∈ classes G κ) {x z : Fin n} (hx : x ∈ S)
    (hz : x ∈ cls G κ z) : S = cls G κ z := by
  obtain ⟨w, rfl⟩ := mem_classes.1 hS
  rw [← cls_eq_of_mem hx, cls_eq_of_mem hz]

/-- The process never leaves the class in which it starts. -/
theorem stepInv_class (κ K : ℕ) (z : Fin n) :
    StepInv G (fun p => Linked G κ p.1 p.2) (Act G κ K)
      (fun s : State (Fin n) => Act G κ K s.1 ∧ s.1 ⊂ cls G κ z) := by
  intro s hs p hp hL
  obtain ⟨hp1, -, -⟩ := mem_bd.1 hp
  refine ⟨fun h => ⟨h, lt_of_le_of_lt (erase_subset _ _) hs.2⟩, fun h => ⟨h, ?_⟩⟩
  obtain ⟨-, -, w, hw⟩ := h
  have h1 : p.1 ∈ cls G κ w := hw.1 (mem_insert_of_mem hp1)
  rwa [← cls_eq_of_mem h1, cls_eq_of_mem (hs.2.1 hp1)] at hw

/-- A class is not an active set. -/
theorem class_not_act {κ K : ℕ} {S : Finset (Fin n)} (hS : S ∈ classes G κ) : ¬ Act G κ K S := by
  rintro ⟨⟨x, hx⟩, -, z, hz⟩
  exact hz.ne (class_eq hS hx (hz.1 hx))

/-- Stops at the class `cls z`, from one start inside it. -/
theorem stop_class_one (hd : d.Valid) {g β b₁ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ g / 2)
    (hwc : ∀ A : Finset (Fin n), g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β)))
    {c K κ : ℕ} (hgeo : Geo d G c K) (hκ : c ≤ κ) (m : ℕ) {s : State (Fin n)}
    (hs : Act G κ K s.1) {z : Fin n} (hz : s.1 ⊂ cls G κ z) :
    gLev G κ K d.lam G.edgeFinset.card mu (stopClass d G κ K b₁) m s ≤
      (b₁ / β) ^ (cls G κ z).card * β ^ s.1.card := by
  classical
  have hE := hgeo.E_pos
  have hβ0 : 0 < β := by linarith
  have hρ : 0 ≤ (b₁ / β) ^ (cls G κ z).card := by positivity
  have h := (stop_const_le hd hg hg1 (hb₁.trans hβ.le) le_rfl hmu0 hmu hwc hgeo hκ m hs).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hρ)
  rw [gLev, gLev, ← gsum_const_mul]
  refine gsum_mono hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_class κ K z) (fun u hu => ?_) m ⟨hs, hz⟩
  have hc0 : 0 ≤ d.lam / (2 * G.edgeFinset.card) := div_nonneg hd.lam_pos.le (by positivity)
  rw [stopClass, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  rw [mul_sum]
  have hterm : ∀ p ∈ (bd G u.1).filter (fun p => insert p.2 u.1 ∈ classes G κ ∧ (insert p.2 u.1).card ≤ K),
      insert p.2 u.1 = cls G κ z := fun p hp => by
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hp
    have hp1 := (mem_bd.1 h1).1
    exact class_eq h2 (mem_insert_of_mem hp1) (hu.2.1 hp1)
  calc _ = ∑ p ∈ (bd G u.1).filter (fun p => insert p.2 u.1 ∈ classes G κ ∧ (insert p.2 u.1).card ≤ K),
        (b₁ / β) ^ (cls G κ z).card * β ^ (insert p.2 u.1).card := by
        refine sum_congr rfl fun p hp => ?_
        rw [hterm p hp, div_pow, div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        have h1 := (mem_filter.1 hp).1
        have h2 := hterm p hp
        have hp1 := (mem_bd.1 h1).1
        refine mem_filter.2 ⟨h1, ?_, class_not_act (mem_filter.1 hp).2.1⟩
        have hin : p.2 ∈ cls G κ z := h2 ▸ mem_insert_self _ _
        have e := linked_equivalence G κ
        exact e.trans (e.symm (mem_cls.1 (hu.2.1 hp1))) (mem_cls.1 hin)

/-! ## Source -/

/-- `(a + 1) x^a ≤ 1` for `0 ≤ x ≤ 1/2`. -/
theorem succ_mul_pow_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (a : ℕ) : ((a : ℝ) + 1) * x ^ a ≤ 1 := by
  have h2 : ((a : ℝ) + 1) ≤ 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self (n := a)
  calc _ ≤ 2 ^ a * (1 / 2) ^ a := mul_le_mul h2 (pow_le_pow_left₀ h0 h1 a) (pow_nonneg h0 a) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The source at a set that is good for its edge set: by (E2) it is at most a sum of edge entropies with the weights
`sig`. -/
theorem srcS_le (hd : d.Valid) (Y : DecayData d G) (t : ℕ) {s : State (Fin n)} (hs : GoodSet G s.2.1 s.1) :
    srcS Y t s ≤ ∑ z ∈ G.edgeFinset, d.cS * d.cD * Y.jj t z * sig G G.edgeFinset.card z s := by
  classical
  obtain ⟨hsub, U, hU, hAU⟩ := hs
  have hS0 := hd.nonneg.1
  have hD0 := hd.nonneg.2.1
  have hE : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
  have key : ∀ p ∈ bd G s.1, Y.D t (insert p.2 s.1) ≤
      d.cD * ∑ z ∈ G.edgeFinset, if z ∈ insert s(p.1, p.2) s.2.1 then Y.jj t z else 0 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_bd.1 hp
    have hc := connOn_insert_edge hU (hAU h1) (G.ne_of_adj h3)
    have hsub' : (↑(insert s(p.1, p.2) s.2.1) : Set (Sym2 (Fin n))) ⊆ G.edgeSet := by
      intro z hz
      rcases mem_insert.1 (mem_coe.1 hz) with rfl | hz
      · exact h3
      · exact hsub hz
    refine (Y.D_local t _ _ _ hsub' hc (insert_nonempty _ _) (insert_subset_insert _ hAU)).trans (le_of_eq ?_)
    rw [← sum_filter]
    congr 2
    ext z
    simp only [mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨fun h => ⟨hsub' h, h⟩, fun h => h.2⟩
  have hsum := sum_le_sum key
  rw [← mul_sum, sum_comm] at hsum
  have hD : 0 ≤ ∑ p ∈ bd G s.1, Y.D t (insert p.2 s.1) := sum_nonneg fun _ _ => Y.D_nonneg _ _
  have e : ∑ z ∈ G.edgeFinset, d.cS * d.cD * Y.jj t z * sig G G.edgeFinset.card z s =
      d.cS / G.edgeFinset.card * (d.cD * ∑ z ∈ G.edgeFinset, ∑ p ∈ bd G s.1,
        if z ∈ insert s(p.1, p.2) s.2.1 then Y.jj t z else 0) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, sig]
    ring
  rw [e, srcS]
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hE) hD)
    (mul_le_mul_of_nonneg_left hsum (div_nonneg hS0 hE))
  exact mul_le_of_le_one_right hS0 (succ_mul_pow_le_one hd.qi_pos.le hd.qi_le _)

/-- The process keeps the property that the set is good for its edge set. -/
theorem stepInv_good (κ K : ℕ) :
    StepInv G (fun p => Linked G κ p.1 p.2) (Act G κ K)
      (fun s : State (Fin n) => Act G κ K s.1 ∧ GoodSet G s.2.1 s.1) := fun _ hs _ hp _ =>
  ⟨fun h => ⟨h, (goodSet_step hs.2 hp).2⟩, fun h => ⟨h, (goodSet_step hs.2 hp).1⟩⟩

end StrongKDesign.ScaleChain
