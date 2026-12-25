import Designs.Graphs.IntervalBlocks
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.StepSums

/-!
# Total loads of exits, stops and sources

Each of the three error terms in the one-gate inequality (E1) is summed over all gates and all starts with an active
block. All constants depend on the constants of `DecayData` and `WeightHyp` only, not on the graph. `E` is the number
of edges.

## Main results

* `exit_load_le`: exits from classes, weighted by `Rw`, cost at most `C κ |classes G κ|`.
* `stop_class_load_le`: stops that fill a class of at most `K` sites cost at most `C |classes G κ|`.
* `stop_size_load_le`: stops at the size cut-off `K` cost at most `C E (b₁/β)^K`.
* `src_load_le`: the entropy source costs at most `srcC d` times the sum of the edge entropies `jj`. Edges between
  different classes are included.
* `stop_const_le`: the bound on stops for a constant weight in `[1, β]`, from one start.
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

/-- The exits at one active set are at most a constant times `Rw` times the number of boundary pairs that leave the
class, divided by the number of edges. -/
theorem exitS_le (hd : d.Valid) {β : ℝ} (hβ : 1 ≤ β) (C₂ : ℝ) : ∃ Cx : ℝ, 0 ≤ Cx ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ} {g b₁ C₁ : ℝ}
      {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b)
      (κ t : ℕ), TB ≤ t → ∀ s : State (Fin n), Act G κ K s.1 →
        exitS Y κ t s ≤ Cx * (Rw J eps epsK b s.1 * (xc G κ s.1 / G.edgeFinset.card)) := by
  classical
  obtain ⟨hcS, -, hcI, -⟩ := hd.nonneg
  have hlam := hd.lam_pos.le
  refine ⟨d.lam / 2 * (|C₂| + |C₂| * β) + d.cS * d.cI * 4, by positivity, ?_⟩
  intro n G _ Y c K J TB g b₁ C₁ eps epsK b hW κ t ht s hs
  set R := Rw J eps epsK b s.1 with hR
  have hR1 : 1 ≤ R := hW.one_le_R s.1
  have hterm : ∀ p ∈ (bd G s.1).filter (fun p => ¬ Linked G κ p.1 p.2),
      d.lam / 2 * (Y.H t (s.1.erase p.1) + Y.H t (insert p.2 s.1)) +
        d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * Y.D t (insert p.2 s.1) ≤
      (d.lam / 2 * (|C₂| + |C₂| * β) + d.cS * d.cI * 4) * R := by
    intro p hp
    obtain ⟨-, hp2, -⟩ := mem_bd.1 (mem_filter.1 hp).1
    have hcard : (insert p.2 s.1).card = s.1.card + 1 := card_insert_of_notMem hp2
    have hsK := hs.2.1
    have h1 : Y.H t (s.1.erase p.1) ≤ |C₂| * R := by
      rcases (s.1.erase p.1).eq_empty_or_nonempty with h | h
      · rw [h, Y.H_empty]; positivity
      · refine (hW.H_le_R t ht _ h ((card_le_card (erase_subset _ _)).trans hsK.le)).trans ?_
        exact mul_le_mul (le_abs_self _) (hW.R_erase_le _ _) (zero_le_one.trans (hW.one_le_R _)) (abs_nonneg _)
    have h2 : Y.H t (insert p.2 s.1) ≤ |C₂| * (β * R) := by
      refine (hW.H_le_R t ht _ (insert_nonempty _ _) (by omega)).trans ?_
      exact mul_le_mul (le_abs_self _) (hW.R_insert_le hβ _ _) (zero_le_one.trans (hW.one_le_R _)) (abs_nonneg _)
    have h3 : d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * Y.D t (insert p.2 s.1) ≤ d.cS * d.cI * 4 := by
      have a1 := Y.D_index t (insert p.2 s.1)
      rw [hcard] at a1
      push_cast at a1
      have a2 := succ_sq_mul_pow_le hd.qi_pos.le hd.qi_le s.1.card
      have hq : 0 ≤ d.qi ^ s.1.card := pow_nonneg hd.qi_pos.le _
      calc _ ≤ d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * (d.cI * (s.1.card + 1)) :=
            mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = d.cS * d.cI * (((s.1.card : ℝ) + 1) ^ 2 * d.qi ^ s.1.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith : 0 ≤ d.lam / 2)
    have h5 : d.cS * d.cI * 4 ≤ d.cS * d.cI * 4 * R := le_mul_of_one_le_right (by positivity) hR1
    linarith
  have h := mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity : (0 : ℝ) ≤ 1 / G.edgeFinset.card)
  rw [sum_const, nsmul_eq_mul] at h
  refine h.trans (le_of_eq ?_)
  unfold xc
  ring

/-- `LS` commutes with finite sums of sources. -/
theorem LS_sum {ι : Type*} (S : Finset ι) (B : Blocks G d.a d.mult) (κ K : ℕ) (mu : ℝ) (σ : ι → State (Fin n) → ℝ)
    (m : ℕ) : LS B κ K mu (fun s => ∑ i ∈ S, σ i s) m = ∑ i ∈ S, LS B κ K mu (σ i) m := by
  simp only [LS, gLev, gsum_sum]
  exact sum_comm

/-- The constant in the bound on the total number of exits. -/
def siteC (d : DC) : ℝ := d.mult * d.a * (4 / (1 - d.lam) + 4 / (1 - √d.lam) ^ 3)

/-- The constant `siteC` is nonnegative. -/
theorem siteC_nonneg (hd : d.Valid) : 0 ≤ siteC d := by
  have h1 : 0 < 1 - d.lam := by linarith [hd.lam_lt]
  have h2 : 0 < 1 - √d.lam := by
    have := Real.sqrt_lt_sqrt hd.lam_pos.le hd.lam_lt
    rw [Real.sqrt_one] at this
    linarith
  unfold siteC; positivity

/-- The exits, counted with weight `1` and summed over all starts, are at most a constant times `κ` times the number
of classes. -/
theorem cross_load_le (hd : d.Valid) (B : Blocks G d.a d.mult) {c K κ : ℕ} {mu : ℝ} (hgeo : Geo d G c K)
    (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √d.lam) / 2) (m : ℕ) :
    LS B κ K mu (fun s => (xc G κ s.1 : ℝ) / G.edgeFinset.card) m ≤ 2 * siteC d * (κ * (classes G κ).card) := by
  have hn : Nonempty (Fin n) := hgeo.conn.nonempty
  have h1 : LS B κ K mu (fun s => (xc G κ s.1 : ℝ) / G.edgeFinset.card) m ≤
      2 * siteC d * (crossEdges G κ).card :=
    exit_count_le hgeo.conn (by simpa using hgeo.two) B hd.a_ge (hgeo.c1.trans hκ) rfl
      (by exact_mod_cast hκE) hd.lam_pos hd.lam_lt hmu0 hmu m
  have h2 : ((crossEdges G κ).card : ℝ) ≤ κ * (classes G κ).card := by
    exact_mod_cast (card_crossEdges_le G κ).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (siteC_nonneg hd)))

/-- The exits, weighted by `Rw` and summed over all starts, are at most a constant times `κ` times the number of
classes. The constant does not depend on the graph. -/
theorem exit_load_le (hd : d.Valid) {g β b₁ C₂ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cx : ℝ, 0 ≤ Cx ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (Y : DecayData d G) {c K J TB : ℕ} {C₁ : ℝ}
      {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ} (_ : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b),
      Geo d G c K → ∀ κ : ℕ, c ≤ κ → κ ≤ G.edgeFinset.card → ∀ m,
        LS Y.B κ K mu (fun s => Rw J eps epsK b s.1 * (xc G κ s.1 / G.edgeFinset.card)) m ≤
          Cx * (κ * (classes G κ).card) := by
  classical
  have hsC := siteC_nonneg hd
  set Cv := 2 / g * (β ^ d.a * d.mult + 2 * siteC d) with hCv
  have hβ0 : 0 < β := by linarith
  have hCv0 : 0 ≤ Cv := by positivity
  refine ⟨4 * (2 * siteC d) + Cv * |C₂|, by positivity, ?_⟩
  intro n G _ Y c K J TB C₁ eps epsK b hW hgeo κ hκ hκE m
  have hE := hgeo.E_pos
  have hmug := hmu.trans (min_le_left _ _)
  have hmul := hmu.trans (min_le_right _ _)
  have h1 := cross_load_le hd Y.B hgeo hκ hκE hmu0.le hmul m
  have hr : (1 : ℝ) ≤ (classes G κ).card := by exact_mod_cast hgeo.classes_pos κ
  set T : ℝ := κ * (classes G κ).card with hT
  have hcT : (c : ℝ) ≤ T := by
    have : (c : ℝ) ≤ κ := by exact_mod_cast hκ
    exact this.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr)
  -- one weight
  have hw : ∀ j ≤ J, LS Y.B κ K mu (fun s => (prodW (b j) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) m ≤
      Cv * ∑ x, (deg G x : ℝ) * (b j x - 1) := by
    intro j hj
    refine (LS_mono hd hE Y.B hmu0.le (fun s _ => ?_) m).trans (weighted_exit_le hgeo.conn
      (by simpa using hgeo.two) Y.B hd.a_ge (hgeo.c1.trans hκ) rfl (by exact_mod_cast hκE) hd.lam_pos hd.lam_lt
      hmu0.le hmul hg hmug (hW.b_mem j) (fun A hA => hW.weight j hj A hA.1 hA.2.1.le) m)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hE.le)
      (sub_nonneg.2 (prodW_bounds (hW.b_mem j) _).1)
    exact_mod_cast card_filter_le _ _
  -- decomposition of `R`
  have hdec : ∀ s : State (Fin n), Rw J eps epsK b s.1 * ((xc G κ s.1 : ℝ) / G.edgeFinset.card) =
      (1 + ∑ j ∈ range J, eps j + epsK) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card) +
      (∑ j ∈ range J, eps j * ((prodW (b (j + 1)) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) +
        epsK * ((prodW (b J) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card))) := by
    intro s
    have : ∑ j ∈ range J, eps j * ((prodW (b (j + 1)) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) =
        (∑ j ∈ range J, eps j * prodW (b (j + 1)) s.1 - ∑ j ∈ range J, eps j) *
          ((xc G κ s.1 : ℝ) / G.edgeFinset.card) := by
      rw [← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [this, Rw]
    ring
  rw [funext hdec, LS_add, LS_add, LS_const_mul, LS_const_mul, LS_sum]
  simp only [LS_const_mul]
  obtain ⟨he0, heK⟩ := hW.eps_nonneg
  obtain ⟨hes, heK1⟩ := hW.eps_sum
  have h2 : ∑ j ∈ range J, eps j * LS Y.B κ K mu
      (fun s => (prodW (b (j + 1)) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) m ≤
      Cv * ∑ j ∈ range J, eps j * ∑ x, (deg G x : ℝ) * (b (j + 1) x - 1) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_left (hw (j + 1) (mem_range.1 hj)) (he0 j)
    linarith
  have h3 := mul_le_mul_of_nonneg_left (hw J le_rfl) heK
  have h4 := mul_le_mul_of_nonneg_left hW.vol_sum hCv0
  have h5 : C₂ * c ≤ |C₂| * T :=
    mul_le_mul (le_abs_self _) hcT (Nat.cast_nonneg _) (abs_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h5 hCv0
  have hT0 : 0 ≤ T := (Nat.cast_nonneg _).trans hcT
  have h7 := mul_le_mul_of_nonneg_left h1
    (add_nonneg (add_nonneg zero_le_one (sum_nonneg fun j _ => he0 j)) heK : 0 ≤ 1 + ∑ j ∈ range J, eps j + epsK)
  have h8 := mul_le_mul_of_nonneg_right (by linarith : 1 + ∑ j ∈ range J, eps j + epsK ≤ 4)
    (by positivity : 0 ≤ 2 * siteC d * T)
  linarith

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

/-- At most `|S|²` blocks lie in `S`. -/
theorem card_blocks_in_le (B : Blocks G d.a d.mult) (S : Finset (Fin n)) :
    (G.edgeFinset.filter fun f => B.A f ⊆ S).card ≤ S.card ^ 2 := by
  classical
  have hs : (G.edgeFinset.filter fun f => B.A f ⊆ S) ⊆ (S ×ˢ S).image fun p => s(p.1, p.2) := by
    intro f hf
    obtain ⟨hfE, hfS⟩ := mem_filter.1 hf
    have hc := (B.conn f hfE).2.1
    have hself := B.self f hfE
    induction f using Sym2.ind with
    | _ u v =>
      exact mem_image.2 ⟨(u, v), mem_product.2 ⟨hfS ((hc u).2 ⟨_, hself, Sym2.mem_mk_left u v⟩),
        hfS ((hc v).2 ⟨_, hself, Sym2.mem_mk_right u v⟩)⟩, rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product, ← sq]

/-- `m² ρ^m` is bounded for `0 ≤ ρ < 1`. -/
theorem exists_sq_mul_pow_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (m : ℝ) ^ 2 * ρ ^ m ≤ C := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_nonneg h0] : |ρ| < 1)
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hC' : ∀ m : ℕ, (m : ℝ) ^ 2 * ρ ^ m ≤ C := fun m => hC ⟨m, rfl⟩
  exact ⟨C, by simpa using hC' 0, hC'⟩

/-- Stops that fill a class of at most `K` sites, with the weight `b₁^|A|` and summed over all starts, are at most a
constant times the number of classes. -/
theorem stop_class_load_le (hd : d.Valid) {g β b₁ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (B : Blocks G d.a d.mult) {c K : ℕ},
      (∀ A : Finset (Fin n), g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β))) →
      Geo d G c K → ∀ κ : ℕ, c ≤ κ → ∀ m,
        LS B κ K mu (stopClass d G κ K b₁) m ≤ Cs * (classes G κ).card := by
  classical
  have hβ0 : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_sq_mul_pow_le (ρ := b₁ / β) (by positivity) ((div_lt_one hβ0).2 hβ)
  refine ⟨C * β ^ d.a, by positivity, ?_⟩
  intro n G _ B c K hwc hgeo κ hκ m
  have hmug := hmu.trans (min_le_left _ _)
  have h1 : ∀ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K d.lam G.edgeFinset.card mu (stopClass d G κ K b₁) m (start G B f) ≤
        ∑ S ∈ classes G κ, if B.A f ⊆ S then (b₁ / β) ^ S.card * β ^ d.a else 0 := by
    intro f hf
    obtain ⟨hfE, hfA⟩ := mem_filter.1 hf
    obtain ⟨z, hz⟩ := hfA.2.2
    refine (stop_class_one hd hg hg1 hb₁ hβ hmu0 hmug hwc hgeo hκ m (s := start G B f) hfA hz).trans ?_
    refine le_trans ?_ (single_le_sum (f := fun S => if B.A f ⊆ S then (b₁ / β) ^ S.card * β ^ d.a else 0)
      (fun S _ => by split_ifs <;> positivity) (cls_mem_classes κ z))
    simp only [ite_eq_left hz.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 (B.card_le f hfE)) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ S ∈ classes G κ, C * β ^ d.a := by
        refine sum_le_sum fun S _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h2 : (((G.edgeFinset.filter (fun f => Act G κ K (B.A f))).filter fun f => B.A f ⊆ S).card : ℝ) ≤
            (S.card : ℝ) ^ 2 := by
          exact_mod_cast (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (card_blocks_in_le B S)
        calc _ ≤ (S.card : ℝ) ^ 2 * ((b₁ / β) ^ S.card * β ^ d.a) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (S.card : ℝ) ^ 2 * (b₁ / β) ^ S.card * β ^ d.a := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hC _) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Stops at size `K`, with the weight `b₁^|A|` and summed over all starts, are at most a constant times
`E (b₁/β)^K`. -/
theorem stop_size_load_le (hd : d.Valid) {g β b₁ mu : ℝ} (hg : 0 < g) (hg1 : g < 1) (hb₁ : 1 ≤ b₁) (hβ : b₁ < β)
    (hmu0 : 0 < mu) (hmu : mu ≤ min (g / 2) ((1 - √d.lam) / 2)) : ∃ Cs : ℝ, 0 ≤ Cs ∧
    ∀ {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (B : Blocks G d.a d.mult) {c K : ℕ},
      (∀ A : Finset (Fin n), g * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β))) →
      Geo d G c K → ∀ κ : ℕ, c ≤ κ → ∀ m,
        LS B κ K mu (stopSize d G κ K b₁) m ≤ Cs * (G.edgeFinset.card * (b₁ / β) ^ K) := by
  classical
  have hβ0 : 0 < β := by linarith
  have hβ1 : 1 ≤ β := by linarith
  refine ⟨β ^ d.a, by positivity, ?_⟩
  intro n G _ B c K hwc hgeo κ hκ m
  have hE := hgeo.E_pos
  have hmug := hmu.trans (min_le_left _ _)
  have hc0 : 0 ≤ d.lam / (2 * G.edgeFinset.card) := div_nonneg hd.lam_pos.le (by positivity)
  have hpt : ∀ u : State (Fin n), Act G κ K u.1 → stopSize d G κ K b₁ u ≤ (b₁ / β) ^ K *
      (d.lam / (2 * G.edgeFinset.card) * ∑ p ∈ (bd G u.1).filter
        (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 u.1)), β ^ (insert p.2 u.1).card) := by
    intro u _
    rw [stopSize, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [mul_sum]
    calc _ = ∑ p ∈ (bd G u.1).filter (fun p => Linked G κ p.1 p.2 ∧ (insert p.2 u.1).card = K),
          (b₁ / β) ^ K * β ^ (insert p.2 u.1).card := by
          refine sum_congr rfl fun p hp => ?_
          rw [(mem_filter.1 hp).2.2, div_pow, div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
          obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨h1, h2, fun h => by have := h.2.1; omega⟩
  refine (LS_mono hd hE B hmu0.le hpt m).trans ?_
  rw [LS_const_mul]
  have h1 : LS B κ K mu (fun u => d.lam / (2 * G.edgeFinset.card) * ∑ p ∈ (bd G u.1).filter
      (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 u.1)), β ^ (insert p.2 u.1).card) m ≤
      G.edgeFinset.card * β ^ d.a := by
    calc _ ≤ ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)), β ^ d.a := by
          refine sum_le_sum fun f hf => ?_
          obtain ⟨hfE, hfA⟩ := mem_filter.1 hf
          exact (stop_const_le hd hg hg1 hβ1 le_rfl hmu0 hmug hwc hgeo hκ m (s := start G B f) hfA).2.trans
            (pow_le_pow_right₀ hβ1 (B.card_le f hfE))
      _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (b₁ / β) ^ K)
  linarith

/-! ## Source -/

/-- The total load on one edge, with the constants of (E1) and (E2). -/
def srcC (d : DC) : ℝ := countConst d.lam * d.mult * d.a * (d.cS * d.cD)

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

/-- The source, summed over all starts, is at most `srcC d` times the sum of the edge entropies. -/
theorem src_load_le (hd : d.Valid) (Y : DecayData d G) {c K κ : ℕ} {mu : ℝ} (hgeo : Geo d G c K) (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √d.lam) / 2) (t m : ℕ) :
    LS Y.B κ K mu (srcS Y t) m ≤ srcC d * ∑ z ∈ G.edgeFinset, Y.jj t z := by
  classical
  have hE := hgeo.E_pos
  have h1 : LS Y.B κ K mu (srcS Y t) m ≤
      LS Y.B κ K mu (fun s => ∑ z ∈ G.edgeFinset, d.cS * d.cD * Y.jj t z * sig G G.edgeFinset.card z s) m := by
    refine sum_le_sum fun f hf => ?_
    obtain ⟨hfE, hfA⟩ := mem_filter.1 hf
    exact gsum_mono hd.lam_pos.le hE (by positivity) bd_le_E (stepInv_good κ K) (fun s hs => srcS_le hd Y t hs.2) m
      ⟨hfA, Y.B.sub f hfE, _, Y.B.conn f hfE, Subset.rfl⟩
  refine h1.trans ?_
  rw [LS_sum, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [LS_const_mul]
  have h2 := load_edge_le hgeo.conn (by simpa using hgeo.two) (K := K) Y.B hd.a_ge (hgeo.c1.trans hκ) rfl
    (by exact_mod_cast hκE) hd.lam_pos hd.lam_lt hmu0 hmu z m
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hd.nonneg.1 hd.nonneg.2.1.le) (Y.jj_nonneg t z))
  refine h3.trans (le_of_eq ?_)
  unfold srcC
  ring

end StrongKDesign.ScaleChain
