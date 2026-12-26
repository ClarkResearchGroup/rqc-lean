import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.PotentialStep
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLogPolynomialInK.Data

/-!
# Loads of the exits, stops and sources for a weighted family of blocks

The statements of `LogLog/Scales/{StepLoads, PotentialStep}.lean` for the starts at the blocks of a weighted family of
load `famLoad d`, with the constants of `Constants.lean`.

## Main results

* `WBlocks.weight_in_le`, `WBlocks.total_le`, `WBlocks.inactive_weight_le`: total weight of the blocks inside a set, of
  all blocks, and of the blocks that are not active.
* `exitLoad_le`, `exitTotal_le`: exits.
* `stopClassLoad_le`, `stopTotal_le`: stops.
* `srcTotal_le`: the entropy source.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset StrongDesign SetChain

/-! ## Weights -/

section Weights

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a : ℕ} {ℓ : ℝ}

omit [DecidableRel G.Adj] in
/-- Every block has a site. -/
private theorem ld_nonempty (W : WBlocks G a ℓ) (i : W.ι) : (W.A i).Nonempty := by
  obtain ⟨z, hz⟩ := W.ne i
  induction z using Sym2.ind with
  | _ u v => exact ⟨u, ((W.conn i).2.1 u).2 ⟨_, hz, Sym2.mem_mk_left u v⟩⟩

omit [DecidableRel G.Adj] in
/-- Every site of a block lies on an edge of the block. -/
private theorem ld_inc (W : WBlocks G a ℓ) (i : W.ι) :
    ∀ x ∈ W.A i, ∃ y, G.Adj x y ∧ s(x, y) ∈ W.Γ i := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := ((W.conn i).2.1 x).1 hx
  obtain ⟨y, rfl⟩ := hxz
  exact ⟨y, W.sub i hz, hz⟩

omit [DecidableRel G.Adj] in
/-- Blocks that contain one of the pairs `f t`, `t ∈ T`, have total weight at most `ℓ |T|`. -/
private theorem ld_hit (W : WBlocks G a ℓ) {τ : Type*} (T : Finset τ) (f : τ → Sym2 (Fin n))
    (I : Finset W.ι) (h : ∀ i ∈ I, ∃ t ∈ T, f t ∈ W.Γ i) : ∑ i ∈ I, W.w i ≤ ℓ * T.card := by
  have h0 : ∀ (i : W.ι) (t : τ), (0 : ℝ) ≤ if f t ∈ W.Γ i then W.w i else 0 := by
    intro i t
    split_ifs
    · exact W.w_nonneg i
    · exact le_rfl
  have h1 : ∀ i ∈ I, W.w i ≤ ∑ t ∈ T, (if f t ∈ W.Γ i then W.w i else 0) := by
    intro i hi
    obtain ⟨t, ht, hft⟩ := h i hi
    calc W.w i = if f t ∈ W.Γ i then W.w i else 0 := (ite_eq_left hft).symm
      _ ≤ _ := single_le_sum (f := fun t => if f t ∈ W.Γ i then W.w i else 0)
          (fun s _ => h0 i s) ht
  calc ∑ i ∈ I, W.w i ≤ ∑ i ∈ I, ∑ t ∈ T, (if f t ∈ W.Γ i then W.w i else 0) := sum_le_sum h1
    _ ≤ ∑ i : W.ι, ∑ t ∈ T, (if f t ∈ W.Γ i then W.w i else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun t _ => h0 i t
    _ = ∑ t ∈ T, ∑ i : W.ι, (if f t ∈ W.Γ i then W.w i else 0) := sum_comm
    _ ≤ ∑ _t ∈ T, ℓ := sum_le_sum fun t _ => W.load (f t)
    _ = ℓ * T.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

omit [DecidableRel G.Adj] in
/-- The blocks inside a set of `s` sites have total weight at most `ℓ s²`. -/
theorem WBlocks.weight_in_le (W : WBlocks G a ℓ) (S : Finset (Fin n)) :
    ∑ i ∈ univ.filter (fun i => W.A i ⊆ S), W.w i ≤ ℓ * (S.card : ℝ) ^ 2 := by
  refine (ld_hit W (S ×ˢ S) (fun p => s(p.1, p.2)) _ fun i hi => ?_).trans_eq ?_
  · have hS := (mem_filter.1 hi).2
    obtain ⟨z, hz⟩ := W.ne i
    induction z using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S := hS (((W.conn i).2.1 u).2 ⟨_, hz, Sym2.mem_mk_left u v⟩)
      have hv : v ∈ S := hS (((W.conn i).2.1 v).2 ⟨_, hz, Sym2.mem_mk_right u v⟩)
      exact ⟨(u, v), mem_product.2 ⟨hu, hv⟩, hz⟩
  · rw [card_product, Nat.cast_mul, sq]

/-- All blocks together have weight at most `ℓ E`. -/
theorem WBlocks.total_le (W : WBlocks G a ℓ) : ∑ i, W.w i ≤ ℓ * G.edgeFinset.card := by
  refine ld_hit W G.edgeFinset id univ fun i _ => ?_
  obtain ⟨z, hz⟩ := W.ne i
  exact ⟨z, SimpleGraph.mem_edgeFinset.2 (W.sub i hz), hz⟩

/-- A connected set of fewer than `K` sites that is not active contains a crossing edge or is a
class. -/
private theorem ld_crossing_or_class {κ K : ℕ} {Γ : Finset (Sym2 (Fin n))} {A : Finset (Fin n)}
    (hconn : ConnOn Γ A) (hsub : (↑Γ : Set (Sym2 (Fin n))) ⊆ G.edgeSet) (hne : A.Nonempty)
    (hK : A.card < K) (h : ¬ Act G κ K A) :
    (∃ e ∈ crossEdges G κ, e ∈ Γ) ∨ A ∈ classes G κ := by
  by_cases hc : ∃ e ∈ crossEdges G κ, e ∈ Γ
  · exact Or.inl hc
  · right
    push Not at hc
    obtain ⟨x, hx⟩ := hne
    have hs := subset_cls_of_connOn hconn hsub (fun e he he' => hc e he' he) hx
    refine mem_classes.2 ⟨x, ?_⟩
    by_contra hne'
    exact h ⟨⟨x, hx⟩, hK, x, hs.ssubset_of_ne (Ne.symm hne')⟩

/-- The ordered pairs of sites inside the classes of at most `a` sites. -/
private def ld_pairs (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (κ a : ℕ) :
    Finset (Fin n × Fin n) :=
  ((classes G κ).filter fun S => S.card ≤ a).biUnion fun S => S ×ˢ S

private theorem ld_mem_pairs {κ : ℕ} {S : Finset (Fin n)} (hS : S ∈ classes G κ) (hSa : S.card ≤ a)
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : (u, v) ∈ ld_pairs G κ a :=
  mem_biUnion.2 ⟨S, mem_filter.2 ⟨hS, hSa⟩, mem_product.2 ⟨hu, hv⟩⟩

private theorem ld_card_pairs_le {κ : ℕ} (hκ : 1 ≤ κ) (a : ℕ) :
    ((ld_pairs G κ a).card : ℝ) ≤ (a : ℝ) ^ 2 * (κ * (classes G κ).card) := by
  have h1 : (ld_pairs G κ a).card ≤ ((classes G κ).filter fun S => S.card ≤ a).card * a ^ 2 := by
    refine card_biUnion_le_card_mul _ _ _ fun S hS => ?_
    rw [card_product, ← sq]
    exact Nat.pow_le_pow_left (mem_filter.1 hS).2 2
  have h2 : ((classes G κ).filter fun S => S.card ≤ a).card ≤ κ * (classes G κ).card :=
    (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ hκ)
  have h3 : (ld_pairs G κ a).card ≤ a ^ 2 * (κ * (classes G κ).card) :=
    (h1.trans (Nat.mul_le_mul_right _ h2)).trans_eq (mul_comm _ _)
  exact_mod_cast h3

/-- `κ` times the number of classes bounds the number of edges between classes. -/
private theorem ld_cross_le [Nonempty (Fin n)] (κ : ℕ) :
    ((crossEdges G κ).card : ℝ) ≤ κ * (classes G κ).card := by
  exact_mod_cast (card_crossEdges_le G κ).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- `WBlocks.inactive_weight_le` for any set `I` of blocks that are not active. -/
private theorem ld_inactive [Nonempty (Fin n)] (W : WBlocks G a ℓ) (hℓ : 0 ≤ ℓ) {κ K : ℕ}
    (hκ : 1 ≤ κ) (haK : a < K) (I : Finset W.ι) (hI : ∀ i ∈ I, ¬ Act G κ K (W.A i)) :
    ∑ i ∈ I, W.w i ≤ ℓ * (1 + (a : ℝ) ^ 2) * (κ * (classes G κ).card) := by
  classical
  have h0 : ∑ i ∈ I.filter (fun i => ∃ e ∈ crossEdges G κ, e ∈ W.Γ i), W.w i +
      ∑ i ∈ I.filter (fun i => ¬ ∃ e ∈ crossEdges G κ, e ∈ W.Γ i), W.w i = ∑ i ∈ I, W.w i :=
    sum_filter_add_sum_filter_not I _ W.w
  have h1 : ∑ i ∈ I.filter (fun i => ∃ e ∈ crossEdges G κ, e ∈ W.Γ i), W.w i ≤
      ℓ * (crossEdges G κ).card :=
    ld_hit W (crossEdges G κ) id _ fun i hi => (mem_filter.1 hi).2
  have h2 : ∑ i ∈ I.filter (fun i => ¬ ∃ e ∈ crossEdges G κ, e ∈ W.Γ i), W.w i ≤
      ℓ * (ld_pairs G κ a).card := by
    refine ld_hit W (ld_pairs G κ a) (fun p => s(p.1, p.2)) _ fun i hi => ?_
    obtain ⟨hiI, hic⟩ := mem_filter.1 hi
    have hcl := (ld_crossing_or_class (W.conn i) (W.sub i) (ld_nonempty W i)
      ((W.card_le i).trans_lt haK) (hI i hiI)).resolve_left hic
    obtain ⟨z, hz⟩ := W.ne i
    induction z using Sym2.ind with
    | _ u v =>
      have hu : u ∈ W.A i := ((W.conn i).2.1 u).2 ⟨_, hz, Sym2.mem_mk_left u v⟩
      have hv : v ∈ W.A i := ((W.conn i).2.1 v).2 ⟨_, hz, Sym2.mem_mk_right u v⟩
      exact ⟨(u, v), ld_mem_pairs hcl (W.card_le i) hu hv, hz⟩
  have h5 := mul_le_mul_of_nonneg_left
    (add_le_add (ld_cross_le (G := G) κ) (ld_card_pairs_le (G := G) hκ a)) hℓ
  linarith only [h0, h1, h2, h5]

open Classical in
/-- The blocks that are not active have weight at most `ℓ (1 + a²) κ` times the number of classes. -/
theorem WBlocks.inactive_weight_le [Nonempty (Fin n)] (W : WBlocks G a ℓ) (hℓ : 0 ≤ ℓ) {κ K : ℕ} (hκ : 1 ≤ κ)
    (haK : a < K) :
    ∑ i ∈ univ.filter (fun i => ¬ Act G κ K (W.A i)), W.w i ≤ ℓ * (1 + (a : ℝ) ^ 2) * (κ * (classes G κ).card) :=
  ld_inactive W hℓ hκ haK _ fun _ hi => (mem_filter.1 hi).2

end Weights

/-! ## Bounds for one start -/

section OneStart

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a κ K : ℕ} {lam E mu : ℝ}

/-- The load of one start on a site is at most the potential `Vu`. -/
private theorem ld_gLev_site_le (hdeg : ∀ x, 1 ≤ deg G x) (ha : 1 ≤ a) (hκ : 1 ≤ κ)
    (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (v : V) (m : ℕ) {s : State V}
    (hs : LevInv G κ K s) :
    gLev G κ K lam E mu (fun s => if v ∈ s.1 then 1 / E else 0) m s ≤ Vu G lam K a v s := by
  classical
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hE : 0 < E := hκ0.trans_le hκE
  have hV0 := Vu_nonneg (G := G) (L := K) hdeg hlam0 hlam1 ha v
  refine gsum_le_of_super hlam0.le hE (om_nonneg hE hmu0) (bd_le_of_eq hEG) (stepInv_levInv κ K)
    (fun t _ => hV0 t) (fun t ht => ?_) m hs
  have h1 := Vu_step (G := G) (L := K) hdeg hlam0 hlam1 hE (div_pos hE hκ0) hmu0 hmu ha v
    (act_card ht.1).1 ht.2.1 ht.2.2 (hκ.trans (le_card_bd_of_act ht.1)) (scale_le hκ hE ht.1)
  have h3 := mul_le_mul_of_nonneg_left (Qs_le_Q (G := G) (inner := fun p => Linked G κ p.1 p.2)
    (act := Act G κ K) (L := K) hlam0.le hE (fun A hA => act_card hA) hV0 t)
    (om_nonneg (κ := κ) hE hmu0)
  rw [div_div_eq_mul_div] at h1
  rw [ite_div, zero_div] at h1
  linarith

/-- The mass of `w - 1` on the boundary, for one start. -/
private theorem ld_gLev_weighted_le {b : V → ℝ} {g : ℝ} (hκ : 1 ≤ κ)
    (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (hg : 0 < g) (hmug : mu ≤ g / 2)
    (hb1 : ∀ x, 1 ≤ b x)
    (hw : ∀ A : Finset V, Act G κ K A →
      g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1)))
    (m : ℕ) {s : State V} (hs : LevInv G κ K s) :
    g / 2 * gLev G κ K lam E mu (fun s => (prodW b s.1 - 1) * ((bd G s.1).card / E)) m s ≤
      (prodW b s.1 - 1) +
        2 * gLev G κ K lam E mu (fun s => (∑ v ∈ s.1, ∑ y ∈ nbr G v, (b y - 1)) / E) m s := by
  classical
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hE : 0 < E := hκ0.trans_le hκE
  have he : ∀ A : Finset V, 0 ≤ prodW b A - 1 := fun A => sub_nonneg.2 (one_le_prodW hb1 A)
  have hc0 : ∀ x, 0 ≤ ∑ y ∈ nbr G x, (b y - 1) := fun x =>
    sum_nonneg fun y _ => sub_nonneg.2 (hb1 y)
  have hom2 : 1 + mu * κ / E ≤ 2 := by
    have h1 : mu ≤ 1 := by linarith only [Real.sqrt_nonneg lam, hmu]
    have h3 : mu * κ / E ≤ 1 := by
      rw [div_le_one hE]
      calc mu * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ E := by rw [one_mul]; exact hκE
    linarith only [h3]
  rw [← gLev_const_mul, ← gLev_const_mul]
  refine gsum_le_of_super_add hlam0.le hE (om_nonneg hE hmu0) (bd_le_of_eq hEG)
    (stepInv_levInv κ K) (W := fun t => prodW b t.1 - 1) (fun t _ => he _) (fun t ht => ?_) m hs
  obtain ⟨h1, h3⟩ := om_facts hE hmu0 ht.1
  refine om_mul_add_le (he _) (by positivity) hg.le hmug
    (div_nonneg (sum_nonneg fun v _ => hc0 v) hE.le) h1 hom2 h3 ?_
  refine (Qs_prodW_sub_one_le hlam0.le hlam1.le hE hb1 t).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (he _)
    have := div_le_div_of_nonneg_right (hw t.1 ht.1) hE.le
    rw [← mul_div_assoc]
    linarith
  · exact div_le_div_of_nonneg_right (sum_bd_snd_le hb1 _) hE.le

end OneStart

/-! ## Sums over the starts -/

section Sums

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a κ K m : ℕ} {ℓ mu : ℝ}

/-- `WLS` commutes with finite sums of sources. -/
private theorem ld_wls_sum {τ : Type*} (S : Finset τ) (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ)
    (σ : τ → State (Fin n) → ℝ) (m : ℕ) :
    WLS d W κ K mu (fun s => ∑ j ∈ S, σ j s) m = ∑ j ∈ S, WLS d W κ K mu (σ j) m := by
  simp only [WLS, gLev, gsum_sum, mul_sum]
  exact sum_comm

/-- `WLS` of the source `0` is `0`. -/
private theorem ld_wls_zero (W : WBlocks G a ℓ) (κ K : ℕ) (mu : ℝ) (m : ℕ) :
    WLS d W κ K mu (fun _ => 0) m = 0 := by
  simp only [WLS, gLev, gsum_zero_source, mul_zero, sum_const_zero]

/-- A bound for every active start gives a bound for `WLS`. -/
private theorem ld_wls_le (W : WBlocks G a ℓ) {σ : State (Fin n) → ℝ} {T : W.ι → ℝ}
    (h : ∀ i, Act G κ K (W.A i) →
      gLev G κ K d.lam G.edgeFinset.card mu σ m (wstart W i) ≤ T i) (hT : ∀ i, 0 ≤ T i) :
    WLS d W κ K mu σ m ≤ ∑ i, W.w i * T i := by
  classical
  unfold WLS
  have h2 : ∀ I : Finset W.ι, ∑ i ∈ I, W.w i * T i ≤ ∑ i, W.w i * T i := fun I =>
    sum_le_sum_of_subset_of_nonneg (subset_univ I) fun i _ _ => mul_nonneg (W.w_nonneg i) (hT i)
  refine le_trans (sum_le_sum fun i hi => ?_) (h2 _)
  exact mul_le_mul_of_nonneg_left (h i (mem_filter.1 hi).2) (W.w_nonneg i)

open Classical in
/-- An inequality between two operator sums for every active start gives one for `WLS`. -/
private theorem ld_wls_combine (W : WBlocks G a ℓ) (x y : ℝ) {σ τ : State (Fin n) → ℝ}
    {P : W.ι → ℝ}
    (h : ∀ i, Act G κ K (W.A i) →
      x * gLev G κ K d.lam G.edgeFinset.card mu σ m (wstart W i) ≤
        P i + y * gLev G κ K d.lam G.edgeFinset.card mu τ m (wstart W i)) (hP : ∀ i, 0 ≤ P i) :
    x * WLS d W κ K mu σ m ≤ ∑ i, W.w i * P i + y * WLS d W κ K mu τ m := by
  have e : ∀ (z : ℝ) (ρ : State (Fin n) → ℝ), z * WLS d W κ K mu ρ m =
      ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)),
        W.w i * (z * gLev G κ K d.lam G.edgeFinset.card mu ρ m (wstart W i)) := by
    intro z ρ
    unfold WLS
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have h1 : ∑ i ∈ univ.filter (fun i => Act G κ K (W.A i)), W.w i * P i ≤ ∑ i, W.w i * P i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      mul_nonneg (W.w_nonneg i) (hP i)
  rw [e x σ, e y τ]
  refine le_trans ?_ (add_le_add h1 le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h i (mem_filter.1 hi).2) (W.w_nonneg i)

/-- The weights of the starts: `∑ w_i (prodW b (A_i) - 1) ≤ β^a ℓ ∑ₓ deg x (b x - 1)`. -/
private theorem ld_start_sum (W : WBlocks G a ℓ) {b : Fin n → ℝ} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β) :
    ∑ i, W.w i * (prodW b (W.A i) - 1) ≤ β ^ a * ℓ * ∑ x, (deg G x : ℝ) * (b x - 1) := by
  have hb0 : ∀ x, 0 ≤ b x - 1 := fun x => sub_nonneg.2 (hb x).1
  have hp : 0 ≤ β ^ a := pow_nonneg (zero_le_one.trans hβ) _
  have h1 : ∀ i, W.w i * (prodW b (W.A i) - 1) ≤
      β ^ a * ∑ x, (if x ∈ W.A i then W.w i else 0) * (b x - 1) := by
    intro i
    have e : ∑ x, (if x ∈ W.A i then W.w i else 0) * (b x - 1) =
        W.w i * ∑ x ∈ W.A i, (b x - 1) := by
      simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]
    have h2 : prodW b (W.A i) - 1 ≤ β ^ a * ∑ x ∈ W.A i, (b x - 1) :=
      (prodW_sub_one_le hb _).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hβ (W.card_le i)) (sum_nonneg fun x _ => hb0 x))
    rw [e]
    exact (mul_le_mul_of_nonneg_left h2 (W.w_nonneg i)).trans_eq (mul_left_comm _ _ _)
  calc ∑ i, W.w i * (prodW b (W.A i) - 1)
      ≤ ∑ i, β ^ a * ∑ x, (if x ∈ W.A i then W.w i else 0) * (b x - 1) :=
        sum_le_sum fun i _ => h1 i
    _ = β ^ a * ∑ x, (∑ i, (if x ∈ W.A i then W.w i else 0)) * (b x - 1) := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
    _ ≤ β ^ a * ∑ x, (ℓ * deg G x) * (b x - 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
          (sum_mem_le (G := G) W.w_nonneg (ld_inc W) W.load x) (hb0 x)) hp
    _ = β ^ a * ℓ * ∑ x, (deg G x : ℝ) * (b x - 1) := by
        simp only [mul_sum]
        exact sum_congr rfl fun x _ => by ring

end Sums

/-! ## Signs of the constants -/

section Signs

variable {d : DC} {β b₁ : ℝ}

private theorem ld_famLoad_nonneg (d : DC) : 0 ≤ famLoad d :=
  add_nonneg (Nat.cast_nonneg _) (by norm_num)

private theorem ld_wSiteC_nonneg (hd : d.Valid) : 0 ≤ wSiteC d := by
  have h1 : 0 < 1 - d.lam := sub_pos.2 hd.lam_lt
  have h2 : 0 < 1 - √d.lam := sqrt_lam_lt hd
  unfold wSiteC
  exact mul_nonneg (mul_nonneg (ld_famLoad_nonneg d) (Nat.cast_nonneg _)) (by positivity)

/-- The numerical facts on the two rates and the gap that the load lemmas use. -/
private theorem ld_room (hd : d.Valid) (hr : Room d β b₁) : 1 ≤ b₁ ∧ 1 ≤ β ∧ gapG d β < 1 ∧
    gapMu d β ≤ gapG d β / 2 ∧ gapMu d β ≤ (1 - √d.lam) / 2 := by
  have h1 : 1 ≤ b₁ := (hr.one_lt_b₁ hd).le
  have h2 : 1 ≤ β := h1.trans hr.lt.le
  have h3 : 0 < d.lam / 2 * (β + 1 / β) := by
    have hl := hd.lam_pos
    have hβ : 0 < β := one_pos.trans_le h2
    positivity
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · unfold gapG
    linarith only [h3]
  · unfold gapMu
    exact min_le_left _ _
  · unfold gapMu
    exact min_le_right _ _

private theorem ld_sizeC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ sizeC d β b₁ := by
  obtain ⟨-, -, -, hH, -, -, -, hC⟩ := hd.nonneg
  have hβ1 : 1 ≤ β := (ld_room hd hr).2.1
  have hβ : 0 < β := one_pos.trans_le hβ1
  have h1 : 0 < β - b₁ := sub_pos.2 hr.lt
  have hC0 : 0 ≤ d.C₀ := zero_le_one.trans hC
  have hF : 0 ≤ Fb β := by
    have h2 : 1 / β ≤ 1 := (div_le_one hβ).2 hβ1
    unfold Fb
    linarith only [h2, hβ1]
  have h3 : 0 ≤ (β + 1 / β) / (β - b₁) := by positivity
  have h4 : 0 ≤ d.cH * (d.C₀ * (1 + (β + 1 / β) / (β - b₁)) + 1) :=
    mul_nonneg hH (add_nonneg (mul_nonneg hC0 (add_nonneg zero_le_one h3)) zero_le_one)
  unfold sizeC
  linarith only [h4, hF, hβ]

private theorem ld_geomC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ geomC d b₁ := by
  obtain ⟨-, -, -, hH, -, -, -, hC⟩ := hd.nonneg
  have hb : 0 < b₁ := one_pos.trans_le (ld_room hd hr).1
  have h1 : 0 < 1 - d.b₀ / b₁ := sub_pos.2 ((div_lt_one hb).2 hr.b₀_lt)
  unfold geomC
  exact mul_nonneg hH (add_nonneg (mul_nonneg (zero_le_one.trans hC) (inv_nonneg.2 h1.le))
    zero_le_one)

private theorem ld_exitC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ exitC d β b₁ := by
  obtain ⟨hcS, -, hcI, -⟩ := hd.nonneg
  have h1 := ld_sizeC_nonneg hd hr
  have h2 : 0 ≤ β := zero_le_one.trans (ld_room hd hr).2.1
  have h3 := hd.lam_pos.le
  unfold exitC
  exact add_nonneg (mul_nonneg (div_nonneg h3 zero_le_two) (add_nonneg h1 (mul_nonneg h1 h2)))
    (mul_nonneg (mul_nonneg (by norm_num) hcS) hcI)

private theorem ld_stopSizeC_nonneg (hd : d.Valid) (hr : Room d β b₁) : 0 ≤ stopSizeC d β := by
  unfold stopSizeC
  exact mul_nonneg (pow_nonneg (zero_le_one.trans (ld_room hd hr).2.1) _) (ld_famLoad_nonneg d)

private theorem ld_stopClassC_nonneg (hd : d.Valid) (hr : Room d β b₁) :
    0 ≤ stopClassC d β b₁ := by
  unfold stopClassC
  exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
    (pow_nonneg (zero_le_one.trans (ld_room hd hr).2.1) _)) (ld_famLoad_nonneg d)

/-- `(m + 1) r^m ≤ 1/(1 - r)`. -/
private theorem ld_succ_mul_pow_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (m : ℕ) :
    ((m : ℝ) + 1) * r ^ m ≤ (1 - r)⁻¹ := by
  have h2 : ((m : ℝ) + 1) * r ^ m ≤ ∑ i ∈ range (m + 1), r ^ i := by
    have : ((m : ℝ) + 1) * r ^ m = ∑ _i ∈ range (m + 1), r ^ m := by simp
    rw [this]
    exact sum_le_sum fun i hi =>
      pow_le_pow_of_le_one h0.le h1.le (Nat.lt_succ_iff.1 (mem_range.1 hi))
  refine h2.trans ?_
  rw [← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun i _ => pow_nonneg h0.le i

/-- `m² ρ^m ≤ 4/(1 - ρ)²`. -/
private theorem ld_sq_mul_pow_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (m : ℕ) :
    (m : ℝ) ^ 2 * ρ ^ m ≤ 4 / (1 - ρ) ^ 2 := by
  obtain ⟨s, hs0, hs1, hss⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ρ = s * s :=
    ⟨√ρ, (sqrt_facts h0 h1).1, (sqrt_facts h0 h1).2.1, (sqrt_facts h0 h1).2.2.1.symm⟩
  subst hss
  have h3 : 0 < 1 - s := sub_pos.2 hs1
  have hsm : 0 ≤ s ^ m := pow_nonneg hs0.le m
  have h4 : (m : ℝ) * s ^ m ≤ (1 - s)⁻¹ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hsm).trans
      (ld_succ_mul_pow_le hs0 hs1 m)
  have h5 : ((m : ℝ) * s ^ m) ^ 2 ≤ ((1 - s)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hsm) h4 2
  have h6 : (1 - s * s) ^ 2 ≤ 4 * (1 - s) ^ 2 := by
    have e : (1 - s * s) ^ 2 = (1 + s) ^ 2 * (1 - s) ^ 2 := by ring
    have h : (1 + s) ^ 2 ≤ 4 := by nlinarith only [hs0, hs1]
    rw [e]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h7 : 0 < (1 - s * s) ^ 2 := pow_pos (sub_pos.2 h1) 2
  have h8 : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ h3.ne'
  rw [le_div_iff₀ h7]
  calc (m : ℝ) ^ 2 * (s * s) ^ m * (1 - s * s) ^ 2
      = ((m : ℝ) * s ^ m) ^ 2 * (1 - s * s) ^ 2 := by rw [mul_pow s s m]; ring
    _ ≤ ((1 - s)⁻¹) ^ 2 * (4 * (1 - s) ^ 2) := mul_le_mul h5 h6 h7.le (sq_nonneg _)
    _ = 4 * ((1 - s)⁻¹ * (1 - s)) ^ 2 := by ring
    _ = 4 := by rw [h8]; norm_num

end Signs

/-! ## Loads of the starts on sites and edges -/

section SiteLoads

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c K κ : ℕ} {mu : ℝ}

/-- The load of all starts on one site. -/
private theorem ld_load_site (hd : d.Valid) (hg : Geo d G c K) (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ (1 - √d.lam) / 2) (v : Fin n) (m : ℕ) :
    WLS d W κ K mu (fun s => if v ∈ s.1 then 1 / (G.edgeFinset.card : ℝ) else 0) m ≤
      wSiteC d := by
  have hdeg : ∀ x, 1 ≤ deg G x := one_le_deg G hg.conn (by simpa using hg.two)
  have hκE' : (κ : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE
  have h1 : ∀ i, Act G κ K (W.A i) →
      gLev G κ K d.lam G.edgeFinset.card mu
        (fun s => if v ∈ s.1 then 1 / (G.edgeFinset.card : ℝ) else 0) m (wstart W i) ≤
      Vu G d.lam K d.a v (W.A i, W.Γ i, (W.A i).card) := fun i hi =>
    ld_gLev_site_le hdeg hd.a_ge (hg.c1.trans hκ) rfl hκE' hd.lam_pos hd.lam_lt hmu0 hmu v m
      (s := wstart W i) ⟨hi, le_rfl, hi.2.1⟩
  refine (ld_wls_le (d := d) W h1 fun i =>
    Vu_nonneg hdeg hd.lam_pos hd.lam_lt hd.a_ge v _).trans ?_
  unfold wSiteC
  exact start_Vu_le (G := G) (w := W.w) (A₀ := W.A) (Γ₀ := W.Γ) hdeg hd.lam_pos hd.lam_lt hd.a_ge v
    (ld_famLoad_nonneg d) W.w_nonneg (fun i => (ld_nonempty W i).card_pos) W.card_le (ld_inc W)
    W.load

/-- The load of all starts on one edge. -/
private theorem ld_load_edge (hd : d.Valid) (hg : Geo d G c K) (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ (1 - √d.lam) / 2) (z : Sym2 (Fin n)) (m : ℕ) :
    WLS d W κ K mu (sig G G.edgeFinset.card z) m ≤ countConst d.lam * famLoad d * d.a := by
  have hdeg : ∀ x, 1 ≤ deg G x := one_le_deg G hg.conn (by simpa using hg.two)
  have hκ1 : 1 ≤ κ := hg.c1.trans hκ
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ1
  have hκE' : (κ : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE
  have hEs : (1 : ℝ) ≤ G.edgeFinset.card / κ := (one_le_div hκ0).2 hκE'
  have h1 : ∀ i, Act G κ K (W.A i) →
      gLev G κ K d.lam G.edgeFinset.card mu (sig G G.edgeFinset.card z) m (wstart W i) ≤
      Psi G d.lam mu (G.edgeFinset.card / κ) K d.a z (W.A i, W.Γ i, (W.A i).card) := fun i hi =>
    gLev_sig_le_Psi hdeg hd.a_ge hκ1 rfl hκE' hd.lam_pos hd.lam_lt hmu0 hmu z m
      (s := wstart W i) ⟨hi, le_rfl, hi.2.1⟩
  refine (ld_wls_le (d := d) W h1 fun i =>
    Psi_nonneg hdeg hd.lam_pos hd.lam_lt hmu0 hmu hEs hd.a_ge z _).trans ?_
  exact start_Psi_le (G := G) (w := W.w) (A₀ := W.A) (Γ₀ := W.Γ) hdeg hd.lam_pos hd.lam_lt hmu0 hmu
    hEs hd.a_ge z (ld_famLoad_nonneg d) W.w_nonneg (fun i => (ld_nonempty W i).card_pos) W.card_le
    (ld_inc W) W.load

/-- `ld_load_site` for a nonnegative combination of sites. -/
private theorem ld_load_sites (hd : d.Valid) (hg : Geo d G c K) (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ (1 - √d.lam) / 2) {f : Fin n → ℝ} (hf : ∀ v, 0 ≤ f v) (m : ℕ) :
    WLS d W κ K mu (fun s => (∑ v ∈ s.1, f v) / G.edgeFinset.card) m ≤
      wSiteC d * ∑ v, f v := by
  have e : (fun s : State (Fin n) => (∑ v ∈ s.1, f v) / (G.edgeFinset.card : ℝ)) =
      fun s => ∑ v, f v * (if v ∈ s.1 then 1 / (G.edgeFinset.card : ℝ) else 0) := by
    funext s
    simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter, sum_div, mul_one_div]
  rw [e, ld_wls_sum, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [WLS_const_mul]
  exact (mul_le_mul_of_nonneg_left (ld_load_site hd hg hκ hκE W hmu0 hmu v m) (hf v)).trans_eq
    (mul_comm _ _)

open Classical in
/-- The exits, counted with weight `1` and summed over all starts. -/
private theorem ld_cross_load (hd : d.Valid) (hg : Geo d G c K) (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ (1 - √d.lam) / 2) (m : ℕ) :
    WLS d W κ K mu (fun s => (xc G κ s.1 : ℝ) / G.edgeFinset.card) m ≤
      2 * wSiteC d * (κ * (classes G κ).card) := by
  have hn : Nonempty (Fin n) := hg.conn.nonempty
  have hE := hg.E_pos
  have h1 : WLS d W κ K mu (fun s => (xc G κ s.1 : ℝ) / G.edgeFinset.card) m ≤
      WLS d W κ K mu (fun s => (∑ v ∈ s.1, (((crossEdges G κ).filter fun z => v ∈ z).card : ℝ)) /
        G.edgeFinset.card) m := by
    refine WLS_mono hd hE W hmu0 (fun s _ => ?_) m
    refine div_le_div_of_nonneg_right ?_ hE.le
    have h : xc G κ s.1 ≤ ∑ v ∈ s.1, ((crossEdges G κ).filter fun z => v ∈ z).card :=
      card_exit_le (G := G) κ s.1
    exact_mod_cast h
  have h2 : WLS d W κ K mu (fun s =>
      (∑ v ∈ s.1, (((crossEdges G κ).filter fun z => v ∈ z).card : ℝ)) / G.edgeFinset.card) m ≤
      wSiteC d * ∑ v : Fin n, (((crossEdges G κ).filter fun z => v ∈ z).card : ℝ) :=
    ld_load_sites hd hg hκ hκE W hmu0 hmu (fun _ => Nat.cast_nonneg _) m
  have h3 : ∑ v : Fin n, (((crossEdges G κ).filter fun z => v ∈ z).card : ℝ) ≤
      2 * ((crossEdges G κ).card : ℝ) := by
    exact_mod_cast sum_card_cross_eq (G := G) κ
  have h4 : 2 * ((crossEdges G κ).card : ℝ) ≤ 2 * (κ * (classes G κ).card) :=
    mul_le_mul_of_nonneg_left (ld_cross_le κ) zero_le_two
  have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (ld_wSiteC_nonneg hd)
  exact (h1.trans (h2.trans h5)).trans_eq (by ring)

/-- The exit mass for one weight `w - 1`, summed over all starts. -/
private theorem ld_weighted (hd : d.Valid) (hg : Geo d G c K) (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ (1 - √d.lam) / 2) {g β : ℝ} (hg0 : 0 < g) (hmug : mu ≤ g / 2) (hβ : 1 ≤ β)
    {b : Fin n → ℝ} (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β)
    (hw : ∀ A : Finset (Fin n), Act G κ K A →
      g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - d.lam / 2 * (b p.2 + 1 / b p.1))) (m : ℕ) :
    WLS d W κ K mu (fun s => (prodW b s.1 - 1) * ((bd G s.1).card / (G.edgeFinset.card : ℝ))) m ≤
      2 / g * (β ^ d.a * famLoad d + 2 * wSiteC d) * ∑ x, (deg G x : ℝ) * (b x - 1) := by
  have hb1 : ∀ x, 1 ≤ b x := fun x => (hb x).1
  have hκE' : (κ : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hκE
  have h1 : g / 2 * WLS d W κ K mu
      (fun s => (prodW b s.1 - 1) * ((bd G s.1).card / (G.edgeFinset.card : ℝ))) m ≤
      ∑ i, W.w i * (prodW b (W.A i) - 1) + 2 * WLS d W κ K mu
        (fun s => (∑ v ∈ s.1, ∑ y ∈ nbr G v, (b y - 1)) / (G.edgeFinset.card : ℝ)) m := by
    refine ld_wls_combine W (g / 2) 2 (P := fun i => prodW b (W.A i) - 1) (fun i hi => ?_)
      fun i => sub_nonneg.2 (one_le_prodW hb1 _)
    exact ld_gLev_weighted_le (hg.c1.trans hκ) rfl hκE' hd.lam_pos hd.lam_lt hmu0 hmu hg0 hmug hb1
      hw m (s := wstart W i) ⟨hi, le_rfl, hi.2.1⟩
  have e : ∑ v, ∑ y ∈ nbr G v, (b y - 1) = ∑ x, (deg G x : ℝ) * (b x - 1) :=
    sum_sum_nbr G fun y => b y - 1
  have h3 : WLS d W κ K mu
      (fun s => (∑ v ∈ s.1, ∑ y ∈ nbr G v, (b y - 1)) / (G.edgeFinset.card : ℝ)) m ≤
      wSiteC d * ∑ x, (deg G x : ℝ) * (b x - 1) := by
    rw [← e]
    exact ld_load_sites hd hg hκ hκE W hmu0 hmu
      (fun v => sum_nonneg fun y _ => sub_nonneg.2 (hb1 y)) m
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (ld_start_sum W hβ hb)
    (mul_le_mul_of_nonneg_left h3 zero_le_two))) (div_nonneg zero_le_two hg0.le : 0 ≤ 2 / g)
  have e1 : ∀ T : ℝ, 2 / g * (g / 2 * T) = T := fun T => by field_simp
  rw [e1] at h4
  exact h4.trans_eq (by ring)

end SiteLoads

/-! ## Loads -/

variable {n : ℕ} {d : DC} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {β b₁ : ℝ} {Y : DecayData d G}
  {c K J TB : ℕ} {eps : ℕ → ℝ} {epsK : ℝ} {b : ℕ → Fin n → ℝ}

/-- **Exits, weighted with `Rw`**, summed over all starts. -/
theorem exitLoad_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K) {κ : ℕ}
    (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (m : ℕ) :
    WLS d W κ K (gapMu d β) (fun s => Rw J eps epsK b s.1 * (xc G κ s.1 / G.edgeFinset.card)) m ≤
      exitLoadC d β b₁ * (κ * (classes G κ).card) := by
  obtain ⟨-, hβ1, -, hmug, hmul⟩ := ld_room hd hr
  have hg0 := hr.gapG_pos
  have hmu0 := hr.gapMu_pos hd
  have hE := hg.E_pos
  have hsC := ld_wSiteC_nonneg hd
  have hfl := ld_famLoad_nonneg d
  have hC2 := ld_sizeC_nonneg hd hr
  have hβ0 : 0 ≤ β ^ d.a := pow_nonneg (zero_le_one.trans hβ1) _
  obtain ⟨Cv, hCv⟩ : ∃ x : ℝ, x = 2 / gapG d β * (β ^ d.a * famLoad d + 2 * wSiteC d) := ⟨_, rfl⟩
  have hCv0 : 0 ≤ Cv := by
    rw [hCv]
    exact mul_nonneg (div_nonneg zero_le_two hg0.le)
      (add_nonneg (mul_nonneg hβ0 hfl) (mul_nonneg zero_le_two hsC))
  have hC : exitLoadC d β b₁ = 4 * (2 * wSiteC d) + Cv * sizeC d β b₁ := by
    unfold exitLoadC
    rw [hCv]
  have h1 := ld_cross_load hd hg hκ hκE W hmu0.le hmul m
  have hr1 : (1 : ℝ) ≤ (classes G κ).card := by exact_mod_cast hg.classes_pos κ
  have hcT : (c : ℝ) ≤ κ * (classes G κ).card := by
    have h : (c : ℝ) ≤ κ := by exact_mod_cast hκ
    exact h.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hr1)
  have hT0 : (0 : ℝ) ≤ κ * (classes G κ).card := (Nat.cast_nonneg _).trans hcT
  -- one weight
  have hw : ∀ j ≤ J, WLS d W κ K (gapMu d β)
      (fun s => (prodW (b j) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) m ≤
      Cv * ∑ x, (deg G x : ℝ) * (b j x - 1) := by
    intro j hj
    rw [hCv]
    refine (WLS_mono hd hE W hmu0.le (fun s _ => ?_) m).trans (ld_weighted hd hg hκ hκE W hmu0.le
      hmul hg0 hmug hβ1 (hW.b_mem j) (fun A hA => hW.weight j hj A hA.1 hA.2.1.le) m)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hE.le)
      (sub_nonneg.2 (prodW_bounds (hW.b_mem j) _).1)
    classical exact_mod_cast card_filter_le _ _
  -- decomposition of `Rw`
  have hdec : ∀ s : State (Fin n), Rw J eps epsK b s.1 * ((xc G κ s.1 : ℝ) / G.edgeFinset.card) =
      (1 + ∑ j ∈ range J, eps j + epsK) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card) +
      (∑ j ∈ range J, eps j *
          ((prodW (b (j + 1)) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) +
        epsK * ((prodW (b J) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card))) := by
    intro s
    have : ∑ j ∈ range J, eps j *
        ((prodW (b (j + 1)) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) =
        (∑ j ∈ range J, eps j * prodW (b (j + 1)) s.1 - ∑ j ∈ range J, eps j) *
          ((xc G κ s.1 : ℝ) / G.edgeFinset.card) := by
      rw [← sum_sub_distrib, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [this, Rw]
    ring
  rw [funext hdec, WLS_add, WLS_add, WLS_const_mul, WLS_const_mul, ld_wls_sum]
  simp only [WLS_const_mul]
  obtain ⟨he0, heK⟩ := hW.eps_nonneg
  obtain ⟨hes, heK1⟩ := hW.eps_sum
  have h2 : ∑ j ∈ range J, eps j * WLS d W κ K (gapMu d β)
      (fun s => (prodW (b (j + 1)) s.1 - 1) * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) m ≤
      Cv * ∑ j ∈ range J, eps j * ∑ x, (deg G x : ℝ) * (b (j + 1) x - 1) := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    exact (mul_le_mul_of_nonneg_left (hw (j + 1) (mem_range.1 hj)) (he0 j)).trans_eq
      (mul_left_comm _ _ _)
  have h3 := (mul_le_mul_of_nonneg_left (hw J le_rfl) heK).trans_eq (mul_left_comm _ _ _)
  have h4 := mul_le_mul_of_nonneg_left
    (hW.vol_sum.trans (mul_le_mul_of_nonneg_left hcT hC2)) hCv0
  have h7 := mul_le_mul_of_nonneg_left h1
    (add_nonneg (add_nonneg zero_le_one (sum_nonneg fun j _ => he0 j)) heK :
      0 ≤ 1 + ∑ j ∈ range J, eps j + epsK)
  have h8 := mul_le_mul_of_nonneg_right
    (by linarith only [hes, heK1] : 1 + ∑ j ∈ range J, eps j + epsK ≤ 4)
    (mul_nonneg (mul_nonneg zero_le_two hsC) hT0)
  rw [mul_add] at h4
  rw [hC]
  refine (add_le_add (h7.trans h8) ((add_le_add h2 h3).trans h4)).trans_eq ?_
  ring

/-- The exits from one active set. -/
private theorem ld_exitS_le (hd : d.Valid) {g C₁ C₂ : ℝ} (hβ : 1 ≤ β) (hC₂ : 0 ≤ C₂)
    (hW : WeightHyp Y c K J TB g β b₁ C₁ C₂ eps epsK b) {κ t : ℕ} (ht : TB ≤ t)
    {s : State (Fin n)} (hs : Act G κ K s.1) :
    exitS Y κ t s ≤ (d.lam / 2 * (C₂ + C₂ * β) + 4 * d.cS * d.cI) *
      (Rw J eps epsK b s.1 * ((xc G κ s.1 : ℝ) / G.edgeFinset.card)) := by
  classical
  obtain ⟨hcS, -, hcI, -⟩ := hd.nonneg
  have hlam := hd.lam_pos.le
  have hqi := hd.qi_pos.le
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = Rw J eps epsK b s.1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact hW.one_le_R s.1
  have hterm : ∀ p ∈ (bd G s.1).filter (fun p => ¬ Linked G κ p.1 p.2),
      d.lam / 2 * (Y.H t (s.1.erase p.1) + Y.H t (insert p.2 s.1)) +
        d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * Y.D t (insert p.2 s.1) ≤
      (d.lam / 2 * (C₂ + C₂ * β) + 4 * d.cS * d.cI) * R := by
    intro p hp
    obtain ⟨-, hp2, -⟩ := mem_bd.1 (mem_filter.1 hp).1
    have hcard : (insert p.2 s.1).card = s.1.card + 1 := card_insert_of_notMem hp2
    have hsK := hs.2.1
    have h1 : Y.H t (s.1.erase p.1) ≤ C₂ * R := by
      rcases (s.1.erase p.1).eq_empty_or_nonempty with h | h
      · rw [h, Y.H_empty]
        exact mul_nonneg hC₂ (zero_le_one.trans hR1)
      · rw [hR]
        exact (hW.H_le_R t ht _ h ((card_le_card (erase_subset _ _)).trans hsK.le)).trans
          (mul_le_mul_of_nonneg_left (hW.R_erase_le _ _) hC₂)
    have h2 : Y.H t (insert p.2 s.1) ≤ C₂ * (β * R) := by
      rw [hR]
      exact (hW.H_le_R t ht _ (insert_nonempty _ _) (by omega)).trans
        (mul_le_mul_of_nonneg_left (hW.R_insert_le hβ _ _) hC₂)
    have h3 : d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * Y.D t (insert p.2 s.1) ≤
        d.cS * d.cI * 4 := by
      have a1 := Y.D_index t (insert p.2 s.1)
      rw [hcard] at a1
      push_cast at a1
      have a2 := succ_sq_mul_pow_le hqi hd.qi_le s.1.card
      have a3 : (0 : ℝ) ≤ d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) :=
        mul_nonneg hcS (mul_nonneg (by positivity) (pow_nonneg hqi _))
      calc _ ≤ d.cS * ((s.1.card + 1) * d.qi ^ s.1.card) * (d.cI * (s.1.card + 1)) :=
            mul_le_mul_of_nonneg_left a1 a3
        _ = d.cS * d.cI * (((s.1.card : ℝ) + 1) ^ 2 * d.qi ^ s.1.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (mul_nonneg hcS hcI)
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg hlam zero_le_two)
    have h5 : d.cS * d.cI * 4 ≤ d.cS * d.cI * 4 * R :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg hcS hcI) (by norm_num)) hR1
    linarith only [h3, h4, h5]
  have h := mul_le_mul_of_nonneg_left (sum_le_sum hterm)
    (by positivity : (0 : ℝ) ≤ 1 / G.edgeFinset.card)
  rw [sum_const, nsmul_eq_mul] at h
  rw [← hR]
  refine h.trans (le_of_eq ?_)
  unfold xc
  ring

/-- **The exits in (E1)**, summed over all starts, for all times `t ≥ TB`. -/
theorem exitTotal_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K) {κ : ℕ}
    (hκ : c ≤ κ) (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) {t : ℕ} (ht : TB ≤ t) (m : ℕ) :
    WLS d W κ K (gapMu d β) (exitS Y κ t) m ≤ exitC d β b₁ * exitLoadC d β b₁ * (κ * phi0 G c κ) := by
  have hβ1 := (ld_room hd hr).2.1
  have hC2 := ld_sizeC_nonneg hd hr
  have h1 : WLS d W κ K (gapMu d β) (exitS Y κ t) m ≤ WLS d W κ K (gapMu d β)
      (fun s => exitC d β b₁ * (Rw J eps epsK b s.1 * ((xc G κ s.1 : ℝ) / G.edgeFinset.card))) m :=
    WLS_mono hd hg.E_pos W (hr.gapMu_pos hd).le
      (fun s hs => ld_exitS_le (Y := Y) hd hβ1 hC2 hW ht hs) m
  rw [WLS_const_mul] at h1
  unfold phi0
  split_ifs with hc
  · have hx : ∀ s : State (Fin n),
        Rw J eps epsK b s.1 * ((xc G κ s.1 : ℝ) / G.edgeFinset.card) = 0 := by
      intro s
      have h : xc G κ s.1 = 0 := by
        classical
        rw [hc]
        exact card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => h (hg.linked_c _ _))
      rw [h, Nat.cast_zero, zero_div, mul_zero]
    rw [funext hx, ld_wls_zero] at h1
    exact h1.trans_eq (by ring)
  · exact h1.trans ((mul_le_mul_of_nonneg_left (exitLoad_le hd hr hW hg hκ hκE W m)
      (ld_exitC_nonneg hd hr)).trans_eq (mul_assoc _ _ _).symm)

/-- **Stops that fill a class of at most `K` sites**, summed over all starts. -/
theorem stopClassLoad_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K) {κ : ℕ}
    (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (m : ℕ) :
    WLS d W κ K (gapMu d β) (stopClass d G κ K b₁) m ≤ stopClassC d β b₁ * (classes G κ).card := by
  obtain ⟨hb1, hβ1, hg1, hmug, -⟩ := ld_room hd hr
  have hg0 := hr.gapG_pos
  have hmu0 := hr.gapMu_pos hd
  have hb0 : 0 < b₁ := one_pos.trans_le hb1
  have hβ0 : 0 < β := one_pos.trans_le hβ1
  have hρ0 : 0 < b₁ / β := div_pos hb0 hβ0
  have hρ1 : b₁ / β < 1 := (div_lt_one hβ0).2 hr.lt
  have hpos : ∀ S : Finset (Fin n), 0 ≤ (b₁ / β) ^ S.card * β ^ d.a := fun S =>
    mul_nonneg (pow_nonneg hρ0.le _) (pow_nonneg hβ0.le _)
  have hite : ∀ i, ∀ S : Finset (Fin n),
      0 ≤ if W.A i ⊆ S then (b₁ / β) ^ S.card * β ^ d.a else 0 := by
    intro i S
    split_ifs
    · exact hpos S
    · exact le_rfl
  have hpt : ∀ i, Act G κ K (W.A i) →
      gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (stopClass d G κ K b₁) m (wstart W i) ≤
        ∑ S ∈ classes G κ, (if W.A i ⊆ S then (b₁ / β) ^ S.card * β ^ d.a else 0) := by
    intro i hi
    obtain ⟨z, hz⟩ := hi.2.2
    have h1 : gLev G κ K d.lam G.edgeFinset.card (gapMu d β) (stopClass d G κ K b₁) m
        (wstart W i) ≤ (b₁ / β) ^ (cls G κ z).card * β ^ (W.A i).card :=
      stop_class_one hd hg0 hg1 hb1 hr.lt hmu0 hmug hW.weight_const hg hκ m (s := wstart W i) hi hz
    have h2 : (b₁ / β) ^ (cls G κ z).card * β ^ (W.A i).card ≤
        (b₁ / β) ^ (cls G κ z).card * β ^ d.a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 (W.card_le i)) (pow_nonneg hρ0.le _)
    have h3 : (if W.A i ⊆ cls G κ z then (b₁ / β) ^ (cls G κ z).card * β ^ d.a else 0) =
        (b₁ / β) ^ (cls G κ z).card * β ^ d.a := ite_eq_left hz.1
    refine h1.trans (h2.trans (h3.ge.trans ?_))
    exact single_le_sum (f := fun S => if W.A i ⊆ S then (b₁ / β) ^ S.card * β ^ d.a else 0)
      (fun S _ => hite i S) (cls_mem_classes κ z)
  refine (ld_wls_le (d := d) W hpt fun i => sum_nonneg fun S _ => hite i S).trans ?_
  calc ∑ i, W.w i * ∑ S ∈ classes G κ, (if W.A i ⊆ S then (b₁ / β) ^ S.card * β ^ d.a else 0)
      = ∑ S ∈ classes G κ, (∑ i ∈ univ.filter (fun i => W.A i ⊆ S), W.w i) *
          ((b₁ / β) ^ S.card * β ^ d.a) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [sum_mul, sum_filter]
        exact sum_congr rfl fun i _ => by rw [mul_ite, mul_zero]
    _ ≤ ∑ _S ∈ classes G κ, stopClassC d β b₁ := by
        refine sum_le_sum fun S _ => ?_
        calc _ ≤ famLoad d * (S.card : ℝ) ^ 2 * ((b₁ / β) ^ S.card * β ^ d.a) :=
              mul_le_mul_of_nonneg_right (W.weight_in_le S) (hpos S)
          _ = famLoad d * β ^ d.a * ((S.card : ℝ) ^ 2 * (b₁ / β) ^ S.card) := by ring
          _ ≤ famLoad d * β ^ d.a * (4 / (1 - b₁ / β) ^ 2) :=
              mul_le_mul_of_nonneg_left (ld_sq_mul_pow_le hρ0 hρ1 _)
                (mul_nonneg (ld_famLoad_nonneg d) (pow_nonneg hβ0.le _))
          _ = stopClassC d β b₁ := by unfold stopClassC; ring
    _ = stopClassC d β b₁ * (classes G κ).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Stops at the size cut-off `K`**, summed over all starts. -/
private theorem ld_stopSizeLoad_le (hd : d.Valid) (hr : Room d β b₁)
    (hwc : ∀ A : Finset (Fin n),
      gapG d β * (bd G A).card ≤ ∑ _p ∈ bd G A, (1 - d.lam / 2 * (β + 1 / β)))
    (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (m : ℕ) :
    WLS d W κ K (gapMu d β) (stopSize d G κ K b₁) m ≤
      stopSizeC d β * (G.edgeFinset.card * (b₁ / β) ^ K) := by
  classical
  obtain ⟨hb1, hβ1, hg1, hmug, -⟩ := ld_room hd hr
  have hg0 := hr.gapG_pos
  have hmu0 := hr.gapMu_pos hd
  have hb0 : 0 < b₁ := one_pos.trans_le hb1
  have hβ0 : 0 < β := one_pos.trans_le hβ1
  have hρ : 0 ≤ (b₁ / β) ^ K := pow_nonneg (div_pos hb0 hβ0).le _
  have hE := hg.E_pos
  have hc0 : 0 ≤ d.lam / (2 * G.edgeFinset.card) := div_nonneg hd.lam_pos.le (by positivity)
  have hpt : ∀ u : State (Fin n), Act G κ K u.1 → stopSize d G κ K b₁ u ≤ (b₁ / β) ^ K *
      (d.lam / (2 * G.edgeFinset.card) * ∑ p ∈ (bd G u.1).filter
        (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 u.1)),
          β ^ (insert p.2 u.1).card) := by
    intro u _
    rw [stopSize, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    rw [mul_sum]
    calc _ = ∑ p ∈ (bd G u.1).filter
            (fun p => Linked G κ p.1 p.2 ∧ (insert p.2 u.1).card = K),
          (b₁ / β) ^ K * β ^ (insert p.2 u.1).card := by
          refine sum_congr rfl fun p hp => ?_
          rw [(mem_filter.1 hp).2.2, div_pow, div_mul_cancel₀ _ (pow_pos hβ0 _).ne']
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ =>
            mul_nonneg hρ (pow_nonneg hβ0.le _)
          obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨h1, h2, fun h => by have := h.2.1; omega⟩
  refine (WLS_mono hd hE W hmu0.le hpt m).trans ?_
  rw [WLS_const_mul]
  have h1 : WLS d W κ K (gapMu d β) (fun u => d.lam / (2 * G.edgeFinset.card) *
      ∑ p ∈ (bd G u.1).filter (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 u.1)),
        β ^ (insert p.2 u.1).card) m ≤ ∑ i, W.w i * β ^ d.a := by
    refine ld_wls_le W (T := fun _ => β ^ d.a) (fun i hi => ?_) fun _ => pow_nonneg hβ0.le _
    exact (stop_const_le hd hg0 hg1 hβ1 le_rfl hmu0 hmug hwc hg hκ m (s := wstart W i) hi).2.trans
      (pow_le_pow_right₀ hβ1 (W.card_le i))
  have h2 : ∑ i, W.w i * β ^ d.a ≤ famLoad d * G.edgeFinset.card * β ^ d.a := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right W.total_le (pow_nonneg hβ0.le _)
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) hρ).trans_eq ?_
  unfold stopSizeC
  ring

/-- **The stops in (E1)**, summed over all starts. -/
theorem stopTotal_le (hd : d.Valid) (hr : Room d β b₁)
    (hW : WeightHyp Y c K J TB (gapG d β) β b₁ (geomC d b₁) (sizeC d β b₁) eps epsK b) (hg : Geo d G c K)
    (hEK : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ 1) {κ : ℕ} (hκ : c ≤ κ) (W : WBlocks G d.a (famLoad d)) (t m : ℕ) :
    WLS d W κ K (gapMu d β) (stopS Y κ K t) m ≤
      geomC d b₁ * (stopClassC d β b₁ + stopSizeC d β) * (κ * phi G c κ K (b₁ / β)) := by
  obtain ⟨hb1, hβ1, -, -, -⟩ := ld_room hd hr
  have hC1 := ld_geomC_nonneg hd hr
  have hCa := ld_stopClassC_nonneg hd hr
  have hCb := ld_stopSizeC_nonneg hd hr
  have hρ : 0 ≤ (b₁ / β) ^ K :=
    pow_nonneg (div_nonneg (zero_le_one.trans hb1) (zero_le_one.trans hβ1)) _
  have h1 := WLS_mono hd hg.E_pos W (hr.gapMu_pos hd).le
    (fun s hs => stopS_le hd Y (κ := κ) hg hb1 hC1 hW.H_geom t hs) m
  rw [WLS_const_mul, WLS_add, WLS_const_mul] at h1
  have h2 := stopClassLoad_le hd hr hW hg hκ W m
  have h3 := ld_stopSizeLoad_le hd hr hW.weight_const hg hκ W m
  have hκ1 : (1 : ℝ) ≤ κ := by exact_mod_cast hg.c1.trans hκ
  refine h1.trans ((mul_le_mul_of_nonneg_left ?_ hC1).trans_eq (mul_assoc _ _ _).symm)
  rw [add_mul]
  unfold phi
  split_ifs with hc
  · have h0 : 0 ≤ (n : ℝ) ^ 2 * (b₁ / β) ^ K := mul_nonneg (sq_nonneg _) hρ
    have h4 : (G.edgeFinset.card : ℝ) * (b₁ / β) ^ K ≤ κ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K) :=
      (mul_le_mul_of_nonneg_right E_le_sq hρ).trans (le_mul_of_one_le_left h0 hκ1)
    have h5 := mul_le_mul_of_nonneg_left h4 hCb
    have h6 : 0 ≤ stopClassC d β b₁ * (κ * ((n : ℝ) ^ 2 * (b₁ / β) ^ K)) :=
      mul_nonneg hCa (mul_nonneg (Nat.cast_nonneg _) h0)
    rw [zero_mul]
    exact add_le_add h6 (h3.trans h5)
  · have hr1 : (1 : ℝ) ≤ (classes G κ).card := by exact_mod_cast hg.classes_pos κ
    have h4 : ((classes G κ).card : ℝ) ≤ κ * (classes G κ).card :=
      le_mul_of_one_le_left (zero_le_one.trans hr1) hκ1
    have h5 := mul_le_mul_of_nonneg_left h4 hCa
    have h6 := mul_le_mul_of_nonneg_left (hEK.trans (hr1.trans h4)) hCb
    rw [one_mul]
    exact add_le_add (h2.trans h5) (h3.trans h6)

/-- **The entropy source**, summed over all starts. -/
theorem srcTotal_le (hd : d.Valid) (hr : Room d β b₁) (hg : Geo d G c K) {κ : ℕ} (hκ : c ≤ κ)
    (hκE : κ ≤ G.edgeFinset.card) (W : WBlocks G d.a (famLoad d)) (t m : ℕ) :
    WLS d W κ K (gapMu d β) (srcS Y t) m ≤ wSrcC d * ∑ z ∈ G.edgeFinset, Y.jj t z := by
  classical
  have hE := hg.E_pos
  have hmu0 := (hr.gapMu_pos hd).le
  have hmul := (ld_room hd hr).2.2.2.2
  have h1 : WLS d W κ K (gapMu d β) (srcS Y t) m ≤ WLS d W κ K (gapMu d β)
      (fun s => ∑ z ∈ G.edgeFinset,
        d.cS * d.cD * Y.jj t z * sig G G.edgeFinset.card z s) m := by
    unfold WLS
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (W.w_nonneg i)
    exact gLev_mono hd.lam_pos.le hE hmu0 bd_le_E (stepInv_good κ K)
      (fun s hs => srcS_le hd Y t hs.2) m (s := wstart W i)
      ⟨(mem_filter.1 hi).2, W.sub i, _, W.conn i, Subset.rfl⟩
  refine h1.trans ?_
  rw [ld_wls_sum, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [WLS_const_mul]
  have h2 := ld_load_edge hd hg hκ hκE W hmu0 hmul z m
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (mul_nonneg hd.nonneg.1 hd.nonneg.2.1.le) (Y.jj_nonneg t z))
  refine h3.trans (le_of_eq ?_)
  unfold wSrcC
  ring

end StrongKDesign.ScaleChain

end
