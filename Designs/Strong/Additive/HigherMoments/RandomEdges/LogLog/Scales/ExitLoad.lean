import Designs.Graphs.CutClasses
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ExitProcess
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.SiteWeights
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.StartBound

/-!
# The process with exits at one cut level: exits, stops and loads

At cut level `κ` with size cut-off `K` the process of
`ExitProcess.lean` moves only along edges inside a class and only to sets with `Act G κ K`; `ω = 1 + μκ/E`. The process
is started from the blocks `(A_f, Γ_f)` of the edges `f` whose block is active. The weight of a set is
`prodW b A = ∏ x ∈ A, b x`.

## Main results

* `start`, `gLev`: the start at the block of an edge, and the operator sum at one level.
* `LevInv`, `stepInv_levInv`, `levInv_start`: active set, `|A| ≤ m < K`; closed under the steps and true at the
  starts. `le_card_bd_of_act`: an active set has at least `κ` boundary edges.
* `gLev_add`, `gLev_const_mul`, `gLev_sum`, `gLev_mono`, `gLev_nonneg`: the rules for `gsum` at one level.
* `stop_sum_le`: with a weight `w` as in `bd_weight_ge`, the operator sum of `w` is at most `2E/(gκ) w` and that of
  the stops is at most `w`. `bd_sum_le`: that of `w |∂A|/E` is at most `(2/g) w`.
* `load_site_le`, `load_edge_le`: the load of all starts on one site and on one edge.
* `exit_count_le` (weight `1`): the expected number of exits is at most a constant times the number of
  edges between classes.
* `weighted_exit_le` (weight `w − 1`): the exit mass is at most a constant times `∑ₓ deg x (b x − 1)`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The start at the block of the edge `f`. -/
def start {a mult : ℕ} (B : Blocks G a mult) (f : Sym2 V) : State V := (B.A f, B.Γ f, (B.A f).card)

open Classical in
/-- The operator sum at cut level `κ` with size cut-off `K`. -/
def gLev (κ K : ℕ) (lam E mu : ℝ) (σ : State V → ℝ) (m : ℕ) (s : State V) : ℝ :=
  gsum G (fun p => Linked G κ p.1 p.2) (Act G κ K) lam E (1 + mu * κ / E) σ m s

/-- The invariant at cut level `κ`: an active set, and `|A| ≤ m < K`. -/
def LevInv (κ K : ℕ) (s : State V) : Prop := Act G κ K s.1 ∧ s.1.card ≤ s.2.2 ∧ s.2.2 < K

variable {G}

/-! ## Active sets -/

/-- An active set has at least `κ` boundary edges. -/
theorem le_card_bd_of_act {κ K : ℕ} {A : Finset V} (h : Act G κ K A) : κ ≤ (bd G A).card := by
  obtain ⟨hA, -, x, hAx⟩ := h
  exact le_card_bd_of_ssubset hA hAx

theorem stepInv_act (κ K : ℕ) :
    StepInv G (fun p => Linked G κ p.1 p.2) (Act G κ K) fun s => Act G κ K s.1 :=
  fun _ _ _ _ _ => ⟨id, id⟩

theorem stepInv_levInv (κ K : ℕ) :
    StepInv G (fun p => Linked G κ p.1 p.2) (Act G κ K) (LevInv G κ K) := by
  intro s hs p hp _
  refine ⟨fun h => ⟨h, card_erase_le.trans hs.2.1, hs.2.2⟩, fun h => ⟨h, ?_, ?_⟩⟩
  · rw [plus, card_insert_of_notMem (mem_bd.mp hp).2.1]
    exact le_max_right _ _
  · have h2 := h.2.1
    rw [plus, card_insert_of_notMem (mem_bd.mp hp).2.1] at h2
    exact max_lt hs.2.2 h2

theorem levInv_start {a mult κ K : ℕ} (B : Blocks G a mult) {f : Sym2 V} (h : Act G κ K (B.A f)) :
    LevInv G κ K (start G B f) := ⟨h, le_rfl, h.2.1⟩

/-! ## Rules for the operator sum at one level -/

section Rules

variable {κ K : ℕ} {lam E mu : ℝ}

open Classical in
theorem gLev_add (σ τ : State V → ℝ) (m : ℕ) (s : State V) :
    gLev G κ K lam E mu (fun t => σ t + τ t) m s = gLev G κ K lam E mu σ m s + gLev G κ K lam E mu τ m s :=
  gsum_add _ _ _ _ _ _ _

open Classical in
theorem gLev_const_mul (c : ℝ) (σ : State V → ℝ) (m : ℕ) (s : State V) :
    gLev G κ K lam E mu (fun t => c * σ t) m s = c * gLev G κ K lam E mu σ m s :=
  gsum_const_mul _ _ _ _ _ _ _

open Classical in
theorem gLev_sum {ι : Type*} (S : Finset ι) (σ : ι → State V → ℝ) (m : ℕ) (s : State V) :
    gLev G κ K lam E mu (fun t => ∑ i ∈ S, σ i t) m s = ∑ i ∈ S, gLev G κ K lam E mu (σ i) m s :=
  gsum_sum _ _ _ _ _ _ _

theorem om_nonneg (hE : 0 < E) (hmu0 : 0 ≤ mu) : 0 ≤ 1 + mu * κ / E := by positivity

open Classical in
theorem gLev_mono (hlam : 0 ≤ lam) (hE : 0 < E) (hmu0 : 0 ≤ mu)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) {I : State V → Prop}
    (hI : StepInv G (fun p => Linked G κ p.1 p.2) (Act G κ K) I) {σ τ : State V → ℝ}
    (h : ∀ s, I s → σ s ≤ τ s) (m : ℕ) {s : State V} (hs : I s) :
    gLev G κ K lam E mu σ m s ≤ gLev G κ K lam E mu τ m s :=
  gsum_mono hlam hE (om_nonneg hE hmu0) hEb hI h m hs

open Classical in
theorem gLev_nonneg (hlam : 0 ≤ lam) (hE : 0 < E) (hmu0 : 0 ≤ mu)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) {I : State V → Prop}
    (hI : StepInv G (fun p => Linked G κ p.1 p.2) (Act G κ K) I) {σ : State V → ℝ}
    (h : ∀ s, I s → 0 ≤ σ s) (m : ℕ) {s : State V} (hs : I s) : 0 ≤ gLev G κ K lam E mu σ m s :=
  gsum_nonneg hlam hE (om_nonneg hE hmu0) hEb hI h m hs

end Rules

/-! ## Weights: exits and stops -/

section Weights

variable {b : V → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem prodW_pos (hb : ∀ x, 0 < b x) (A : Finset V) : 0 < prodW b A := prod_pos fun x _ => hb x

omit [Fintype V] in
theorem prodW_insert {A : Finset V} {y : V} (hy : y ∉ A) : prodW b (insert y A) = prodW b A * b y := by
  rw [prodW, prod_insert hy, mul_comm, prodW]

omit [Fintype V] in
theorem prodW_erase (hb : ∀ x, 0 < b x) {A : Finset V} {x : V} (hx : x ∈ A) :
    prodW b (A.erase x) = prodW b A * (1 / b x) := by
  rw [prodW, prodW, ← mul_prod_erase A b hx]
  have := (hb x).ne'
  field_simp

/-- One step for a product weight, together with the stops (any set `T` of inner moves to inactive sets). -/
theorem Qs_prodW_add_stop_le {inner : V × V → Prop} [DecidablePred inner] {act : Finset V → Prop}
    [DecidablePred act] {lam E : ℝ} (hlam : 0 ≤ lam) (hE : 0 < E) (hb : ∀ x, 0 < b x) (s : State V)
    {T : Finset (V × V)} (hT : ∀ p ∈ T, p ∈ bd G s.1 ∧ inner p ∧ ¬ act (insert p.2 s.1)) :
    Qs G inner act lam E (fun t => prodW b t.1) s
        + lam / (2 * E) * ∑ p ∈ T, prodW b (insert p.2 s.1) ≤
      (prodW b s.1) * (1 - (∑ p ∈ bd G s.1, (1 - lam / 2 * (b p.2 + 1 / b p.1))) / E) := by
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  set w := prodW b s.1 with hw
  have hpos : ∀ A : Finset V, 0 < prodW b A := prodW_pos hb
  have eT : ∑ p ∈ T, prodW b (insert p.2 s.1) =
      ∑ p ∈ bd G s.1, if p ∈ T then prodW b (insert p.2 s.1) else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr fun p hp => (hT p hp).1]
  have key : (∑ p ∈ (bd G s.1).filter inner,
        ((if act (minus s p).1 then prodW b (minus s p).1 else 0) +
          (if act (plus s p).1 then prodW b (plus s p).1 else 0)))
      + ∑ p ∈ T, prodW b (insert p.2 s.1) ≤ ∑ p ∈ bd G s.1, w * (b p.2 + 1 / b p.1) := by
    rw [eT, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h1, h2, -⟩ := mem_bd.mp hp
    have e1 : prodW b (minus s p).1 = w * (1 / b p.1) := prodW_erase hb h1
    have e2 : prodW b (insert p.2 s.1) = w * b p.2 := prodW_insert h2
    have e2' : prodW b (plus s p).1 = w * b p.2 := e2
    have p1 : 0 < w * (1 / b p.1) := e1 ▸ hpos _
    have p2 : 0 < w * b p.2 := e2 ▸ hpos _
    rw [e1, e2, e2', mul_add]
    by_cases hTp : p ∈ T
    · have h3 : ¬ act (plus s p).1 := (hT p hTp).2.2
      rw [ite_eq_right h3, ite_eq_left hTp]
      split_ifs <;> linarith
    · rw [ite_eq_right hTp]
      split_ifs <;> linarith
  have h := mul_le_mul_of_nonneg_left key hc
  rw [mul_add] at h
  have e : w * (1 - (∑ p ∈ bd G s.1, (1 - lam / 2 * (b p.2 + 1 / b p.1))) / E) =
      (1 - (bd G s.1).card / E) * w + lam / (2 * E) * ∑ p ∈ bd G s.1, w * (b p.2 + 1 / b p.1) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [e, Qs]
  linarith

/-- `ω q ≤ (1 − (g/2) x) w` when `q ≤ (1 − g x) w`, `ω ≤ 1 + μ x`, `μ ≤ g/2`. -/
theorem om_mul_le {om q w g mu x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hg : 0 ≤ g) (hmu : mu ≤ g / 2)
    (hom1 : 1 ≤ om) (hom : om ≤ 1 + mu * x) (hq : q ≤ w * (1 - g * x)) : om * q ≤ w * (1 - g / 2 * x) := by
  have h1 : 0 ≤ w * (g * x) := by positivity
  have h2 : (om - 1) * q ≤ (om - 1) * w := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (om - 1) * w ≤ g / 2 * x * w := by
    refine mul_le_mul_of_nonneg_right ?_ hw
    have := mul_le_mul_of_nonneg_right hmu hx
    linarith
  linarith

/-- `ω` at an active set. -/
theorem om_facts {κ K : ℕ} {E mu : ℝ} (hE : 0 < E) (hmu0 : 0 ≤ mu) {A : Finset V} (hA : Act G κ K A) :
    1 ≤ 1 + mu * κ / E ∧ 1 + mu * κ / E ≤ 1 + mu * ((bd G A).card / E) := by
  have h : (κ : ℝ) ≤ (bd G A).card := by exact_mod_cast le_card_bd_of_act hA
  constructor
  · have : 0 ≤ mu * κ / E := by positivity
    linarith
  · rw [mul_div_assoc]
    gcongr

open Classical in
/-- One step: `ω (Qs w + stops) ≤ (1 − (g/2) |∂A|/E) w` at active sets. -/
theorem om_step_le {lam E mu g : ℝ} {κ K : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) (hg : 0 < g) (hmu0 : 0 ≤ mu)
    (hmu : mu ≤ g / 2) (hb : ∀ x, 0 < b x)
    (hw : ∀ A : Finset V, Act G κ K A → g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1)))
    {s : State V} (hs : Act G κ K s.1) :
    (1 + mu * κ / E) * (Qs G (fun p => Linked G κ p.1 p.2) (Act G κ K) lam E (fun t => prodW b t.1) s +
        lam / (2 * E) * ∑ p ∈ (bd G s.1).filter (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 s.1)),
          prodW b (insert p.2 s.1)) ≤ (prodW b s.1) * (1 - g / 2 * ((bd G s.1).card / E)) := by
  obtain ⟨h1, h2⟩ := om_facts hE hmu0 hs
  have hwpos : 0 ≤ prodW b s.1 := (prodW_pos hb _).le
  refine om_mul_le hwpos (by positivity) hg.le hmu h1 h2 ?_
  refine (Qs_prodW_add_stop_le hlam hE hb s fun p hp => ?_).trans ?_
  · exact mem_filter.mp hp
  · refine mul_le_mul_of_nonneg_left ?_ hwpos
    have := div_le_div_of_nonneg_right (hw s.1 hs) hE.le
    rw [← mul_div_assoc]
    linarith

open Classical in
/-- The stops contribute nonnegatively. -/
theorem stop_nonneg {lam E : ℝ} {κ K : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) (hb : ∀ x, 0 < b x) (A : Finset V) :
    0 ≤ lam / (2 * E) * ∑ p ∈ (bd G A).filter (fun p => Linked G κ p.1 p.2 ∧ ¬ Act G κ K (insert p.2 A)),
      prodW b (insert p.2 A) :=
  mul_nonneg (div_nonneg hlam (by linarith)) (sum_nonneg fun _ _ => (prodW_pos hb _).le)

open Classical in
/-- The operator sum of `w` is at most `2E/(gκ) w`, and that of the stops is at most `w`, for one weight. -/
theorem stop_sum_le {lam E mu g : ℝ} {κ K : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E)
    (hκ : 1 ≤ κ) (hg : 0 < g) (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hmu0 : 0 ≤ mu) (hmu : mu ≤ g / 2)
    (hb : ∀ x, 0 < b x)
    (hw : ∀ A : Finset V, Act G κ K A → g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1)))
    (m : ℕ) {s : State V} (hs : Act G κ K s.1) :
    gLev G κ K lam E mu (fun t => prodW b t.1) m s ≤ 2 * E / (g * κ) * prodW b s.1 ∧
      gLev G κ K lam E mu (fun t => lam / (2 * E) * ∑ p ∈ (bd G t.1).filter (fun p => Linked G κ p.1 p.2 ∧
        ¬ Act G κ K (insert p.2 t.1)), prodW b (insert p.2 t.1)) m s ≤ prodW b s.1 := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hom := om_nonneg (κ := κ) hE hmu0
  have hpos : ∀ A : Finset V, 0 ≤ prodW b A := fun A => (prodW_pos hb _).le
  constructor
  · refine gsum_le_of_super hlam hE hom hEb (stepInv_act κ K)
      (W := fun t => 2 * E / (g * κ) * prodW b t.1) (fun t _ => mul_nonneg (by positivity) (hpos _))
      (fun t ht => ?_) m hs
    have h1 := om_step_le hlam hE hg hmu0 hmu hb hw ht
    have h2 := mul_nonneg hom (stop_nonneg (G := G) (κ := κ) (K := K) hlam hE hb t.1)
    rw [mul_add] at h1
    have hκb : (κ : ℝ) / E ≤ (bd G t.1).card / E :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_card_bd_of_act ht) hE.le
    have h3 : (prodW b t.1) * (1 - g / 2 * ((bd G t.1).card / E)) ≤
        (prodW b t.1) * (1 - g / 2 * (κ / E)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hκb (by linarith : 0 ≤ g / 2)]) (hpos _)
    have h4 := mul_le_mul_of_nonneg_left (show (1 + mu * κ / E) *
      Qs G (fun p => Linked G κ p.1 p.2) (Act G κ K) lam E (fun t => prodW b t.1) t ≤
        (prodW b t.1) * (1 - g / 2 * (κ / E)) by linarith)
      (show 0 ≤ 2 * E / (g * κ) by positivity)
    have e : 2 * E / (g * κ) * ((prodW b t.1) * (1 - g / 2 * (κ / E))) =
        2 * E / (g * κ) * (prodW b t.1) - prodW b t.1 := by
      field_simp
    rw [e] at h4
    rw [Qs_const_mul]
    linarith
  · refine gsum_le_of_super hlam hE hom hEb (stepInv_act κ K)
      (W := fun t => prodW b t.1) (fun t _ => hpos _) (fun t ht => ?_) m hs
    have h1 := om_step_le hlam hE hg hmu0 hmu hb hw ht
    have h2 := stop_nonneg (G := G) (κ := κ) (K := K) hlam hE hb t.1
    have h3 := mul_le_mul_of_nonneg_right (om_facts hE hmu0 ht).1 h2
    have h4 : 0 ≤ (prodW b t.1) * (g / 2 * ((bd G t.1).card / E)) := mul_nonneg (hpos _) (by positivity)
    rw [mul_add] at h1
    linarith

/-- The operator sum of `w |∂A|/E` is at most `(2/g) w`, for one weight. -/
theorem bd_sum_le {lam E mu g : ℝ} {κ K : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) (hg : 0 < g)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hmu0 : 0 ≤ mu) (hmu : mu ≤ g / 2) (hb : ∀ x, 0 < b x)
    (hw : ∀ A : Finset V, Act G κ K A → g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1)))
    (m : ℕ) {s : State V} (hs : Act G κ K s.1) :
    gLev G κ K lam E mu (fun t => (prodW b t.1) * ((bd G t.1).card / E)) m s ≤ 2 / g * prodW b s.1 := by
  classical
  have hom := om_nonneg (κ := κ) hE hmu0
  have hpos : ∀ A : Finset V, 0 ≤ prodW b A := fun A => (prodW_pos hb _).le
  refine gsum_le_of_super hlam hE hom hEb (stepInv_act κ K) (W := fun t => 2 / g * prodW b t.1)
    (fun t _ => mul_nonneg (by positivity) (hpos _)) (fun t ht => ?_) m hs
  have h1 := om_step_le hlam hE hg hmu0 hmu hb hw ht
  have h2 := mul_nonneg hom (stop_nonneg (G := G) (κ := κ) (K := K) hlam hE hb t.1)
  rw [mul_add] at h1
  have h4 := mul_le_mul_of_nonneg_left (show (1 + mu * κ / E) *
    Qs G (fun p => Linked G κ p.1 p.2) (Act G κ K) lam E (fun t => prodW b t.1) t ≤
      (prodW b t.1) * (1 - g / 2 * ((bd G t.1).card / E)) by linarith)
    (show 0 ≤ 2 / g by positivity)
  have e : 2 / g * ((prodW b t.1) * (1 - g / 2 * ((bd G t.1).card / E))) =
      2 / g * (prodW b t.1) - (prodW b t.1) * ((bd G t.1).card / E) := by
    field_simp
  rw [e] at h4
  rw [Qs_const_mul]
  linarith

end Weights

/-! ## Loads -/

theorem Blocks.inc {a mult : ℕ} (B : Blocks G a mult) {f : Sym2 V} (hf : f ∈ G.edgeFinset) :
    ∀ x ∈ B.A f, ∃ y, G.Adj x y ∧ s(x, y) ∈ B.Γ f := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := ((B.conn f hf).2.1 x).1 hx
  obtain ⟨y, rfl⟩ := hxz
  exact ⟨y, B.sub f hf hz, hz⟩

/-- The multiplicity bound in the form used by the start lemmas. -/
theorem Blocks.sum_mult_le {a mult : ℕ} (B : Blocks G a mult) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (g : Sym2 V) : ∑ f : S, (if g ∈ B.Γ f then (1 : ℝ) else 0) ≤ mult := by
  rw [sum_coe_sort S fun f => if g ∈ B.Γ f then (1 : ℝ) else 0, sum_boole]
  exact_mod_cast (card_le_card (filter_subset_filter _ hS)).trans (B.mult_le g)

section Load

variable {a mult κ K : ℕ} {lam E mu : ℝ}

theorem bd_le_of_eq (hEG : (G.edgeFinset.card : ℝ) = E) (A : Finset V) : ((bd G A).card : ℝ) ≤ E := by
  rw [← hEG]; exact_mod_cast card_bd_le G A

theorem act_card {A : Finset V} (h : Act G κ K A) : 1 ≤ A.card ∧ A.card < K := ⟨h.1.card_pos, h.2.1⟩

/-- At an active set the time scale `E/κ` is long enough. -/
theorem scale_le (hκ : 1 ≤ κ) (hE : 0 < E) {A : Finset V} (h : Act G κ K A) :
    E ≤ E / κ * (bd G A).card := by
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have h' : (κ : ℝ) ≤ (bd G A).card := by exact_mod_cast le_card_bd_of_act h
  calc E = E / κ * κ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

open Classical in
/-- The load of all starts on one site. -/
theorem load_site_le (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (B : Blocks G a mult)
    (ha : 1 ≤ a) (hκ : 1 ≤ κ) (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (v : V) (m : ℕ) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K lam E mu (fun s => if v ∈ s.1 then 1 / E else 0) m (start G B f) ≤
        mult * a * (4 / (1 - lam) + 4 / (1 - √lam) ^ 3) := by
  have hdeg := one_le_deg G hconn h2
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hE : 0 < E := hκ0.trans_le hκE
  have hEb := bd_le_of_eq hEG
  have hV0 := Vu_nonneg (G := G) (L := K) hdeg hlam0 hlam1 ha v
  have hpt : ∀ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K lam E mu (fun s => if v ∈ s.1 then 1 / E else 0) m (start G B f) ≤
        1 * Vu G lam K a v (B.A f, B.Γ f, (B.A f).card) := by
    intro f hf
    rw [one_mul]
    refine gsum_le_of_super hlam0.le hE (om_nonneg hE hmu0) hEb (stepInv_levInv κ K) (fun t _ => hV0 t)
      (fun t ht => ?_) m (levInv_start B (mem_filter.mp hf).2)
    have h1 := Vu_step (G := G) (L := K) hdeg hlam0 hlam1 hE (div_pos hE hκ0) hmu0 hmu ha v
      (act_card ht.1).1 ht.2.1 ht.2.2 (hκ.trans (le_card_bd_of_act ht.1)) (scale_le hκ hE ht.1)
    have h3 := mul_le_mul_of_nonneg_left (Qs_le_Q (G := G) (inner := fun p => Linked G κ p.1 p.2)
      (act := Act G κ K) (L := K) hlam0.le hE (fun A hA => act_card hA) hV0 t) (om_nonneg (κ := κ) hE hmu0)
    rw [div_div_eq_mul_div] at h1
    rw [ite_div, zero_div] at h1
    linarith
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_coe_sort _ fun f => 1 * Vu G lam K a v (B.A f, B.Γ f, (B.A f).card)]
  have hmem : ∀ i : {f // f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f))},
      i.1 ∈ G.edgeFinset ∧ Act G κ K (B.A i.1) := fun i => mem_filter.mp i.2
  exact start_Vu_le (G := G) (w := fun _ => 1) (A₀ := fun i => B.A i.1) (Γ₀ := fun i => B.Γ i.1) hdeg hlam0
    hlam1 ha v (Nat.cast_nonneg mult) (fun _ => zero_le_one) (fun i => (act_card (hmem i).2).1)
    (fun i => B.card_le _ (hmem i).1) (fun i => B.inc (hmem i).1) (B.sum_mult_le (filter_subset _ _))

/-- The operator sum of `σ_g` is at most the potential `Ψ_g` with time scale `E/κ`. -/
theorem gLev_sig_le_Psi (hdeg : ∀ x, 1 ≤ deg G x) (ha : 1 ≤ a) (hκ : 1 ≤ κ)
    (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (g : Sym2 V) (m : ℕ) {s : State V} (hs : LevInv G κ K s) :
    gLev G κ K lam E mu (sig G E g) m s ≤ Psi G lam mu (E / κ) K a g s := by
  classical
  have hκ0 : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hE : 0 < E := hκ0.trans_le hκE
  have hEs : 1 ≤ E / κ := by rwa [one_le_div hκ0]
  have hP0 := Psi_nonneg (G := G) (L := K) hdeg hlam0 hlam1 hmu0 hmu hEs ha g
  have hom : omC mu (E / κ) = 1 + mu * κ / E := by rw [omC, div_div_eq_mul_div]
  refine gsum_le_of_super hlam0.le hE (om_nonneg hE hmu0) (bd_le_of_eq hEG) (stepInv_levInv κ K)
    (fun t _ => hP0 t) (fun t ht => ?_) m hs
  have h1 := Psi_step (G := G) (L := K) hdeg hlam0 hlam1 hmu0 hmu hE hEs ha g
    (act_card ht.1).1 ht.2.1 ht.2.2 (hκ.trans (le_card_bd_of_act ht.1)) (scale_le hκ hE ht.1)
  have h3 := mul_le_mul_of_nonneg_left (Qs_le_Q (G := G) (inner := fun p => Linked G κ p.1 p.2)
    (act := Act G κ K) (L := K) hlam0.le hE (fun A hA => act_card hA) hP0 t) (om_nonneg (κ := κ) hE hmu0)
  have h4 : 0 ≤ sig G E g t := div_nonneg (Nat.cast_nonneg _) hE.le
  have h5 := mul_le_mul_of_nonneg_right (om_facts hE hmu0 ht.1).1 h4
  rw [hom] at h1
  linarith

/-- The potentials `Ψ_g` at the blocks of a set `S` of edges. -/
theorem sum_Psi_start_le (hdeg : ∀ x, 1 ≤ deg G x) (B : Blocks G a mult) (ha : 1 ≤ a) {Es : ℝ}
    (hEs : 1 ≤ Es) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2)
    (g : Sym2 V) {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hA : ∀ f ∈ S, 1 ≤ (B.A f).card) :
    ∑ f ∈ S, Psi G lam mu Es K a g (start G B f) ≤ countConst lam * mult * a := by
  have h := start_Psi_le (G := G) (lam := lam) (mu := mu) (E := Es) (L := K) (amax := a) (ell0 := (mult : ℝ))
    (w := fun _ : S => (1 : ℝ)) (A₀ := fun i => B.A i.1) (Γ₀ := fun i => B.Γ i.1) hdeg hlam0 hlam1 hmu0 hmu
    hEs ha g (Nat.cast_nonneg mult) (fun _ => zero_le_one) (fun i => hA _ i.2)
    (fun i => B.card_le _ (hS i.2)) (fun i => B.inc (hS i.2)) (B.sum_mult_le hS)
  simp only [one_mul] at h
  rw [← sum_coe_sort S]
  exact h

open Classical in
/-- The load of all starts on one edge. -/
theorem load_edge_le (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (B : Blocks G a mult)
    (ha : 1 ≤ a) (hκ : 1 ≤ κ) (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (g : Sym2 V) (m : ℕ) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K lam E mu (sig G E g) m (start G B f) ≤ countConst lam * mult * a := by
  have hdeg := one_le_deg G hconn h2
  have hEs : 1 ≤ E / κ := by rwa [one_le_div (by exact_mod_cast hκ)]
  exact (sum_le_sum fun f hf => gLev_sig_le_Psi hdeg ha hκ hEG hκE hlam0 hlam1 hmu0 hmu g m
    (levInv_start B (mem_filter.mp hf).2)).trans (sum_Psi_start_le hdeg B ha hEs hlam0 hlam1 hmu0 hmu g
      (filter_subset _ _) fun f hf => (act_card (mem_filter.mp hf).2).1)

open Classical in
/-- `load_site_le` for a nonnegative combination of sites. -/
theorem load_sites_le (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (B : Blocks G a mult)
    (ha : 1 ≤ a) (hκ : 1 ≤ κ) (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2)
    {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (m : ℕ) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K lam E mu (fun s => (∑ v ∈ s.1, c v) / E) m (start G B f) ≤
        mult * a * (4 / (1 - lam) + 4 / (1 - √lam) ^ 3) * ∑ v, c v := by
  have e : (fun s : State V => (∑ v ∈ s.1, c v) / E) =
      fun s => ∑ v, c v * (if v ∈ s.1 then 1 / E else 0) := by
    funext s
    simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter, sum_div, mul_one_div]
  simp_rw [e, gLev_sum, gLev_const_mul]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_sum, mul_comm _ (c v)]
  exact mul_le_mul_of_nonneg_left
    (load_site_le hconn h2 B ha hκ hEG hκE hlam0 hlam1 hmu0 hmu v m) (hc v)

end Load

/-! ## Exits -/

open Classical in
/-- An exit is an edge between classes with an endpoint in the set. -/
theorem card_exit_le (κ : ℕ) (A : Finset V) :
    ((bd G A).filter fun p => ¬ Linked G κ p.1 p.2).card ≤
      ∑ v ∈ A, ((crossEdges G κ).filter fun z => v ∈ z).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun p => ⟨p.1, s(p.1, p.2)⟩) ?_ ?_
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨h1, -, h3⟩ := mem_bd.mp hp1
    refine mem_coe.mpr (mem_sigma.mpr ⟨h1, mem_filter.mpr ⟨mem_filter.mpr ⟨?_, p.1, p.2, rfl, hp2⟩, ?_⟩⟩)
    · exact SimpleGraph.mem_edgeFinset.mpr h3
    · exact Sym2.mem_mk_left _ _
  · intro p _ q _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (Sym2.congr_right.mp h2)

open Classical in
theorem sum_card_cross_eq (κ : ℕ) :
    ∑ v, ((crossEdges G κ).filter fun z => v ∈ z).card ≤ 2 * (crossEdges G κ).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have h : ∀ z ∈ crossEdges G κ, ∑ v : V, (if v ∈ z then 1 else 0) ≤ 2 := by
    intro z _
    rw [← card_filter]
    refine le_of_eq_of_le (congrArg card ?_) (card_ends_le z)
    ext v
    simp [ends]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **Exits, weight `1`**: the expected number of exits of all starts is at most a constant times the number of edges
between classes. -/
theorem exit_count_le (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) {a mult κ K : ℕ} (B : Blocks G a mult)
    (ha : 1 ≤ a) (hκ : 1 ≤ κ) {lam E mu : ℝ} (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (m : ℕ) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K lam E mu
        (fun s => (((bd G s.1).filter fun p => ¬ Linked G κ p.1 p.2).card : ℝ) / E) m (start G B f) ≤
        2 * (mult * a * (4 / (1 - lam) + 4 / (1 - √lam) ^ 3)) * (crossEdges G κ).card := by
  have hE : 0 < E := lt_of_lt_of_le (by exact_mod_cast hκ) hκE
  have h1 : (0 : ℝ) < 1 - lam := by linarith
  have h1' : (0 : ℝ) < 1 - √lam := by linarith [(sqrt_facts hlam0 hlam1).2.1]
  set c : V → ℝ := fun v => (((crossEdges G κ).filter fun z => v ∈ z).card : ℝ) with hc
  have hsum : ∑ v, c v ≤ 2 * (crossEdges G κ).card := by
    have := sum_card_cross_eq (G := G) κ
    simp only [hc]
    exact_mod_cast this
  refine (sum_le_sum fun f hf => gLev_mono hlam0.le hE hmu0 (bd_le_of_eq hEG) (stepInv_levInv κ K)
    (τ := fun s => (∑ v ∈ s.1, c v) / E) (fun s _ => ?_) m (levInv_start B (mem_filter.mp hf).2)).trans ?_
  · refine div_le_div_of_nonneg_right ?_ hE.le
    have := card_exit_le (G := G) κ s.1
    simp only [hc]
    exact_mod_cast this
  · refine (load_sites_le hconn h2 B ha hκ hEG hκE hlam0 hlam1 hmu0 hmu
      (fun v => Nat.cast_nonneg _) m).trans ?_
    have h0 : 0 ≤ (mult : ℝ) * a * (4 / (1 - lam) + 4 / (1 - √lam) ^ 3) := by positivity
    have := mul_le_mul_of_nonneg_left hsum h0
    linarith

/-! ### The weight `w − 1` -/

section WeightOne

variable {b : V → ℝ} {β : ℝ}

omit [Fintype V] in
theorem one_le_prodW (hb : ∀ x, 1 ≤ b x) (A : Finset V) : 1 ≤ prodW b A := by
  induction A using Finset.induction_on with
  | empty => simp [prodW]
  | insert x A hx ih => rw [prodW_insert hx]; exact one_le_mul_of_one_le_of_one_le ih (hb x)

omit [Fintype V] in
/-- `w(A) − 1 ≤ β^|A| ∑_{x ∈ A} (b x − 1)`. -/
theorem prodW_sub_one_le (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β) (A : Finset V) :
    prodW b A - 1 ≤ β ^ A.card * ∑ x ∈ A, (b x - 1) := by
  induction A using Finset.induction_on with
  | empty => simp [prodW]
  | insert x A hx ih =>
    have hβ : 1 ≤ β := (hb x).1.trans (hb x).2
    have hS : 0 ≤ ∑ z ∈ A, (b z - 1) := sum_nonneg fun z _ => by linarith [(hb z).1]
    have hw := one_le_prodW (fun z => (hb z).1) A
    have hp : 1 ≤ β ^ (A.card + 1) := one_le_pow₀ hβ
    rw [prodW_insert hx, card_insert_of_notMem hx, sum_insert hx, mul_add]
    have h1 : b x * (prodW b A - 1) ≤ β * (β ^ A.card * ∑ z ∈ A, (b z - 1)) :=
      mul_le_mul (hb x).2 ih (by linarith) (by linarith)
    have h2 : 1 * (b x - 1) ≤ β ^ (A.card + 1) * (b x - 1) :=
      mul_le_mul_of_nonneg_right hp (by linarith [(hb x).1])
    have e : β * (β ^ A.card * ∑ z ∈ A, (b z - 1)) = β ^ (A.card + 1) * ∑ z ∈ A, (b z - 1) := by
      rw [pow_succ]; ring
    linarith

/-- One step for the weight `w − 1`: dropped moves only help, and each kept or dropped boundary pair costs at most
`b y − 1`. -/
theorem Qs_prodW_sub_one_le {inner : V × V → Prop} [DecidablePred inner] {act : Finset V → Prop}
    [DecidablePred act] {lam E : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hE : 0 < E) (hb : ∀ x, 1 ≤ b x)
    (s : State V) :
    Qs G inner act lam E (fun t => prodW b t.1 - 1) s ≤
      (prodW b s.1 - 1) * (1 - (∑ p ∈ bd G s.1, (1 - lam / 2 * (b p.2 + 1 / b p.1))) / E)
        + (∑ p ∈ bd G s.1, (b p.2 - 1)) / E := by
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam0 (by linarith)
  set w := prodW b s.1 with hw
  have h0 : ∀ A : Finset V, 0 ≤ prodW b A - 1 := fun A => by linarith [one_le_prodW hb A]
  have hS : 0 ≤ ∑ p ∈ bd G s.1, (b p.2 - 1) := sum_nonneg fun p _ => by linarith [hb p.2]
  have key : ∑ p ∈ (bd G s.1).filter inner,
        ((if act (minus s p).1 then prodW b (minus s p).1 - 1 else 0) +
          (if act (plus s p).1 then prodW b (plus s p).1 - 1 else 0)) ≤
      ∑ p ∈ bd G s.1, ((w - 1) * (b p.2 + 1 / b p.1) + (b p.2 - 1)) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => ?_).trans
      (sum_le_sum fun p hp => ?_)
    · refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact h0 _ | exact le_rfl
    · obtain ⟨h1, h2, -⟩ := mem_bd.mp hp
      have e1 : prodW b (minus s p).1 = w * (1 / b p.1) :=
        prodW_erase (fun x => by linarith [hb x]) h1
      have e2 : prodW b (plus s p).1 = w * b p.2 := prodW_insert h2
      have p1 := h0 (minus s p).1
      have p2 := h0 (plus s p).1
      rw [e1] at p1 ⊢
      rw [e2] at p2 ⊢
      have hi : 1 / b p.1 ≤ 1 := by
        rw [div_le_one (by linarith [hb p.1])]; exact hb p.1
      have e : (w - 1) * (b p.2 + 1 / b p.1) + (b p.2 - 1) =
          (w * (1 / b p.1) - 1) + (w * b p.2 - 1) + (1 - 1 / b p.1) := by ring
      rw [e]
      split_ifs <;> linarith
  have h := mul_le_mul_of_nonneg_left key hc
  rw [sum_add_distrib (s := bd G s.1), mul_add] at h
  have h3 : lam / (2 * E) * ∑ p ∈ bd G s.1, (b p.2 - 1) ≤ (∑ p ∈ bd G s.1, (b p.2 - 1)) / E := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hE]
    have : lam * (∑ p ∈ bd G s.1, (b p.2 - 1)) ≤ 2 * ∑ p ∈ bd G s.1, (b p.2 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hS
    linarith [mul_le_mul_of_nonneg_right this hE.le]
  have e : (w - 1) * (1 - (∑ p ∈ bd G s.1, (1 - lam / 2 * (b p.2 + 1 / b p.1))) / E) =
      (1 - (bd G s.1).card / E) * (w - 1)
        + lam / (2 * E) * ∑ p ∈ bd G s.1, (w - 1) * (b p.2 + 1 / b p.1) := by
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
    field_simp
    ring
  rw [e, Qs]
  linarith

/-- The real-number step: `(g/2) x e + ω q ≤ e + 2 S`. -/
theorem om_mul_add_le {om q e g mu x S : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x) (hg : 0 ≤ g) (hmu : mu ≤ g / 2)
    (hS : 0 ≤ S) (hom1 : 1 ≤ om) (hom2 : om ≤ 2) (hom : om ≤ 1 + mu * x) (hq : q ≤ e * (1 - g * x) + S) :
    g / 2 * (e * x) + om * q ≤ e + 2 * S := by
  have h1 : 0 ≤ e * (g * x) := by positivity
  have h2 : (om - 1) * q ≤ (om - 1) * (e + S) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (om - 1) * e ≤ g / 2 * x * e := by
    refine mul_le_mul_of_nonneg_right ?_ he
    have := mul_le_mul_of_nonneg_right hmu hx
    linarith
  have h4 : (om - 1) * S ≤ 1 * S := mul_le_mul_of_nonneg_right (by linarith) hS
  linarith

open Classical in
/-- The weights of the starts: `∑_f (w(A_f) − 1) ≤ β^a · mult · ∑ₓ deg x (b x − 1)`. -/
theorem sum_start_prodW_le {a mult κ K : ℕ} (B : Blocks G a mult) (hβ : 1 ≤ β) (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)), (prodW b (B.A f) - 1) ≤
      β ^ a * mult * ∑ x, (deg G x : ℝ) * (b x - 1) := by
  set S := G.edgeFinset.filter (fun f => Act G κ K (B.A f)) with hSdef
  have hmem : ∀ i : S, i.1 ∈ G.edgeFinset := fun i => (mem_filter.mp i.2).1
  have hb0 : ∀ x, 0 ≤ b x - 1 := fun x => by linarith [(hb x).1]
  have h1 : ∀ f ∈ S, prodW b (B.A f) - 1 ≤ β ^ a * ∑ x, (if x ∈ B.A f then (1 : ℝ) else 0) * (b x - 1) := by
    intro f hf
    have e : ∑ x, (if x ∈ B.A f then (1 : ℝ) else 0) * (b x - 1) = ∑ x ∈ B.A f, (b x - 1) := by
      simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
    rw [e]
    refine (prodW_sub_one_le hb _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun x _ => hb0 x))
    exact pow_le_pow_right₀ hβ (B.card_le f (mem_filter.mp hf).1)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc, mul_sum univ _ (mult : ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (pow_nonneg (by linarith) _)
  rw [← sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hb0 x)
  rw [← sum_coe_sort S fun f => if x ∈ B.A f then (1 : ℝ) else 0]
  exact sum_mem_le (G := G) (w := fun _ => 1) (A₀ := fun i : S => B.A i.1) (Γ₀ := fun i => B.Γ i.1)
    (fun _ => zero_le_one) (fun i => B.inc (hmem i)) (B.sum_mult_le (filter_subset _ _)) x

/-- The boundary sum of `b y − 1` is at most the sum over all neighbours of sites of `A`. -/
theorem sum_bd_snd_le (hb : ∀ x, 1 ≤ b x) (A : Finset V) :
    ∑ p ∈ bd G A, (b p.2 - 1) ≤ ∑ x ∈ A, ∑ y ∈ nbr G x, (b y - 1) := by
  rw [sum_bd G A fun _ y => b y - 1]
  refine sum_le_sum fun x _ => ?_
  rw [nbr, sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by
    split_ifs <;> linarith [hb y]

open Classical in
/-- **Exits, weight `w − 1`**: the exit mass is at most a constant times the volume of `b − 1`. -/
theorem weighted_exit_le (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) {a mult κ K : ℕ} (B : Blocks G a mult)
    (ha : 1 ≤ a) (hκ : 1 ≤ κ) {lam E mu g : ℝ} (hEG : (G.edgeFinset.card : ℝ) = E) (hκE : (κ : ℝ) ≤ E)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - √lam) / 2) (hg : 0 < g)
    (hmug : mu ≤ g / 2) (hb : ∀ x, 1 ≤ b x ∧ b x ≤ β)
    (hw : ∀ A : Finset V, Act G κ K A → g * (bd G A).card ≤ ∑ p ∈ bd G A, (1 - lam / 2 * (b p.2 + 1 / b p.1)))
    (m : ℕ) :
    ∑ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      gLev G κ K lam E mu (fun s => (prodW b s.1 - 1) * ((bd G s.1).card / E)) m (start G B f) ≤
        2 / g * (β ^ a * mult + 2 * (mult * a * (4 / (1 - lam) + 4 / (1 - √lam) ^ 3))) *
          ∑ x, (deg G x : ℝ) * (b x - 1) := by
  have hE : 0 < E := lt_of_lt_of_le (by exact_mod_cast hκ) hκE
  have hEb := bd_le_of_eq hEG
  have hb1 : ∀ x, 1 ≤ b x := fun x => (hb x).1
  obtain ⟨x0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hβ : 1 ≤ β := (hb x0).1.trans (hb x0).2
  have he : ∀ A : Finset V, 0 ≤ prodW b A - 1 := fun A => by linarith [one_le_prodW hb1 A]
  set c : V → ℝ := fun x => ∑ y ∈ nbr G x, (b y - 1) with hc
  have hc0 : ∀ x, 0 ≤ c x := fun x => sum_nonneg fun y _ => by linarith [hb1 y]
  have hom2 : 1 + mu * κ / E ≤ 2 := by
    have h1 : mu ≤ 1 := by linarith [Real.sqrt_nonneg lam]
    have h3 : mu * κ / E ≤ 1 := by
      rw [div_le_one hE]
      calc mu * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ E := by rw [one_mul]; exact hκE
    linarith
  have hpt : ∀ f ∈ G.edgeFinset.filter (fun f => Act G κ K (B.A f)),
      g / 2 * gLev G κ K lam E mu (fun s => (prodW b s.1 - 1) * ((bd G s.1).card / E)) m (start G B f) ≤
        (prodW b (B.A f) - 1)
          + 2 * gLev G κ K lam E mu (fun s => (∑ v ∈ s.1, c v) / E) m (start G B f) := by
    intro f hf
    rw [← gLev_const_mul, ← gLev_const_mul]
    refine gsum_le_of_super_add hlam0.le hE (om_nonneg hE hmu0) hEb (stepInv_levInv κ K)
      (W := fun t => prodW b t.1 - 1) (fun t _ => he _) (fun t ht => ?_) m
      (levInv_start B (mem_filter.mp hf).2)
    obtain ⟨h1, h3⟩ := om_facts hE hmu0 ht.1
    refine om_mul_add_le (he _) (by positivity) hg.le hmug
      (div_nonneg (sum_nonneg fun v _ => hc0 v) hE.le) h1 hom2 h3 ?_
    refine (Qs_prodW_sub_one_le hlam0.le hlam1.le hE hb1 t).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (he _)
      have := div_le_div_of_nonneg_right (hw t.1 ht.1) hE.le
      rw [← mul_div_assoc]
      linarith
    · exact div_le_div_of_nonneg_right (sum_bd_snd_le hb1 _) hE.le
  have hsum := sum_le_sum hpt
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  have hs1 := sum_start_prodW_le (κ := κ) (K := K) B hβ hb
  have hs2 := load_sites_le (K := K) hconn h2 B ha hκ hEG hκE hlam0 hlam1 hmu0 hmu hc0 m
  rw [hc, sum_sum_nbr G fun y => b y - 1] at hs2
  set Vol := ∑ x, (deg G x : ℝ) * (b x - 1)
  set M0 := (mult : ℝ) * a * (4 / (1 - lam) + 4 / (1 - √lam) ^ 3)
  have hfin := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hs1 (mul_le_mul_of_nonneg_left hs2 zero_le_two)))
    (show 0 ≤ 2 / g by positivity)
  have e1 : ∀ T : ℝ, 2 / g * (g / 2 * T) = T := fun T => by field_simp
  rw [e1] at hfin
  refine hfin.trans (le_of_eq ?_)
  ring

end WeightOne

end StrongKDesign.ScaleChain

end
