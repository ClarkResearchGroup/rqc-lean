import Designs.Graphs.CutClasses
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.ExitProcess
import Designs.Strong.Additive.HigherMoments.RandomEdges.LogLog.Scales.SiteWeights
import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.StartBound

/-!
# The process with exits at one cut level: exits and stops

At cut level `κ` with size cut-off `K` the process of
`ExitProcess.lean` moves only along edges inside a class and only to sets with `Act G κ K`; `ω = 1 + μκ/E`. The process
is started from the blocks `(A_f, Γ_f)` of the edges `f` whose block is active. The weight of a set is
`prodW b A = ∏ x ∈ A, b x`.

## Main results

* `gLev`: the operator sum at one level.
* `LevInv`, `stepInv_levInv`: active set, `|A| ≤ m < K`; closed under the steps.
* `le_card_bd_of_act`: an active set has at least `κ` boundary edges.
* `gLev_add`, `gLev_const_mul`, `gLev_sum`, `gLev_mono`, `gLev_nonneg`: the rules for `gsum` at one level.
* `stop_sum_le`: with a weight `w` as in `bd_weight_ge`, the operator sum of `w` is at most `2E/(gκ) w` and that of
  the stops is at most `w`. `bd_sum_le`: that of `w |∂A|/E` is at most `(2/g) w`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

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

/-- The boundary sum of `b y − 1` is at most the sum over all neighbours of sites of `A`. -/
theorem sum_bd_snd_le (hb : ∀ x, 1 ≤ b x) (A : Finset V) :
    ∑ p ∈ bd G A, (b p.2 - 1) ≤ ∑ x ∈ A, ∑ y ∈ nbr G x, (b y - 1) := by
  rw [sum_bd G A fun _ y => b y - 1]
  refine sum_le_sum fun x _ => ?_
  rw [nbr, sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by
    split_ifs <;> linarith [hb y]

end WeightOne

end StrongKDesign.ScaleChain

end
