import Designs.Strong.Additive.SecondMoments.Trees.Local.Resolvent

/-!
# One step along a path, from a finite certificate

A site `v` with `d + 1` neighbours; `w` is one of them, the target, and `v` was just activated together with
another neighbour. `G1 k` and `G0 k` are lower bounds for the discounted probability that `v` and `w` are ever
active together, when `k` of the other `d` neighbours are active and `v` is active (`G1`) or inactive (`G0`),
and everything beyond the neighbours is inactive. `IsCert` collects the inequalities that make them lower
bounds.

* `graphRate G`: every unordered edge of `G` at rate `1`.
* `star_step`: `G1 1 * φ {v, w} ≤ φ {x, v}` for excessive monotone `φ`.
* `hop_step`: `p/(μ + d + 1) * φ {v, w} ≤ φ {v}`, with no certificate.
-/

open Finset

noncomputable section

namespace StrongDesign.Local

variable {n q : ℕ}

open Classical in
/-- Every unordered edge of `G` rings at rate `1` (each ordered edge at rate `1/2`). -/
def graphRate (G : SimpleGraph (Fin n)) (e : Edge n) : ℝ := if G.Adj e.1.1 e.1.2 then 1 / 2 else 0

/-- Certificate for the star with `d` non-target neighbours. -/
structure IsCert (q d : ℕ) (μ : ℝ) (G0 G1 : ℕ → ℝ) : Prop where
  pos : 0 < μ
  nonneg : ∀ k, 0 ≤ G0 k
  le : ∀ k, G0 k ≤ G1 k
  le_one : ∀ k, G1 k ≤ 1
  mono0 : ∀ k < d, G0 k ≤ G0 (k + 1)
  mono1 : ∀ k < d, G1 k ≤ G1 (k + 1)
  active : ∀ k ≤ d, μ * G1 k ≤ coefP q * (1 - G1 k) + (1 - coefP q) * (G0 k - G1 k) +
    ((d : ℝ) - k) * (coefP q * (G1 (k + 1) - G1 k) + (1 - coefP q) * (G0 k - G1 k)) +
    k * d * (1 - coefP q) * (G1 (k - 1) - G1 k)
  inactive : ∀ k ≤ d, μ * G0 k ≤ k * (coefP q * (G1 k - G0 k) + (1 - coefP q) * (G0 (k - 1) - G0 k)) +
    k * d * (1 - coefP q) * (G0 (k - 1) - G0 k)

/-- A certificate whose round-trip growth rate `d (G1 1)²` exceeds `1`. -/
def HasCert (q d : ℕ) : Prop := ∃ (μ : ℝ) (G0 G1 : ℕ → ℝ), IsCert q d μ G0 G1 ∧ 1 < d * G1 1 ^ 2

theorem graphRate_nonneg (G : SimpleGraph (Fin n)) (e : Edge n) : 0 ≤ graphRate G e := by
  unfold graphRate; split_ifs <;> norm_num

/-! ### One unordered edge -/

/-- The change of `f` at `V` caused by a gate between `a` and `b` in the region `A`; `0` if `a = b`. -/
def edgeVal (q : ℕ) (A : Finset (Fin n)) (f : Fn n) (V : Finset (Fin n)) (a b : Fin n) : ℝ :=
  if h : a ≠ b then edgeGen q A ⟨(a, b), h⟩ f V else 0

/-- A gate does not depend on the orientation of its edge. -/
theorem step_swap (V : Finset (Fin n)) {a b : Fin n} (h : a ≠ b) (β : Bool) :
    Coins.step V ⟨(b, a), h.symm⟩ β = Coins.step V ⟨(a, b), h⟩ β := by
  have hc : IsConflict V ⟨(b, a), h.symm⟩ ↔ IsConflict V ⟨(a, b), h⟩ := by unfold IsConflict; tauto
  by_cases h1 : IsConflict V ⟨(a, b), h⟩
  · cases β
    · rw [Coins.step_false h1, Coins.step_false (hc.2 h1)]
      exact Finset.erase_right_comm
    · rw [Coins.step_true h1, Coins.step_true (hc.2 h1)]
      exact Finset.insert_comm _ _ _
  · rw [Coins.step_of_not_conflict h1, Coins.step_of_not_conflict (mt hc.1 h1)]

/-- `edgeVal` is symmetric in the two sites. -/
theorem edgeVal_comm (q : ℕ) (A : Finset (Fin n)) (f : Fn n) (V : Finset (Fin n)) (a b : Fin n) :
    edgeVal q A f V a b = edgeVal q A f V b a := by
  by_cases h : a = b
  · subst h; rfl
  have hg : gateOp q ⟨(b, a), Ne.symm h⟩ = gateOp q ⟨(a, b), h⟩ := by
    refine LinearMap.ext fun g => funext fun U => ?_
    simp only [gateOp, LinearMap.coe_mk, AddHom.coe_mk, step_swap U h]
  have he : edgeGen q A ⟨(a, b), h⟩ = edgeGen q A ⟨(b, a), Ne.symm h⟩ := by
    unfold edgeGen
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb, hg]
  unfold edgeVal
  rw [dite_eq_left h, dite_eq_left (Ne.symm h), he]

/-- A gate inside the region. -/
theorem edgeVal_mem {A : Finset (Fin n)} (f : Fn n) (V : Finset (Fin n)) {a b : Fin n} (h : a ≠ b) (ha : a ∈ A)
    (hb : b ∈ A) : edgeVal q A f V a b = coefP q * f (Coins.step V ⟨(a, b), h⟩ true) +
      (1 - coefP q) * f (Coins.step V ⟨(a, b), h⟩ false) - f V := by
  unfold edgeVal edgeGen
  rw [dite_eq_left h, ite_eq_left ⟨ha, hb⟩]
  rfl

/-- A gate that leaves the region. -/
theorem edgeVal_out {A : Finset (Fin n)} (f : Fn n) (V : Finset (Fin n)) {a b : Fin n} (h : a ≠ b) (ha : a ∈ A)
    (hb : b ∉ A) : edgeVal q A f V a b = (1 - coefP q) * (f (V.erase a) - f V) := by
  unfold edgeVal edgeGen
  rw [dite_eq_left h, ite_eq_right (fun h' => hb h'.2), ite_eq_left ha]
  change coefP q * f V + (1 - coefP q) * f (V.erase a) - f V = _
  ring

/-- A gate that cannot change `f`. -/
theorem edgeVal_eq_zero {A : Finset (Fin n)} {f : Fn n} {V : Finset (Fin n)} {a b : Fin n}
    (hf : ∀ U : Finset (Fin n), (∀ x, x ≠ a → x ≠ b → (x ∈ U ↔ x ∈ V)) → f U = f V) :
    edgeVal q A f V a b = 0 := by
  by_cases h : a = b
  · subst h; simp [edgeVal]
  have hs : ∀ β, f (Coins.step V ⟨(a, b), h⟩ β) = f V := fun β =>
    hf _ fun x hxa hxb => Coins.mem_step_iff β (Or.inr ⟨hxa, hxb⟩)
  have hea : f (V.erase a) = f V := hf _ fun x hxa _ => Finset.mem_erase.trans (and_iff_right hxa)
  have heb : f (V.erase b) = f V := hf _ fun x _ hxb => Finset.mem_erase.trans (and_iff_right hxb)
  by_cases ha : a ∈ A
  · by_cases hb : b ∈ A
    · rw [edgeVal_mem f V h ha hb, hs, hs]; ring
    · rw [edgeVal_out f V h ha hb, hea]; ring
  · by_cases hb : b ∈ A
    · rw [edgeVal_comm, edgeVal_out f V (Ne.symm h) hb ha, heb]; ring
    · unfold edgeVal edgeGen
      rw [dite_eq_left h, ite_eq_right (fun h' => ha h'.1), ite_eq_right ha, ite_eq_right hb]
      rfl

/-- A gate away from `v` can only raise a function that is minimal at `V` among sets agreeing at `v`. -/
theorem edgeVal_nonneg {A : Finset (Fin n)} {f : Fn n} {V : Finset (Fin n)} {v a b : Fin n}
    (hf : ∀ U : Finset (Fin n), (v ∈ U ↔ v ∈ V) → f V ≤ f U) (hav : a ≠ v) (hbv : b ≠ v) :
    0 ≤ edgeVal q A f V a b := by
  by_cases h : a = b
  · subst h; simp [edgeVal]
  have hp := Coins.coefP_nonneg q
  have hp' := Coins.one_sub_coefP_nonneg q
  have hs : ∀ β, f V ≤ f (Coins.step V ⟨(a, b), h⟩ β) := fun β =>
    hf _ (Coins.mem_step_iff β (Or.inr ⟨Ne.symm hav, Ne.symm hbv⟩))
  have hea : f V ≤ f (V.erase a) := hf _ (by simp [Ne.symm hav])
  have heb : f V ≤ f (V.erase b) := hf _ (by simp [Ne.symm hbv])
  by_cases ha : a ∈ A
  · by_cases hb : b ∈ A
    · rw [edgeVal_mem f V h ha hb]
      have h1 := mul_le_mul_of_nonneg_left (hs true) hp
      have h2 := mul_le_mul_of_nonneg_left (hs false) hp'
      linarith only [h1, h2]
    · rw [edgeVal_out f V h ha hb]
      exact mul_nonneg hp' (sub_nonneg.2 hea)
  · by_cases hb : b ∈ A
    · rw [edgeVal_comm, edgeVal_out f V (Ne.symm h) hb ha]
      exact mul_nonneg hp' (sub_nonneg.2 heb)
    · unfold edgeVal edgeGen
      rw [dite_eq_left h, ite_eq_right (fun h' => ha h'.1), ite_eq_right ha, ite_eq_right hb]
      exact le_rfl

/-- A monotone nonnegative function loses at most `(1 − p) f V` at a gate with an endpoint in the region. -/
theorem neg_le_edgeVal {A : Finset (Fin n)} {f : Fn n} (hf : Monotone f) (hf0 : 0 ≤ f) (V : Finset (Fin n))
    {a b : Fin n} (h : a ≠ b) (ha : a ∈ A) : -((1 - coefP q) * f V) ≤ edgeVal q A f V a b := by
  have hp := Coins.coefP_nonneg q
  have hp' := Coins.one_sub_coefP_nonneg q
  by_cases hb : b ∈ A
  · rw [edgeVal_mem f V h ha hb]
    have hsub : V ⊆ Coins.step V ⟨(a, b), h⟩ true := by
      by_cases hc : IsConflict V ⟨(a, b), h⟩
      · rw [Coins.step_true hc]
        exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      · rw [Coins.step_of_not_conflict hc]
    have h1 := mul_le_mul_of_nonneg_left (hf hsub) hp
    have h2 := mul_nonneg hp' (hf0 (Coins.step V ⟨(a, b), h⟩ false))
    linarith only [h1, h2]
  · rw [edgeVal_out f V h ha hb]
    have h1 := mul_nonneg hp' (hf0 (V.erase a))
    linarith only [h1]

/-- A gate between `y` and a site `z` on which `f` does not depend. -/
theorem le_edgeVal_outer {A : Finset (Fin n)} {f : Fn n} {V : Finset (Fin n)} {y z : Fin n} (h : y ≠ z)
    (hy : y ∈ A) (hins : ∀ U, f (insert z U) = f U) (hera : ∀ U : Finset (Fin n), f (U.erase z) = f U)
    (hup : f V ≤ f (insert y V)) (hdown : f (V.erase y) ≤ f V) :
    (1 - coefP q) * (f (V.erase y) - f V) ≤ edgeVal q A f V y z := by
  have hp := Coins.coefP_nonneg q
  have hp' := Coins.one_sub_coefP_nonneg q
  by_cases hz : z ∈ A
  · rw [edgeVal_mem f V h hy hz]
    by_cases hc : IsConflict V ⟨(y, z), h⟩
    · rw [Coins.step_true hc, Coins.step_false hc]
      dsimp only
      rw [Finset.insert_comm, hins, hera]
      have h1 := mul_le_mul_of_nonneg_left hup hp
      linarith only [h1]
    · rw [Coins.step_of_not_conflict hc, Coins.step_of_not_conflict hc]
      have h1 := mul_nonpos_of_nonneg_of_nonpos hp' (sub_nonpos.2 hdown)
      linarith only [h1]
  · rw [edgeVal_out f V h hy hz]

/-! ### The generator of a graph -/

open Classical in
/-- A sum over ordered edges with the rates of `G`, as a sum over pairs of sites. -/
theorem sum_graphRate_mul (G : SimpleGraph (Fin n)) (g : Edge n → ℝ) (F : Fin n → Fin n → ℝ)
    (hg : ∀ e, g e = F e.1.1 e.1.2) :
    ∑ e, graphRate G e * g e = (1 / 2) * ∑ a, ∑ b, if G.Adj a b then F a b else 0 := by
  have h1 : ∑ e, graphRate G e * g e =
      ∑ e : Edge n, (fun c : Fin n × Fin n => (1 / 2) * if G.Adj c.1 c.2 then F c.1 c.2 else 0) e.1 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [graphRate, hg]
    split_ifs <;> ring
  rw [h1, ← Finset.sum_subtype (univ.filter fun c : Fin n × Fin n => c.1 ≠ c.2) (by simp)
    (fun c : Fin n × Fin n => (1 / 2 : ℝ) * if G.Adj c.1 c.2 then F c.1 c.2 else 0),
    Finset.sum_filter_of_ne, Fintype.sum_prod_type]
  · simp only [Finset.mul_sum]
  · intro c _ hc hcc
    apply hc
    rw [hcc, ite_eq_right (G.loopless.irrefl _), mul_zero]

/-- A symmetric double sum, with the row and column of `v` taken out. -/
theorem sum_sum_split (H : Fin n → Fin n → ℝ) (v : Fin n) (hsym : ∀ a b, H a b = H b a) (hv : H v v = 0) :
    ∑ a, ∑ b, H a b = 2 * ∑ b, H v b + ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v, H a b := by
  have h1 : ∀ a, ∑ b, H a b = H a v + ∑ b ∈ univ.erase v, H a b := fun a =>
    (Finset.add_sum_erase _ _ (mem_univ v)).symm
  have h2 : ∑ a ∈ univ.erase v, H a v = ∑ b, H v b := by
    rw [Finset.sum_erase (f := fun a => H a v) _ hv]
    exact Finset.sum_congr rfl fun a _ => hsym a v
  rw [← Finset.add_sum_erase _ (fun a => ∑ b, H a b) (mem_univ v)]
  simp only [h1 (_ : Fin n)]
  rw [← h1 v, Finset.sum_add_distrib, h2]
  ring

open Classical in
/-- The generator of a graph, split into the edges at `v` and the other edges. -/
theorem gen_graphRate_split (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (f : Fn n) (V : Finset (Fin n))
    (v : Fin n) : gen q (graphRate G) A f V = (∑ y ∈ univ.filter (fun y => G.Adj v y), edgeVal q A f V v y) +
      (1 / 2) * ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v, if G.Adj a b then edgeVal q A f V a b else 0 := by
  rw [gen_apply, sum_graphRate_mul G _ (edgeVal q A f V), sum_sum_split _ v, Finset.sum_filter]
  · ring
  · intro a b
    simp only [G.adj_comm a b, edgeVal_comm q A f V a b]
  · rw [ite_eq_right (G.loopless.irrefl _)]
  · intro e
    unfold edgeVal
    rw [dite_eq_left e.2]

open Classical in
theorem siteRate_graphRate (G : SimpleGraph (Fin n)) (u : Fin n) :
    siteRate (graphRate G) u = (univ.filter fun x => G.Adj u x).card := by
  have h1 : siteRate (graphRate G) u =
      ∑ e, graphRate G e * (if e.1.1 = u ∨ e.1.2 = u then 1 else 0) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_ite, mul_one, mul_zero]
  have h2 : ∑ a ∈ univ.erase u, ∑ b ∈ univ.erase u,
      (if G.Adj a b then (if a = u ∨ b = u then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [ite_eq_right (not_or.2 ⟨Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb⟩), ite_self]
  have h3 : ∑ b, (if G.Adj u b then (if u = u ∨ b = u then (1 : ℝ) else 0) else 0) =
      (univ.filter fun x => G.Adj u x).card := by
    simp only [true_or, ↓reduceIte, Finset.sum_boole]
  rw [h1, sum_graphRate_mul G _ (fun a b => if a = u ∨ b = u then 1 else 0) (fun _ => rfl),
    sum_sum_split _ u, h2, h3]
  · ring
  · intro a b
    simp only [G.adj_comm a b, or_comm]
  · rw [ite_eq_right (G.loopless.irrefl _)]

/-! ### The comparison function -/

/-- `m` if `v` and `w` are active; else `m G1 k` or `m G0 k` as `v` is active or not, where `k` is the number
of active sites of `N`. -/
def starFn (m : ℝ) (v w : Fin n) (N : Finset (Fin n)) (G0 G1 : ℕ → ℝ) : Fn n := fun V =>
  if v ∈ V then (if w ∈ V then m else m * G1 (N ∩ V).card) else m * G0 (N ∩ V).card

/-- `starFn` only looks at `v`, `w` and `N`. -/
theorem starFn_congr {m : ℝ} {v w : Fin n} {N V V' : Finset (Fin n)} {G0 G1 : ℕ → ℝ} (hv : v ∈ V' ↔ v ∈ V)
    (hw : w ∈ V' ↔ w ∈ V) (hN : N ∩ V' = N ∩ V) : starFn m v w N G0 G1 V' = starFn m v w N G0 G1 V := by
  simp only [starFn, hv, hw, hN]

/-- Steps that do not decrease give a function that does not decrease. -/
theorem le_of_succ_le_below {G : ℕ → ℝ} {d a b : ℕ} (h : ∀ k < d, G k ≤ G (k + 1)) (hab : a ≤ b)
    (hb : b ≤ d) : G a ≤ G b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Nat.succ_eq_add_one] at hb ⊢
    exact (ih (by omega)).trans (h _ (by omega))

/-- `starFn` is monotone. -/
theorem starFn_monotone {m : ℝ} (hm : 0 ≤ m) {v w : Fin n} {N : Finset (Fin n)} {G0 G1 : ℕ → ℝ}
    (hle : ∀ k, G0 k ≤ G1 k) (h1 : ∀ k, G1 k ≤ 1) (mono0 : ∀ k < N.card, G0 k ≤ G0 (k + 1))
    (mono1 : ∀ k < N.card, G1 k ≤ G1 (k + 1)) : Monotone (starFn m v w N G0 G1) := by
  intro V V' h
  have hk : (N ∩ V).card ≤ (N ∩ V').card := Finset.card_le_card (Finset.inter_subset_inter_left h)
  have hk' : (N ∩ V').card ≤ N.card := Finset.card_le_card Finset.inter_subset_left
  have g0 := le_of_succ_le_below mono0 hk hk'
  have g1 := le_of_succ_le_below mono1 hk hk'
  have hm1 : ∀ c : ℝ, c ≤ 1 → m * c ≤ m := fun c hc => mul_le_of_le_one_right hm hc
  unfold starFn
  by_cases hv : v ∈ V
  · rw [ite_eq_left hv, ite_eq_left (h hv)]
    by_cases hw : w ∈ V
    · rw [ite_eq_left hw, ite_eq_left (h hw)]
    · rw [ite_eq_right hw]
      split_ifs
      · exact hm1 _ (h1 _)
      · exact mul_le_mul_of_nonneg_left g1 hm
  · rw [ite_eq_right hv]
    split_ifs
    · exact hm1 _ ((hle _).trans (h1 _))
    · exact mul_le_mul_of_nonneg_left (g0.trans (hle _)) hm
    · exact mul_le_mul_of_nonneg_left g0 hm

open Classical in
/-- The edges away from `v` in a star step: each active non-target neighbour can be switched off by at most
`d` edges, and no other edge lowers the comparison function. Here `g` is `G1` or `G0` according to `v`. -/
theorem star_outer {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {d : ℕ} {m : ℝ} {G0 G1 g : ℕ → ℝ}
    {v w : Fin n} {V : Finset (Fin n)} (hvw : G.Adj v w) (hA : ∀ y, G.Adj v y → y ∈ A)
    (hdeg' : ∀ y, G.Adj v y → (univ.filter fun z => G.Adj y z).card ≤ d + 1)
    (htri : ∀ y z, G.Adj v y → G.Adj v z → ¬ G.Adj y z) (N : Finset (Fin n))
    (hN : N = (univ.filter fun y => G.Adj v y).erase w) {ψ : Fn n} (hψ : ψ = starFn m v w N G0 G1)
    (hmono : Monotone ψ)
    (hg : ∀ U : Finset (Fin n), (v ∈ U ↔ v ∈ V) → (w ∈ U ↔ w ∈ V) → ψ U = m * g (N ∩ U).card)
    (hw : ψ (V.erase w) = ψ V) :
    (N ∩ V).card * d * (1 - coefP q) * (m * g ((N ∩ V).card - 1) - m * g (N ∩ V).card) ≤
      (1 / 2) * ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v, if G.Adj a b then edgeVal q A ψ V a b else 0 := by
  set H : Fin n → Fin n → ℝ := fun a b => if G.Adj a b then edgeVal q A ψ V a b else 0 with hH
  set Nv := univ.filter fun y => G.Adj v y with hNv
  set R := univ \ insert v Nv with hR
  have hmemN : ∀ y, y ∈ Nv ↔ G.Adj v y := fun y => by simp [hNv]
  have hmemR : ∀ z, z ∈ R ↔ z ≠ v ∧ ¬ G.Adj v z := fun z => by simp [hR, hmemN]
  have hsym : ∀ a b, H a b = H b a := fun a b => by
    simp only [hH, G.adj_comm a b, edgeVal_comm q A ψ V a b]
  have hout : ∀ z ∈ R, ∀ U U' : Finset (Fin n), (∀ x, x ≠ z → (x ∈ U' ↔ x ∈ U)) → ψ U' = ψ U := by
    intro z hz U U' h
    obtain ⟨hzv, hzN⟩ := (hmemR z).1 hz
    rw [hψ]
    refine starFn_congr (h v (Ne.symm hzv)) (h w fun hwz => hzN (hwz ▸ hvw)) ?_
    ext x
    simp only [mem_inter, and_congr_right_iff]
    intro hx
    rw [hN] at hx
    exact h x fun hxz => hzN (hxz ▸ (hmemN x).1 (mem_of_mem_erase hx))
  have hsplit : univ.erase v = Nv ∪ R := by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_union, hmemN, hmemR]
    constructor
    · intro hx
      by_cases h : G.Adj v x
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact (G.ne_of_adj h).symm
      · exact h.1
  have hdisj : Disjoint Nv R := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    exact ((hmemR x).1 hxR).2 ((hmemN x).1 hx)
  have hNN : ∑ a ∈ Nv, ∑ b ∈ Nv, H a b = 0 :=
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
      ite_eq_right (htri a b ((hmemN a).1 ha) ((hmemN b).1 hb))
  have hRR : ∑ a ∈ R, ∑ b ∈ R, H a b = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have h0 : edgeVal q A ψ V a b = 0 := by
      refine edgeVal_eq_zero fun U hU => ?_
      obtain ⟨hav, haN⟩ := (hmemR a).1 ha
      obtain ⟨hbv, hbN⟩ := (hmemR b).1 hb
      rw [hψ]
      refine starFn_congr (hU v (Ne.symm hav) (Ne.symm hbv))
        (hU w (fun h => haN (h ▸ hvw)) (fun h => hbN (h ▸ hvw))) ?_
      ext x
      simp only [mem_inter, and_congr_right_iff]
      intro hx
      rw [hN] at hx
      have hx' := (hmemN x).1 (mem_of_mem_erase hx)
      exact hU x (fun h => haN (h ▸ hx')) (fun h => hbN (h ▸ hx'))
    simp only [hH, h0, ite_self]
  have hRN : ∑ a ∈ R, ∑ b ∈ Nv, H a b = ∑ a ∈ Nv, ∑ b ∈ R, H a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsym b a
  have htot : (1 / 2) * ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v, H a b = ∑ a ∈ Nv, ∑ b ∈ R, H a b := by
    rw [hsplit]
    simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
    rw [hNN, hRR, hRN]
    ring
  change _ ≤ (1 / 2) * ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v, H a b
  rw [htot]
  set Δ := (1 - coefP q) * (m * g ((N ∩ V).card - 1) - m * g (N ∩ V).card) with hΔ
  have hy : ∀ y ∈ Nv, (if y ∈ N ∩ V then (d : ℝ) * Δ else 0) ≤ ∑ b ∈ R, H y b := by
    intro y hy
    have hvy := (hmemN y).1 hy
    have hdown : ψ (V.erase y) ≤ ψ V := hmono (erase_subset _ _)
    have hz : ∀ z ∈ R, G.Adj y z → (1 - coefP q) * (ψ (V.erase y) - ψ V) ≤ H y z := by
      intro z hz hyz
      simp only [hH, ite_eq_left hyz]
      refine le_edgeVal_outer (G.ne_of_adj hyz) (hA y hvy) (fun U => ?_) (fun U => ?_)
        (hmono (subset_insert _ _)) hdown
      · exact hout z hz U _ fun x hx => by simp [hx]
      · exact hout z hz U _ fun x hx => by simp [hx]
    have hsum : ∑ b ∈ R, H y b = ∑ b ∈ R.filter (G.Adj y), H y b := by
      rw [Finset.sum_filter_of_ne]
      intro b _ hb
      by_contra h
      exact hb (ite_eq_right h)
    have hcard : (R.filter (G.Adj y)).card ≤ d := by
      have hsub : R.filter (G.Adj y) ⊆ (univ.filter fun z => G.Adj y z).erase v := by
        intro z hz
        rw [mem_filter] at hz
        rw [mem_erase, mem_filter]
        exact ⟨((hmemR z).1 hz.1).1, mem_univ _, hz.2⟩
      have hv' : v ∈ univ.filter fun z => G.Adj y z := by simpa using hvy.symm
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv'] at h1
      have h2 := hdeg' y hvy
      omega
    have hlow := Finset.card_nsmul_le_sum (R.filter (G.Adj y)) (fun b => H y b)
      ((1 - coefP q) * (ψ (V.erase y) - ψ V)) fun z hz' => hz z (mem_filter.1 hz').1 (mem_filter.1 hz').2
    rw [nsmul_eq_mul, ← hsum] at hlow
    have hneg : (1 - coefP q) * (ψ (V.erase y) - ψ V) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Coins.one_sub_coefP_nonneg q) (sub_nonpos.2 hdown)
    have hd : (d : ℝ) * ((1 - coefP q) * (ψ (V.erase y) - ψ V)) ≤ ∑ b ∈ R, H y b :=
      (mul_le_mul_of_nonpos_right (Nat.cast_le.2 hcard) hneg).trans hlow
    split_ifs with h
    · rw [mem_inter] at h
      have hyw : y ≠ w := by
        rw [hN] at h
        exact ne_of_mem_erase h.1
      have hke : (N ∩ V.erase y).card = (N ∩ V).card - 1 := by
        rw [Finset.inter_erase, Finset.card_erase_of_mem (mem_inter.2 h)]
      have hψy : ψ (V.erase y) = m * g ((N ∩ V).card - 1) := by
        rw [← hke]
        refine hg _ (by simp [G.ne_of_adj hvy]) (by simp [Ne.symm hyw])
      rw [hψy, hg V Iff.rfl Iff.rfl] at hd
      exact hd
    · have h0 : ψ (V.erase y) = ψ V := by
        by_cases hyV : y ∈ V
        · have hyw : y = w := by
            by_contra hyw
            apply h
            rw [mem_inter, hN]
            exact ⟨mem_erase.2 ⟨hyw, hy⟩, hyV⟩
          rw [hyw]; exact hw
        · rw [erase_eq_of_notMem hyV]
      rw [h0, sub_self, mul_zero, mul_zero] at hd
      exact hd
  have hfin := Finset.sum_le_sum hy
  have hNN' : Nv ∩ (N ∩ V) = N ∩ V := by
    refine Finset.inter_eq_right.2 fun x hx => ?_
    rw [mem_inter, hN] at hx
    exact mem_of_mem_erase hx.1
  rw [Finset.sum_ite_mem, hNN', Finset.sum_const, nsmul_eq_mul] at hfin
  refine le_trans (le_of_eq ?_) hfin
  rw [hΔ]
  ring

open Classical in
theorem star_step {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {d : ℕ} {μ : ℝ} {G0 G1 : ℕ → ℝ}
    (hc : IsCert q d μ G0 G1) {v w x : Fin n} (hv : v ∈ A) (hvw : G.Adj v w) (hvx : G.Adj v x) (hxw : x ≠ w)
    (hA : ∀ y, G.Adj v y → y ∈ A) (hdeg : (univ.filter fun y => G.Adj v y).card = d + 1)
    (hdeg' : ∀ y, G.Adj v y → (univ.filter fun z => G.Adj y z).card ≤ d + 1)
    (htri : ∀ y z, G.Adj v y → G.Adj v z → ¬ G.Adj y z) {φ : Fn n} (hφ : Monotone φ) (hφ0 : 0 ≤ φ)
    (hφe : ∀ V, gen q (graphRate G) A φ V ≤ μ * φ V) : G1 1 * φ {v, w} ≤ φ {x, v} := by
  set m := φ {v, w} with hm
  have hm0 : 0 ≤ m := hφ0 _
  set N := (univ.filter fun y => G.Adj v y).erase w with hN
  have hwN : w ∈ univ.filter fun y => G.Adj v y := by simpa using hvw
  have hNd : N.card = d := by rw [hN, Finset.card_erase_of_mem hwN, hdeg, Nat.add_sub_cancel]
  have hmemN : ∀ y, y ∈ N ↔ y ≠ w ∧ G.Adj v y := fun y => by simp [hN]
  have hvN : v ∉ N := fun h => G.loopless.irrefl _ ((hmemN v).1 h).2
  have hwv : w ≠ v := (G.ne_of_adj hvw).symm
  set ψ := starFn m v w N G0 G1 with hψ
  have hmono : Monotone ψ :=
    starFn_monotone hm0 hc.le hc.le_one (fun k hk => hc.mono0 k (hNd ▸ hk)) (fun k hk => hc.mono1 k (hNd ▸ hk))
  have hcomp : ψ ≤ φ := by
    refine le_of_comparison (q := q) (A := A) (graphRate_nonneg G) hc.pos (fun V => v ∈ V ∧ w ∈ V) ?_
      (fun V _ => hφe V) ?_
    · rintro V ⟨h1, h2⟩
      simp only [hψ, starFn, ite_eq_left h1, ite_eq_left h2]
      exact hφ (insert_subset h1 (singleton_subset_iff.2 h2))
    intro V hV
    have hk : (N ∩ V).card ≤ d := hNd ▸ Finset.card_le_card Finset.inter_subset_left
    have hkc : ((N \ V).card : ℝ) = (d : ℝ) - (N ∩ V).card := by
      have h := Finset.card_sdiff_add_card_inter N V
      rw [hNd] at h
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h
    have hcongr : ∀ U U' : Finset (Fin n), (v ∈ U' ↔ v ∈ U) → (w ∈ U' ↔ w ∈ U) → N ∩ U' = N ∩ U → ψ U' = ψ U :=
      fun U U' h1 h2 h3 => starFn_congr h1 h2 h3
    have hw : ψ (V.erase w) = ψ V := by
      by_cases hvV : v ∈ V
      · rw [erase_eq_of_notMem fun hwV => hV ⟨hvV, hwV⟩]
      · have h1 : v ∉ V.erase w := fun h => hvV (mem_of_mem_erase h)
        have h2 : N ∩ V.erase w = N ∩ V := by
          rw [Finset.inter_erase, erase_eq_of_notMem fun h => ((hmemN w).1 (mem_of_mem_inter_left h)).1 rfl]
        simp only [hψ, starFn, ite_eq_right h1, ite_eq_right hvV, h2]
    -- the edges at `v`
    have hwA : w ∈ A := hA w hvw
    have hstar : ∑ y ∈ univ.filter (fun y => G.Adj v y), edgeVal q A ψ V v y =
        edgeVal q A ψ V v w + ∑ y ∈ N, edgeVal q A ψ V v y :=
      (Finset.add_sum_erase _ _ hwN).symm
    have hsplit := gen_graphRate_split (q := q) G A ψ V v
    rw [hstar] at hsplit
    rw [hsplit]
    have hp := Coins.coefP_nonneg q
    have hp' := Coins.one_sub_coefP_nonneg q
    have hins : ∀ (U : Finset (Fin n)) (y : Fin n), y ∈ N → y ∉ U → (N ∩ insert y U).card = (N ∩ U).card + 1 :=
      fun U y hy hyU => by
        rw [Finset.inter_insert_of_mem hy, Finset.card_insert_of_notMem fun h => hyU (mem_of_mem_inter_right h)]
    have hNout : ∀ (U : Finset (Fin n)) (y : Fin n), y ∉ N → N ∩ insert y U = N ∩ U :=
      fun U y hy => Finset.inter_insert_of_notMem hy
    have hNer : ∀ (U : Finset (Fin n)) (y : Fin n), y ∉ N → N ∩ U.erase y = N ∩ U :=
      fun U y hy => by rw [Finset.inter_erase, erase_eq_of_notMem fun h => hy (mem_of_mem_inter_left h)]
    have hwN' : w ∉ N := fun h => ((hmemN w).1 h).1 rfl
    by_cases hvV : v ∈ V
    · have hwV : w ∉ V := fun h => hV ⟨hvV, h⟩
      have hψV : ψ V = m * G1 (N ∩ V).card := by simp only [hψ, starFn, ite_eq_left hvV, ite_eq_right hwV]
      have hout := star_outer (q := q) (A := A) (m := m) (g := G1) (V := V) hvw hA hdeg' htri N hN hψ hmono
        (fun U h1 h2 => by simp only [hψ, starFn, ite_eq_left (h1.2 hvV), ite_eq_right (mt h2.1 hwV)]) hw
      have hew : edgeVal q A ψ V v w = coefP q * (m - m * G1 (N ∩ V).card) +
          (1 - coefP q) * (m * G0 (N ∩ V).card - m * G1 (N ∩ V).card) := by
        have hcf : IsConflict V ⟨(v, w), hwv.symm⟩ := Or.inl ⟨hvV, hwV⟩
        have h1 : ψ (insert v (insert w V)) = m := by
          simp only [hψ, starFn, ite_eq_left (mem_insert_self v _),
            ite_eq_left (mem_insert_of_mem (mem_insert_self w V))]
        have h2 : ψ ((V.erase v).erase w) = m * G0 (N ∩ V).card := by
          have h3 : v ∉ (V.erase v).erase w := by simp
          simp only [hψ, starFn, ite_eq_right h3, hNer _ w hwN', hNer _ v hvN]
        rw [edgeVal_mem ψ V hwv.symm hv hwA, Coins.step_true hcf, Coins.step_false hcf]
        dsimp only
        rw [h1, h2, hψV]
        ring
      have hey : ∀ y ∈ N, edgeVal q A ψ V v y = if y ∈ V then 0 else
          coefP q * (m * G1 ((N ∩ V).card + 1) - m * G1 (N ∩ V).card) +
            (1 - coefP q) * (m * G0 (N ∩ V).card - m * G1 (N ∩ V).card) := by
        intro y hy
        obtain ⟨hyw, hvy⟩ := (hmemN y).1 hy
        have hne : v ≠ y := G.ne_of_adj hvy
        rw [edgeVal_mem ψ V hne hv (hA y hvy)]
        split_ifs with hyV
        · have hcf : ¬ IsConflict V ⟨(v, y), hne⟩ := by
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h hyV
            · exact h hvV
          rw [Coins.step_of_not_conflict hcf, Coins.step_of_not_conflict hcf]
          ring
        · have hcf : IsConflict V ⟨(v, y), hne⟩ := Or.inl ⟨hvV, hyV⟩
          have h1 : ψ (insert v (insert y V)) = m * G1 ((N ∩ V).card + 1) := by
            have hwU : w ∉ insert v (insert y V) := by simp [hwv, Ne.symm hyw, hwV]
            simp only [hψ, starFn, ite_eq_left (mem_insert_self v _), ite_eq_right hwU, hNout _ v hvN, hins V y hy hyV]
          have h2 : ψ ((V.erase v).erase y) = m * G0 (N ∩ V).card := by
            have h3 : v ∉ (V.erase v).erase y := by simp
            rw [erase_eq_of_notMem (show y ∉ V.erase v from fun h => hyV (mem_of_mem_erase h))] at h3 ⊢
            simp only [hψ, starFn, ite_eq_right h3, hNer _ v hvN]
          rw [Coins.step_true hcf, Coins.step_false hcf]
          dsimp only
          rw [h1, h2, hψV]
          ring
      have hsumN : ∑ y ∈ N, edgeVal q A ψ V v y = ((d : ℝ) - (N ∩ V).card) *
          (coefP q * (m * G1 ((N ∩ V).card + 1) - m * G1 (N ∩ V).card) +
            (1 - coefP q) * (m * G0 (N ∩ V).card - m * G1 (N ∩ V).card)) := by
        rw [Finset.sum_congr rfl hey, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
          nsmul_eq_mul, ← Finset.sdiff_eq_filter, hkc]
      have hcert := mul_le_mul_of_nonneg_left (hc.active _ hk) hm0
      rw [hew, hsumN, hψV]
      linarith only [hcert, hout]
    · have hψV : ψ V = m * G0 (N ∩ V).card := by simp only [hψ, starFn, ite_eq_right hvV]
      have hout := star_outer (q := q) (A := A) (m := m) (g := G0) (V := V) hvw hA hdeg' htri N hN hψ hmono
        (fun U h1 _ => by simp only [hψ, starFn, ite_eq_right (mt h1.1 hvV)]) hw
      have hew : 0 ≤ edgeVal q A ψ V v w := by
        rw [edgeVal_mem ψ V hwv.symm hv hwA]
        by_cases hwV : w ∈ V
        · have hcf : IsConflict V ⟨(v, w), hwv.symm⟩ := Or.inr ⟨hvV, hwV⟩
          rw [Coins.step_true hcf, Coins.step_false hcf]
          dsimp only
          have h1 : ψ V ≤ ψ (insert v (insert w V)) :=
            hmono ((subset_insert _ _).trans (subset_insert _ _))
          have h2 : ψ ((V.erase v).erase w) = ψ V := by rw [erase_eq_of_notMem hvV]; exact hw
          rw [h2]
          have h3 := mul_le_mul_of_nonneg_left h1 hp
          linarith only [h3]
        · have hcf : ¬ IsConflict V ⟨(v, w), hwv.symm⟩ := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hvV h
            · exact hwV h
          rw [Coins.step_of_not_conflict hcf, Coins.step_of_not_conflict hcf]
          exact le_of_eq (by ring)
      have hey : ∀ y ∈ N, (if y ∈ V then
          coefP q * (m * G1 (N ∩ V).card - m * G0 (N ∩ V).card) +
            (1 - coefP q) * (m * G0 ((N ∩ V).card - 1) - m * G0 (N ∩ V).card) else 0) ≤
          edgeVal q A ψ V v y := by
        intro y hy
        obtain ⟨hyw, hvy⟩ := (hmemN y).1 hy
        have hne : v ≠ y := G.ne_of_adj hvy
        rw [edgeVal_mem ψ V hne hv (hA y hvy)]
        split_ifs with hyV
        · have hcf : IsConflict V ⟨(v, y), hne⟩ := Or.inr ⟨hvV, hyV⟩
          have h1 : m * G1 (N ∩ V).card ≤ ψ (insert v (insert y V)) := by
            have hNU : N ∩ insert v (insert y V) = N ∩ V := by
              rw [hNout _ v hvN, Finset.insert_eq_of_mem hyV]
            simp only [hψ, starFn, ite_eq_left (mem_insert_self v _), hNU]
            split_ifs
            · exact mul_le_of_le_one_right hm0 (hc.le_one _)
            · exact le_rfl
          have h2 : ψ ((V.erase v).erase y) = m * G0 ((N ∩ V).card - 1) := by
            have h3 : v ∉ V.erase y := fun h => hvV (mem_of_mem_erase h)
            have h4 : (N ∩ V.erase y).card = (N ∩ V).card - 1 := by
              rw [Finset.inter_erase, Finset.card_erase_of_mem (mem_inter.2 ⟨hy, hyV⟩)]
            rw [erase_eq_of_notMem hvV]
            simp only [hψ, starFn, ite_eq_right h3, h4]
          rw [Coins.step_true hcf, Coins.step_false hcf]
          dsimp only
          rw [h2, hψV]
          have h5 := mul_le_mul_of_nonneg_left h1 hp
          linarith only [h5]
        · have hcf : ¬ IsConflict V ⟨(v, y), hne⟩ := by
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact hvV h
            · exact hyV h
          rw [Coins.step_of_not_conflict hcf, Coins.step_of_not_conflict hcf]
          exact le_of_eq (by ring)
      have hsumN := Finset.sum_le_sum hey
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul] at hsumN
      have hcert := mul_le_mul_of_nonneg_left (hc.inactive _ hk) hm0
      rw [hψV]
      linarith only [hcert, hout, hsumN, hew]
  have h := hcomp {x, v}
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  have h1 : v ∈ ({x, v} : Finset (Fin n)) := by simp
  have h2 : w ∉ ({x, v} : Finset (Fin n)) := by simp [hwv, Ne.symm hxw]
  have h3 : N ∩ {x, v} = {x} := by
    rw [Finset.inter_insert_of_mem ((hmemN x).2 ⟨hxw, hvx⟩), Finset.inter_singleton_of_notMem hvN]
    rfl
  simp only [hψ, starFn, ite_eq_left h1, ite_eq_right h2, h3, card_singleton] at h
  rwa [mul_comm]

open Classical in
theorem hop_step {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {v w : Fin n}
    (hv : v ∈ A) (hw : w ∈ A) (hvw : G.Adj v w) (hdeg : (univ.filter fun y => G.Adj v y).card ≤ d + 1) {φ : Fn n}
    (hφ : Monotone φ) (hφ0 : 0 ≤ φ) (hφe : ∀ V, gen q (graphRate G) A φ V ≤ μ * φ V) :
    coefP q / (μ + d + 1) * φ {v, w} ≤ φ {v} := by
  set m := φ {v, w} with hm
  have hm0 : 0 ≤ m := hφ0 _
  have hwv : w ≠ v := (G.ne_of_adj hvw).symm
  have hp := Coins.coefP_nonneg q
  have hp' := Coins.one_sub_coefP_nonneg q
  have hp1 := Coins.coefP_le_one q
  have hden : 0 < μ + d + 1 := by positivity
  set β := coefP q / (μ + d + 1) with hβ
  have hβ0 : 0 ≤ β := div_nonneg hp hden.le
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hden]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith only [hp1, this, hμ]
  have hβm : β * (μ + d + 1) = coefP q := div_mul_cancel₀ _ hden.ne'
  set ψ := starFn m v w ∅ (fun _ => 0) (fun _ => β) with hψ
  have hmono : Monotone ψ :=
    starFn_monotone hm0 (fun _ => hβ0) (fun _ => hβ1) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have hψ0 : 0 ≤ ψ := fun V => by
    simp only [hψ, starFn, Pi.zero_apply]
    split_ifs
    · exact hm0
    · exact mul_nonneg hm0 hβ0
    · exact mul_nonneg hm0 le_rfl
  have hcomp : ψ ≤ φ := by
    refine le_of_comparison (q := q) (A := A) (graphRate_nonneg G) hμ (fun V => v ∈ V ∧ w ∈ V) ?_
      (fun V _ => hφe V) ?_
    · rintro V ⟨h1, h2⟩
      simp only [hψ, starFn, ite_eq_left h1, ite_eq_left h2]
      exact hφ (insert_subset h1 (singleton_subset_iff.2 h2))
    intro V hV
    have hmin : ∀ U : Finset (Fin n), (v ∈ U ↔ v ∈ V) → ψ V ≤ ψ U := by
      intro U hU
      by_cases hvV : v ∈ V
      · have hwV : w ∉ V := fun h => hV ⟨hvV, h⟩
        simp only [hψ, starFn, ite_eq_left hvV, ite_eq_left (hU.2 hvV), ite_eq_right hwV]
        split_ifs
        · exact mul_le_of_le_one_right hm0 hβ1
        · exact le_rfl
      · have h0 : ψ V = 0 := by simp only [hψ, starFn, ite_eq_right hvV, mul_zero]
        rw [h0]
        exact hψ0 U
    rw [gen_graphRate_split G A ψ V v]
    have hrest : 0 ≤ ∑ a ∈ univ.erase v, ∑ b ∈ univ.erase v,
        if G.Adj a b then edgeVal q A ψ V a b else 0 := by
      refine Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => ?_
      split_ifs
      · exact edgeVal_nonneg hmin (ne_of_mem_erase ha) (ne_of_mem_erase hb)
      · exact le_rfl
    by_cases hvV : v ∈ V
    · have hwV : w ∉ V := fun h => hV ⟨hvV, h⟩
      have hψV : ψ V = m * β := by simp only [hψ, starFn, ite_eq_left hvV, ite_eq_right hwV]
      have hwN : w ∈ univ.filter fun y => G.Adj v y := by simpa using hvw
      have hew : edgeVal q A ψ V v w = coefP q * (m - m * β) + (1 - coefP q) * (0 - m * β) := by
        have hcf : IsConflict V ⟨(v, w), hwv.symm⟩ := Or.inl ⟨hvV, hwV⟩
        have h1 : ψ (insert v (insert w V)) = m := by
          simp only [hψ, starFn, ite_eq_left (mem_insert_self v _),
            ite_eq_left (mem_insert_of_mem (mem_insert_self w V))]
        have h2 : ψ ((V.erase v).erase w) = 0 := by
          have h3 : v ∉ (V.erase v).erase w := by simp
          simp only [hψ, starFn, ite_eq_right h3, mul_zero]
        rw [edgeVal_mem ψ V hwv.symm hv hw, Coins.step_true hcf, Coins.step_false hcf]
        dsimp only
        rw [h1, h2, hψV]
        ring
      have hsum := Finset.card_nsmul_le_sum ((univ.filter fun y => G.Adj v y).erase w)
        (fun y => edgeVal q A ψ V v y) (-((1 - coefP q) * ψ V)) fun y hy =>
          neg_le_edgeVal hmono hψ0 V (G.ne_of_adj (mem_filter.1 (mem_of_mem_erase hy)).2) hv
      rw [nsmul_eq_mul, hψV] at hsum
      have hcard : ((univ.filter fun y => G.Adj v y).erase w).card ≤ d := by
        rw [Finset.card_erase_of_mem hwN]
        omega
      have hneg : -((1 - coefP q) * (m * β)) ≤ 0 := neg_nonpos.2 (mul_nonneg hp' (mul_nonneg hm0 hβ0))
      have hd := (mul_le_mul_of_nonpos_right (Nat.cast_le (α := ℝ).2 hcard) hneg).trans hsum
      rw [← Finset.add_sum_erase _ _ hwN, hew, hψV]
      have h4 : m * β * (μ + d + 1) = m * coefP q := by rw [mul_assoc, hβm]
      have h5 : 0 ≤ (d : ℝ) * coefP q * (m * β) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hp) (mul_nonneg hm0 hβ0)
      linarith only [hd, h4, h5, hrest]
    · have hψV : ψ V = 0 := by simp only [hψ, starFn, ite_eq_right hvV, mul_zero]
      have hsum : 0 ≤ ∑ y ∈ univ.filter (fun y => G.Adj v y), edgeVal q A ψ V v y := by
        refine Finset.sum_nonneg fun y hy => ?_
        have hne : v ≠ y := G.ne_of_adj (mem_filter.1 hy).2
        have h := neg_le_edgeVal (q := q) hmono hψ0 V hne hv
        rwa [hψV, mul_zero, neg_zero] at h
      rw [hψV, mul_zero]
      linarith only [hsum, hrest]
  have h := hcomp {v}
  have h1 : v ∈ ({v} : Finset (Fin n)) := mem_singleton_self v
  have h2 : w ∉ ({v} : Finset (Fin n)) := by simpa using hwv
  simp only [hψ, starFn, ite_eq_left h1, ite_eq_right h2] at h
  rwa [mul_comm]

end StrongDesign.Local

end
