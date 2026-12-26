import Designs.Graphs.BfsTree
import Designs.TwoCopies.WeightFunction.WeightOneGate
import Designs.TwoCopies.VoterReduction.Coins

/-!
# Weights that move along an edge when a gate acts on it

`G` is a connected graph on the sites. For weights `u` on the sites let `out u D` be the total weight of the sites
outside `D`, the set of active sites. Two facts:

* One gate on `{x, y}` does not increase `out` in expectation, even if weight is moved between `x` and `y` at that
  moment, as long as the ratio of the two weights before the gate is between `q⁻²` and `q²` (`gate_out_le`).
* Let `k_o(z) = λ^{-dist(o, z)}`, `λ < q²`. Let `o` be the centre with the smallest relative weight of inactive sites.
  Start with the weights `(1 - κ) k_o` on the inactive sites and a little more than `k_o` on the active ones, with the
  same total, and move the difference along the breadth-first tree from `o`, each tree edge at its last gate. All
  weights on the way stay within a factor `1 ± κΩ` of `k_o`, so the ratio condition holds. At the end the weights are
  `k_o`.

Hence a gate list that contains every edge of `G` multiplies the smallest relative weight of the inactive sites by at
most `1 - κ` in expectation. No conflict has to be counted.

## Main results

* `window_le`: the contraction for a gate list that contains every edge of `G`.
* `list_le`: no increase for an arbitrary list of gates on edges of `G`.
* `edge_le`: one gate on a random edge, `1 - κ w_min`.
* `rate_le`: the value `κ = (Q - λ)/((Q + λ) Ω)`, `Q = q²`, is allowed.
* `pot_contract`: the same for the potential `pot`, the smallest relative weight over all centres.
-/

open Finset

noncomputable section

namespace StrongDesign.Moving

open StrongDesign.Coins

variable {n q : ℕ} {G : SimpleGraph (Fin n)} {lam : ℝ} {o : Fin n}

/-- Total weight outside `S`. -/
def out (u : Fin n → ℝ) (S : Finset (Fin n)) : ℝ := ∑ z ∈ Sᶜ, u z

/-! ## One gate -/

/-- The weights `a` and `b` differ only by a shift between `x` and `y`, and `a` satisfies the ratio condition there. -/
structure Shift (Q : ℝ) (a b : Fin n → ℝ) (x y : Fin n) : Prop where
  off : ∀ z, z ≠ x → z ≠ y → a z = b z
  sum : a x + a y = b x + b y
  nonneg : ∀ z, 0 ≤ b z
  left : a y ≤ Q * a x
  right : a x ≤ Q * a y

theorem Shift.symm {Q : ℝ} {a b : Fin n → ℝ} {x y : Fin n} (h : Shift Q a b x y) : Shift Q a b y x :=
  ⟨fun z h1 h2 => h.off z h2 h1, by linarith only [h.sum], h.nonneg, h.right, h.left⟩

theorem out_split (u : Fin n → ℝ) {x y : Fin n} (hxy : x ≠ y) (S : Finset (Fin n)) :
    out u S = ∑ z ∈ (univ.erase x).erase y, (if z ∈ S then 0 else u z) + (if x ∈ S then 0 else u x) +
      (if y ∈ S then 0 else u y) := by
  have h : out u S = ∑ z, if z ∈ S then 0 else u z := by
    have h1 : out u S = ∑ z, if z ∈ Sᶜ then u z else 0 := by rw [sum_ite_mem, univ_inter]; rfl
    rw [h1]
    exact sum_congr rfl fun z _ => by by_cases hz : z ∈ S <;> simp [hz]
  rw [h, ← sum_erase_add _ _ (mem_univ x), ← sum_erase_add (univ.erase x) _ (mem_erase.2 ⟨hxy.symm, mem_univ y⟩)]
  ring

theorem one_sub_coefP_mul (q : ℕ) : (1 - coefP q) * ((q : ℝ) ^ 2 + 1) ≤ 1 := by
  have : ((q : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  unfold coefP
  rw [sub_mul, div_mul_cancel₀ _ this]
  linarith only

/-- One gate does not increase the weight outside in expectation, even if weight is moved between its two ends. -/
theorem gate_out_le {e : Edge n} {a b : Fin n → ℝ} (h : Shift ((q : ℝ) ^ 2) a b e.1.1 e.1.2) (D : Finset (Fin n)) :
    ex q [e] D (fun D' => out b D') ≤ out a D := by
  have hC : ∀ D' : Finset (Fin n), (∀ z, z ≠ e.1.1 → z ≠ e.1.2 → (z ∈ D' ↔ z ∈ D)) →
      ∑ z ∈ (univ.erase e.1.1).erase e.1.2, (if z ∈ D' then 0 else b z) =
        ∑ z ∈ (univ.erase e.1.1).erase e.1.2, (if z ∈ D then 0 else a z) := fun D' hD' => by
    refine sum_congr rfl fun z hz => ?_
    simp only [mem_erase, mem_univ, and_true] at hz
    simp only [hD' z hz.2 hz.1, h.off z hz.2 hz.1]
  have hs : 0 ≤ a e.1.1 + a e.1.2 := by
    rw [h.sum]
    exact add_nonneg (h.nonneg _) (h.nonneg _)
  simp only [ex_cons, ex_nil]
  rw [out_split a e.2 D]
  by_cases hc : IsConflict D e
  · -- both ends are active with probability `p`, none of them otherwise
    have t1 : e.1.1 ∈ step D e true ∧ e.1.2 ∈ step D e true := by rw [step_true hc]; simp
    have f1 : e.1.1 ∉ step D e false ∧ e.1.2 ∉ step D e false := by rw [step_false hc]; simp
    rw [out_split b e.2 (step D e true), out_split b e.2 (step D e false),
      hC (step D e true) fun z h1 h2 => mem_step_iff true (Or.inr ⟨h1, h2⟩),
      hC (step D e false) fun z h1 h2 => mem_step_iff false (Or.inr ⟨h1, h2⟩)]
    simp only [t1.1, t1.2, f1.1, f1.2, ↓reduceIte]
    have aux : ∀ s t : ℝ, 0 ≤ s + t → s ≤ (q : ℝ) ^ 2 * t → (1 - coefP q) * (s + t) ≤ t := fun s t hst hle => by
      have ht : 0 ≤ t := by
        by_contra hneg
        push Not at hneg
        nlinarith only [hst, hle, hneg, mul_nonneg (sq_nonneg (q : ℝ)) (by linarith only [hneg] : 0 ≤ -t)]
      have e1 := mul_le_mul_of_nonneg_left (by linarith only [hle] : s + t ≤ ((q : ℝ) ^ 2 + 1) * t)
        (one_sub_coefP_nonneg q)
      have e2 := mul_le_mul_of_nonneg_right (one_sub_coefP_mul q) ht
      linarith only [e1, e2]
    have hs' : (1 - coefP q) * (a e.1.1 + a e.1.2) = (1 - coefP q) * (b e.1.1 + b e.1.2) := by rw [h.sum]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceIte]
      linarith only [aux _ _ hs h.right, hs']
    · simp only [h1, h2, ↓reduceIte]
      linarith only [aux _ _ (by linarith only [hs]) h.left, hs']
  · simp only [step_of_not_conflict hc]
    rw [out_split b e.2 D, hC D fun _ _ _ => Iff.rfl]
    have h3 : (if e.1.1 ∈ D then 0 else b e.1.1) + (if e.1.2 ∈ D then 0 else b e.1.2) =
        (if e.1.1 ∈ D then 0 else a e.1.1) + (if e.1.2 ∈ D then 0 else a e.1.2) := by
      unfold IsConflict at hc
      by_cases h1 : e.1.1 ∈ D
      · have h2 : e.1.2 ∈ D := by_contra fun h2 => hc (Or.inl ⟨h1, h2⟩)
        simp only [h1, h2, ↓reduceIte]
      · have h2 : e.1.2 ∉ D := fun h2 => hc (Or.inr ⟨h1, h2⟩)
        simp only [h1, h2, ↓reduceIte]
        exact h.sum.symm
    linarith only [h3]

/-! ## Sums over the descendants in the breadth-first tree -/

instance (t z : Fin n) : Decidable (BfsDesc G o t z) := by unfold BfsDesc; infer_instance

/-- The children of `x` in the breadth-first tree from `o`. -/
def ch (G : SimpleGraph (Fin n)) (o x : Fin n) : Finset (Fin n) := univ.filter fun c => c ≠ o ∧ bfsPar G o c = x

/-- Sum of `r` over the descendants of `x`, with `x` itself. -/
def amt (G : SimpleGraph (Fin n)) (o : Fin n) (r : Fin n → ℝ) (x : Fin n) : ℝ :=
  ∑ z ∈ univ.filter (BfsDesc G o x), r z

theorem mem_ch {x c : Fin n} : c ∈ ch G o x ↔ c ≠ o ∧ bfsPar G o c = x := by simp [ch]

theorem amt_eq (hG : G.Connected) (r : Fin n → ℝ) (x : Fin n) :
    amt G o r x = r x + ∑ c ∈ ch G o x, amt G o r c := by
  have hd : ∀ c ∈ ch G o x, G.dist o x + 1 = G.dist o c := fun c hc => by
    rw [mem_ch] at hc
    rw [← hc.2]
    exact dist_bfsPar hG hc.1
  have hset : univ.filter (BfsDesc G o x) =
      insert x ((ch G o x).biUnion fun c => univ.filter (BfsDesc G o c)) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hz : z = x
      · exact Or.inl hz
      right
      obtain ⟨j, hj⟩ : ∃ j, G.dist o z - G.dist o x = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
        rw [h0] at h2
        exact hz h2
      have h3 := dist_iter hG (o := o) j z (by omega)
      rw [hj, Function.iterate_succ_apply'] at h2
      refine ⟨(bfsPar G o)^[j] z, mem_ch.2 ⟨fun h0 => ?_, h2⟩, by omega, ?_⟩
      · rw [h0, SimpleGraph.dist_self] at h3
        omega
      · rw [show G.dist o z - G.dist o ((bfsPar G o)^[j] z) = j by omega]
    · rintro (rfl | ⟨c, hc, h1, h2⟩)
      · exact ⟨le_rfl, by simp⟩
      · have h3 := hd c hc
        refine ⟨by omega, ?_⟩
        rw [show G.dist o z - G.dist o x = (G.dist o z - G.dist o c) + 1 by omega, Function.iterate_succ_apply', h2]
        exact (mem_ch.1 hc).2
  have hnot : x ∉ (ch G o x).biUnion fun c => univ.filter (BfsDesc G o c) := by
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, not_exists, not_and]
    rintro c hc ⟨h1, -⟩
    have := hd c hc
    omega
  have hdisj : (ch G o x : Set (Fin n)).PairwiseDisjoint fun c => univ.filter (BfsDesc G o c) := by
    intro c hc c' hc' hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    have h1 := (mem_filter.1 hz).2.2
    have h2 := (mem_filter.1 hz').2.2
    rw [← hd c hc] at h1
    rw [← hd c' hc'] at h2
    exact h1.symm.trans h2
  unfold amt
  rw [hset, sum_insert hnot, sum_biUnion hdisj]

theorem amt_root (hG : G.Connected) (r : Fin n → ℝ) : amt G o r o = ∑ z, r z := by
  unfold amt
  rw [filter_true_of_mem fun z _ => ?_]
  exact ⟨by simp, by simpa using iter_dist hG z⟩

theorem amt_nonneg {r : Fin n → ℝ} (h : ∀ z, 0 ≤ r z) (x : Fin n) : 0 ≤ amt G o r x := sum_nonneg fun z _ => h z

theorem amt_sub (g h : Fin n → ℝ) (x : Fin n) : amt G o (fun z => g z - h z) x = amt G o g x - amt G o h x :=
  sum_sub_distrib _ _

/-! ## The weights on the way -/

/-- The weights `w`, after the amount `amt r c` has been moved from `c` to its parent for every `c ∈ P`. -/
def mid (G : SimpleGraph (Fin n)) (o : Fin n) (w r : Fin n → ℝ) (P : Finset (Fin n)) (x : Fin n) : ℝ :=
  w x - (if x ∈ P then amt G o r x else 0) + ∑ c ∈ ch G o x, if c ∈ P then amt G o r c else 0

variable {w r : Fin n → ℝ}

theorem mid_empty (x : Fin n) : mid G o w r ∅ x = w x := by simp [mid]

/-- All amounts moved: the weights are `w - r`. -/
theorem mid_all (hG : G.Connected) (hr : ∑ z, r z = 0) {P : Finset (Fin n)} (hP : ∀ y, y ≠ o → y ∈ P) (x : Fin n) :
    mid G o w r P x = w x - r x := by
  have h1 : (if x ∈ P then amt G o r x else 0) = amt G o r x := by
    by_cases hx : x = o
    · rw [hx, amt_root hG, hr, ite_self]
    · rw [ite_eq_left (hP x hx)]
  have h2 : (∑ c ∈ ch G o x, if c ∈ P then amt G o r c else 0) = ∑ c ∈ ch G o x, amt G o r c :=
    sum_congr rfl fun c hc => ite_eq_left (hP c (mem_ch.1 hc).1)
  unfold mid
  rw [h1, h2, amt_eq hG r x]
  ring

theorem mid_insert {P : Finset (Fin n)} {y : Fin n} (hy : y ∉ P) (hyo : y ≠ o) (x : Fin n) :
    mid G o w r (insert y P) x = mid G o w r P x - (if x = y then amt G o r y else 0) +
      (if x = bfsPar G o y then amt G o r y else 0) := by
  have h1 : (if x ∈ insert y P then amt G o r x else 0) =
      (if x ∈ P then amt G o r x else 0) + (if x = y then amt G o r y else 0) := by
    by_cases hx : x = y
    · subst hx; simp [hy]
    · simp [hx]
  have h2 : (∑ c ∈ ch G o x, if c ∈ insert y P then amt G o r c else 0) =
      (∑ c ∈ ch G o x, if c ∈ P then amt G o r c else 0) + (if x = bfsPar G o y then amt G o r y else 0) := by
    have h3 : ∀ c ∈ ch G o x, (if c ∈ insert y P then amt G o r c else 0) =
        (if c ∈ P then amt G o r c else 0) + (if c = y then amt G o r y else 0) := fun c _ => by
      by_cases hc : c = y
      · subst hc; simp [hy]
      · simp [hc]
    rw [sum_congr rfl h3, sum_add_distrib, sum_ite_eq']
    congr 1
    simp only [mem_ch, hyo, ne_eq, not_false_eq_true, true_and, eq_comm]
  unfold mid
  rw [h1, h2]
  ring

/-- The weights on the way are close to `w`. -/
theorem abs_mid_sub_le (hG : G.Connected) {g h b : Fin n → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hh0 : ∀ z, 0 ≤ h z)
    (hg : ∀ y, amt G o g y ≤ b y) (hh : ∀ y, amt G o h y ≤ b y) (P : Finset (Fin n)) (x : Fin n) :
    |mid G o w (fun z => g z - h z) P x - w x| ≤ b x := by
  have key : ∀ f : Fin n → ℝ, (∀ z, 0 ≤ f z) → 0 ≤ (∑ c ∈ ch G o x, if c ∈ P then amt G o f c else 0) ∧
      (∑ c ∈ ch G o x, if c ∈ P then amt G o f c else 0) ≤ amt G o f x := fun f hf => by
    refine ⟨sum_nonneg fun c _ => ?_, ?_⟩
    · split_ifs <;> [exact amt_nonneg hf c; exact le_rfl]
    · rw [amt_eq hG f x]
      refine le_trans (sum_le_sum fun c _ => ?_) (le_add_of_nonneg_left (hf x))
      split_ifs <;> [exact le_rfl; exact amt_nonneg hf c]
  obtain ⟨g1, g2⟩ := key g hg0
  obtain ⟨h1, h2⟩ := key h hh0
  have e : (∑ c ∈ ch G o x, if c ∈ P then amt G o (fun z => g z - h z) c else 0) =
      (∑ c ∈ ch G o x, if c ∈ P then amt G o g c else 0) - ∑ c ∈ ch G o x, if c ∈ P then amt G o h c else 0 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by rw [amt_sub]; split_ifs <;> ring
  have hgx := hg x
  have hhx := hh x
  unfold mid
  rw [e, amt_sub, abs_le]
  constructor <;> split_ifs <;> linarith only [g1, g2, h1, h2, hgx, hhx]

/-- The ratio condition for weights close to `w`. -/
theorem ratio_le {a : Fin n → ℝ} {Q β : ℝ} (hβ0 : 0 ≤ β) (hQ : 0 ≤ Q) (hβ : lam * (1 + β) ≤ Q * (1 - β))
    (ha : ∀ x, |a x - w x| ≤ β * w x) {x y : Fin n} (hy : 0 ≤ w y) (hxy : w x ≤ lam * w y) : a x ≤ Q * a y := by
  have h1 := (abs_le.1 (ha x)).2
  have h2 := (abs_le.1 (ha y)).1
  calc a x ≤ (1 + β) * w x := by linarith only [h1]
    _ ≤ (1 + β) * (lam * w y) := mul_le_mul_of_nonneg_left hxy (by linarith only [hβ0])
    _ = lam * (1 + β) * w y := by ring
    _ ≤ Q * (1 - β) * w y := mul_le_mul_of_nonneg_right hβ hy
    _ = Q * ((1 - β) * w y) := by ring
    _ ≤ Q * a y := mul_le_mul_of_nonneg_left (by linarith only [h2]) hQ

/-- A shift between weights that are both close to `k_o`. -/
theorem shift_of_close (hG : G.Connected) (hl : 1 ≤ lam) {Q β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hQ : 0 ≤ Q)
    (hβ : lam * (1 + β) ≤ Q * (1 - β)) {a b : Fin n → ℝ} (ha : ∀ x, |a x - kWt G lam o x| ≤ β * kWt G lam o x)
    (hb : ∀ x, |b x - kWt G lam o x| ≤ β * kWt G lam o x) {x y : Fin n} (hxy : G.Adj x y)
    (off : ∀ z, z ≠ x → z ≠ y → a z = b z) (sum : a x + a y = b x + b y) : Shift Q a b x y where
  off := off
  sum := sum
  nonneg z := by
    have h1 := (abs_le.1 (hb z)).1
    have h2 := kWt_nonneg (G := G) (o := o) (by linarith only [hl] : 0 ≤ lam) z
    nlinarith only [h1, mul_nonneg (sub_nonneg.2 hβ1) h2]
  left := ratio_le hβ0 hQ hβ ha (kWt_nonneg (by linarith only [hl]) _) (kWt_le_lam_mul G hl hG hxy.symm o)
  right := ratio_le hβ0 hQ hβ ha (kWt_nonneg (by linarith only [hl]) _) (kWt_le_lam_mul G hl hG hxy o)

/-- A tree edge determines its lower end. -/
theorem treeEdge_inj (hG : G.Connected) {c c' : Fin n} (hc : c ≠ o) (hc' : c' ≠ o)
    (h : s(bfsPar G o c, c) = s(bfsPar G o c', c')) : c = c' := by
  rcases Sym2.eq_iff.1 h with ⟨-, h1⟩ | ⟨h1, h2⟩
  · exact h1
  · have e1 := dist_bfsPar hG hc
    have e2 := dist_bfsPar hG hc'
    rw [h1] at e1
    rw [← h2] at e2
    omega

/-- Moving one amount along its tree edge is a shift. -/
theorem shift_mid (hG : G.Connected) (hl : 1 ≤ lam) {Q β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hQ : 0 ≤ Q)
    (hβ : lam * (1 + β) ≤ Q * (1 - β)) {a b : Fin n → ℝ} (ha : ∀ x, |a x - kWt G lam o x| ≤ β * kWt G lam o x)
    (hb : ∀ x, |b x - kWt G lam o x| ≤ β * kWt G lam o x) {c : Fin n} (hc : c ≠ o) {f : ℝ}
    (hab : ∀ x, a x = b x - (if x = c then f else 0) + (if x = bfsPar G o c then f else 0)) {x y : Fin n}
    (hxy : s(x, y) = s(bfsPar G o c, c)) : Shift Q a b x y := by
  have hne := bfsPar_ne hG hc
  have main : Shift Q a b (bfsPar G o c) c :=
    shift_of_close hG hl hβ0 hβ1 hQ hβ ha hb (bfsPar_adj hG hc)
      (fun z h1 h2 => by simp [hab z, h1, h2])
      (by rw [hab, hab]; simp [hne, hne.symm])
  rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [main, main.symm]

/-! ## A list of gates -/

section Lists

variable {β : ℝ}

open Classical in
/-- The sites whose tree edge occurs in `l`. -/
def below (G : SimpleGraph (Fin n)) (o : Fin n) (l : List (Edge n)) : Finset (Fin n) :=
  univ.filter fun c => c ≠ o ∧ ∃ e ∈ l, edgeSym e = s(bfsPar G o c, c)

theorem mem_below {l : List (Edge n)} {c : Fin n} :
    c ∈ below G o l ↔ c ≠ o ∧ ∃ e ∈ l, edgeSym e = s(bfsPar G o c, c) := by simp [below]

/-- The induction over the list, first gate removed: each amount moves at the last gate on its tree edge. -/
theorem flow_le (hG : G.Connected) (hl : 1 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hβ : lam * (1 + β) ≤ (q : ℝ) ^ 2 * (1 - β))
    (hclose : ∀ P z, |mid G o (kWt G lam o) r P z - kWt G lam o z| ≤ β * kWt G lam o z) (l : List (Edge n))
    (hla : ∀ e ∈ l, G.Adj e.1.1 e.1.2) (D : Finset (Fin n)) :
    ex q l D (defW G lam o) ≤ out (mid G o (kWt G lam o) r (below G o l)) D := by
  have hQ : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
  induction l generalizing D with
  | nil =>
    have h0 : below G o ([] : List (Edge n)) = ∅ := by ext c; simp [mem_below]
    rw [ex_nil, h0]
    exact le_of_eq (sum_congr rfl fun z _ => (mid_empty z).symm)
  | cons g l ih =>
    have hcons : ex q (g :: l) D (defW G lam o) = ex q [g] D (fun E => ex q l E (defW G lam o)) :=
      ex_append q [g] l D _
    rw [hcons]
    refine (ex_mono q _ D fun E => ih (fun g' h => hla g' (List.mem_cons_of_mem _ h)) E).trans ?_
    refine gate_out_le ?_ D
    by_cases hc : ∃ c, c ≠ o ∧ c ∉ below G o l ∧ edgeSym g = s(bfsPar G o c, c)
    · obtain ⟨c, hco, hcl, hcg⟩ := hc
      have h1 : below G o (g :: l) = insert c (below G o l) := by
        ext c'
        rw [mem_insert, mem_below, mem_below]
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl (treeEdge_inj hG h1 hco (h2.symm.trans hcg))
          · exact Or.inr ⟨h1, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hco, Or.inl hcg⟩
          · exact ⟨h1, Or.inr h2⟩
      rw [h1]
      exact shift_mid hG hl hβ0 hβ1 hQ hβ (hclose _) (hclose _) hco (mid_insert hcl hco) hcg
    · have h1 : below G o (g :: l) = below G o l := by
        ext c
        by_cases hcl : c ∈ below G o l
        · simp only [hcl, iff_true]
          obtain ⟨h1, g', h2, h3⟩ := mem_below.1 hcl
          exact mem_below.2 ⟨h1, g', List.mem_cons_of_mem _ h2, h3⟩
        · simp only [hcl, iff_false]
          intro h
          obtain ⟨h1, g', h2, h3⟩ := mem_below.1 h
          rcases List.mem_cons.1 h2 with rfl | h2
          · exact hc ⟨c, h1, hcl, h3⟩
          · exact hcl (mem_below.2 ⟨h1, g', h2, h3⟩)
      rw [h1]
      exact shift_of_close hG hl hβ0 hβ1 hQ hβ (hclose _) (hclose _) (hla g (by simp)) (fun _ _ _ => rfl) rfl

/-- Gates on edges of `G` do not increase the weight of the inactive sites in expectation. -/
theorem list_le (hG : G.Connected) (hl : 1 ≤ lam) (hlq : lam ≤ (q : ℝ) ^ 2) (l : List (Edge n))
    (hla : ∀ e ∈ l, G.Adj e.1.1 e.1.2) (D : Finset (Fin n)) : ex q l D (defW G lam o) ≤ defW G lam o D := by
  have hmid : ∀ P z, mid G o (kWt G lam o) (fun _ => 0) P z = kWt G lam o z := fun P z => by simp [mid, amt]
  refine (flow_le (β := 0) (r := fun _ => 0) hG hl le_rfl zero_le_one (by linarith only [hlq])
    (fun P z => by simp [hmid]) l hla D).trans_eq ?_
  exact sum_congr rfl fun z _ => hmid _ z

end Lists

/-! ## The starting weights -/

/-- `o` has the smallest relative weight of the sites outside `S`. -/
def IsMin (G : SimpleGraph (Fin n)) (lam : ℝ) (o : Fin n) (S : Finset (Fin n)) : Prop :=
  ∀ o', defW G lam o S / volW G lam o ≤ defW G lam o' S / volW G lam o'

/-- The amounts to move: with these `k_o - r` is `(1 - κ) k_o` outside `S`, the total is unchanged, and all weights on
the way are close to `k_o`. -/
theorem exists_start (hG : G.Connected) (hl : 1 ≤ lam) {κ β : ℝ} (hκ : 0 ≤ κ) (hκβ : ∀ o, κ * volW G lam o ≤ β)
    {S : Finset (Fin n)} (hS : S.Nonempty) (hmin : IsMin G lam o S) :
    ∃ r : Fin n → ℝ, ∑ z, r z = 0 ∧ (∀ z ∉ S, r z = κ * kWt G lam o z) ∧
      ∀ P z, |mid G o (kWt G lam o) r P z - kWt G lam o z| ≤ β * kWt G lam o z := by
  have hl0 : 0 < lam := by linarith only [hl]
  have hk := fun o z => (kWt_pos G hl0 o z).le
  set Z := defW G lam o S with hZ
  set A := massW G lam o S with hA
  have hZ0 : 0 ≤ Z := defW_nonneg G hl0 o S
  have hA0 : 0 < A := sum_pos (fun z _ => kWt_pos G hl0 o z) hS
  have hAZ : A + Z = volW G lam o := massW_add_defW G lam o S
  set g : Fin n → ℝ := fun z => if z ∈ S then 0 else κ * kWt G lam o z with hgdef
  set h : Fin n → ℝ := fun z => if z ∈ S then κ * (Z / A) * kWt G lam o z else 0 with hhdef
  have hκZ : 0 ≤ κ * (Z / A) := mul_nonneg hκ (div_nonneg hZ0 hA0.le)
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [hgdef]; split_ifs <;> [exact le_rfl; exact mul_nonneg hκ (hk o z)]
  have hh0 : ∀ z, 0 ≤ h z := fun z => by
    simp only [hhdef]; split_ifs <;> [exact mul_nonneg hκZ (hk o z); exact le_rfl]
  have hsg : ∑ z, g z = κ * Z := by
    simp only [hgdef, hZ, defW, mul_sum]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
    rw [sum_eq_zero fun z hz => ite_eq_left (mem_filter.1 hz).2, zero_add]
    refine sum_congr (by ext z; simp) fun z hz => ite_eq_right (mem_compl.1 hz)
  have hsh : ∑ z, h z = κ * Z := by
    have h1 : ∑ z, h z = κ * (Z / A) * A := by
      simp only [hhdef, hA, massW, mul_sum]
      rw [← sum_filter]
      exact sum_congr (by ext z; simp) fun _ _ => rfl
    rw [h1, mul_assoc, div_mul_cancel₀ _ hA0.ne']
  have hfin : ∀ v, κ * (kWt G lam o v * volW G lam v) ≤ β * kWt G lam o v := fun v => by
    have := mul_le_mul_of_nonneg_right (hκβ v) (hk o v)
    linarith only [this]
  refine ⟨fun z => g z - h z, by rw [sum_sub_distrib, hsg, hsh, sub_self],
    fun z hz => by simp [hgdef, hhdef, hz], abs_mid_sub_le hG hg0 hh0 (fun v => ?_) fun v => ?_⟩
  · -- the inactive part
    refine le_trans ?_ (hfin v)
    calc amt G o g v ≤ ∑ z ∈ univ.filter (BfsDesc G o v), κ * kWt G lam o z := sum_le_sum fun z _ => by
          simp only [hgdef]; split_ifs <;> [exact mul_nonneg hκ (hk o z); exact le_rfl]
      _ = κ * ∑ z ∈ univ.filter (BfsDesc G o v), kWt G lam o z := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_desc_le hG hl v _ fun z hz => (mem_filter.1 hz).2) hκ
  · -- the active part, by minimality of the centre
    refine le_trans ?_ (hfin v)
    have h1 : amt G o h v ≤ κ * (Z / A) * (kWt G lam o v * massW G lam v S) := by
      have e : amt G o h v = κ * (Z / A) * ∑ z ∈ (univ.filter (BfsDesc G o v)).filter (· ∈ S), kWt G lam o z := by
        rw [mul_sum, sum_filter]
        rfl
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hκZ
      rw [massW, mul_sum]
      refine (sum_le_sum fun z hz => kWt_desc_le hG hl (mem_filter.1 (mem_filter.1 hz).1).2).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2)
        fun z _ _ => mul_nonneg (hk o v) (hk v z)
    have h2 : Z * massW G lam v S ≤ A * volW G lam v := by
      have hv := hmin v
      have hvo : 0 < volW G lam o := by linarith only [hAZ, hA0, hZ0]
      have hvv : 0 < volW G lam v := lt_of_lt_of_le one_pos (one_le_volW G hl0 v)
      rw [div_le_div_iff₀ hvo hvv, ← hZ, ← hAZ] at hv
      have hvs := massW_add_defW G lam v S
      have hMv := massW_nonneg G hl0 v S
      have e1 : defW G lam v S = volW G lam v - massW G lam v S := by linarith only [hvs]
      rw [e1] at hv
      nlinarith only [hv, mul_nonneg hA0.le hMv]
    refine h1.trans ?_
    have e2 : κ * (Z / A) * (kWt G lam o v * massW G lam v S) =
        κ * kWt G lam o v * (Z * massW G lam v S / A) := by ring
    rw [e2, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ (hk o v))
    rw [div_le_iff₀ hA0]
    linarith only [h2]

theorem out_start {κ : ℝ} {S : Finset (Fin n)} (hr : ∀ z ∉ S, r z = κ * kWt G lam o z) (t : ℝ) :
    out (fun z => kWt G lam o z - t * r z) S = (1 - t * κ) * defW G lam o S := by
  rw [out, defW, mul_sum]
  exact sum_congr rfl fun z hz => by rw [hr z (mem_compl.1 hz)]; ring

/-! ## The contraction -/

/-- **One window.** If `l` contains every edge of `G`, the weight of the inactive sites for the minimising centre is
multiplied by at most `1 - κ` in expectation. -/
theorem window_le {κ β : ℝ} (hG : G.Connected) (hl : 1 ≤ lam) (hκ : 0 ≤ κ) (hκβ : ∀ o, κ * volW G lam o ≤ β)
    (hβ1 : β ≤ 1) (hβ : lam * (1 + β) ≤ (q : ℝ) ^ 2 * (1 - β)) (l : List (Edge n))
    (hla : ∀ e ∈ l, G.Adj e.1.1 e.1.2) (hcov : ∀ i j, G.Adj i j → ∃ e ∈ l, edgeSym e = s(i, j))
    {D : Finset (Fin n)} (hD : D.Nonempty) (hmin : IsMin G lam o D) :
    ex q l D (defW G lam o) ≤ (1 - κ) * defW G lam o D := by
  have hβ0 : 0 ≤ β := (mul_nonneg hκ (zero_le_one.trans (one_le_volW G (by linarith only [hl]) o))).trans (hκβ o)
  obtain ⟨r, hr0, hr, hclose⟩ := exists_start hG hl hκ hκβ hD hmin
  refine (flow_le hG hl hβ0 hβ1 hβ hclose l hla D).trans_eq ?_
  have h := out_start hr 1
  rw [one_mul] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  rw [mid_all hG hr0 (fun c hc => mem_below.2 ⟨hc, hcov _ _ (bfsPar_adj hG hc)⟩) z]
  simp only [one_mul]

/-- **One gate on a random edge.** The weight of the inactive sites for the minimising centre is multiplied by at most
`1 - w_min κ` in expectation. -/
theorem edge_le {pr : Edge n → ℝ} {κ β wmin : ℝ} (hG : G.Connected)
    (hl : 1 ≤ lam) (hκ : 0 ≤ κ) (hκβ : ∀ o, κ * volW G lam o ≤ β) (hβ1 : β ≤ 1)
    (hβ : lam * (1 + β) ≤ (q : ℝ) ^ 2 * (1 - β)) (hpr : ∀ e, 0 ≤ pr e) (hsum : ∑ e, pr e = 1)
    (hadj : ∀ e, pr e ≠ 0 → G.Adj e.1.1 e.1.2) (hw0 : 0 < wmin)
    (hw : ∀ c, c ≠ o → wmin ≤ ∑ e : Edge n, if edgeSym e = s(bfsPar G o c, c) then pr e else 0)
    {V : Finset (Fin n)} (hV : V.Nonempty) (hmin : IsMin G lam o V) :
    ∑ e, pr e * ex q [e] V (defW G lam o) ≤ (1 - wmin * κ) * defW G lam o V := by
  have hβ0 : 0 ≤ β := (mul_nonneg hκ (zero_le_one.trans (one_le_volW G (by linarith only [hl]) o))).trans (hκβ o)
  have hk := fun z => kWt_nonneg (G := G) (o := o) (by linarith only [hl] : 0 ≤ lam) z
  obtain ⟨r, hr0, hr, hclose⟩ := exists_start hG hl hκ hκβ hV hmin
  set k := kWt G lam o
  set π : Fin n → ℝ := fun c => ∑ e : Edge n, if edgeSym e = s(bfsPar G o c, c) then pr e else 0 with hπ
  set f : Fin n → Fin n → ℝ := fun c z => mid G o k r {c} z - k z with hf
  -- the weights before the gate `e`: only the fraction `w_min/π_c` of the amount of `c` is moved
  set a : Edge n → Fin n → ℝ := fun e z =>
    k z + ∑ c ∈ univ.erase o, if edgeSym e = s(bfsPar G o c, c) then wmin / π c * f c z else 0 with ha
  have hf' : ∀ c, c ≠ o → ∀ z, f c z = -(if z = c then amt G o r c else 0) +
      (if z = bfsPar G o c then amt G o r c else 0) := fun c hc z => by
    have := mid_insert (G := G) (w := k) (r := r) (notMem_empty c) hc z
    rw [insert_empty_eq, mid_empty] at this
    simp only [hf, this]
    ring
  have hgate : ∀ e, pr e * ex q [e] V (defW G lam o) ≤ pr e * out (a e) V := by
    intro e
    by_cases he : pr e = 0
    · simp [he]
    refine mul_le_mul_of_nonneg_left ?_ (hpr e)
    show ex q [e] V (fun D => out k D) ≤ out (a e) V
    refine gate_out_le ?_ V
    have hkk : ∀ z, |k z - k z| ≤ β * k z := fun z => by simpa using mul_nonneg hβ0 (hk z)
    by_cases hc : ∃ c, c ≠ o ∧ edgeSym e = s(bfsPar G o c, c)
    · obtain ⟨c, hco, hce⟩ := hc
      have hae : ∀ z, a e z = k z + wmin / π c * f c z := fun z => by
        simp only [ha]
        rw [sum_eq_single_of_mem c (mem_erase.2 ⟨hco, mem_univ c⟩) fun c' hc' hne => ite_eq_right fun h' =>
          hne (treeEdge_inj hG (mem_erase.1 hc').1 hco (h'.symm.trans hce)), ite_eq_left hce]
      have hθ0 : 0 ≤ wmin / π c := div_nonneg hw0.le (hw0.le.trans (hw c hco))
      have hθ1 : wmin / π c ≤ 1 := (div_le_one (hw0.trans_le (hw c hco))).2 (hw c hco)
      refine shift_mid hG hl hβ0 hβ1 (by positivity) hβ (fun z => ?_) hkk hco (f := wmin / π c * amt G o r c)
        (fun z => ?_) hce
      · rw [hae, add_sub_cancel_left, abs_mul, abs_of_nonneg hθ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans (hclose {c} z)
      · rw [hae, hf' c hco, mul_add, mul_neg, mul_ite, mul_ite, mul_zero]
        ring
    · have hae : a e = k := by
        funext z
        simp only [ha]
        rw [sum_eq_zero fun c hc' => ite_eq_right fun h' => hc ⟨c, (mem_erase.1 hc').1, h'⟩, add_zero]
      rw [hae]
      exact shift_of_close hG hl hβ0 hβ1 (by positivity) hβ hkk hkk (hadj e he) (fun _ _ _ => rfl) rfl
  refine (sum_le_sum fun e _ => hgate e).trans_eq ?_
  -- the average of the weights before the gate
  have hall : ∀ z, ∑ c ∈ univ.erase o, f c z = -r z := by
    intro z
    have h1 := mid_all (w := k) hG hr0 (P := univ.erase o) (fun c hc => mem_erase.2 ⟨hc, mem_univ c⟩) z
    rw [sum_congr rfl fun c hc => hf' c (mem_erase.1 hc).1 z, sum_add_distrib, sum_neg_distrib, sum_ite_eq]
    unfold mid at h1
    have h2 : (∑ c ∈ ch G o z, if c ∈ univ.erase o then amt G o r c else 0) =
        ∑ c ∈ univ.erase o, if z = bfsPar G o c then amt G o r c else 0 := by
      rw [← sum_filter, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext c
      simp only [mem_filter, mem_ch, mem_erase, mem_univ, and_true, eq_comm]
      tauto
    rw [h2] at h1
    linarith only [h1]
  have havg : ∀ z, ∑ e, pr e * a e z = k z - wmin * r z := by
    intro z
    simp only [ha, mul_add, sum_add_distrib, mul_sum]
    rw [← sum_mul, hsum, one_mul, sum_comm, sub_eq_add_neg, ← mul_neg, ← hall z, mul_sum]
    congr 1
    refine sum_congr rfl fun c hc => ?_
    have hπc : π c ≠ 0 := (hw0.trans_le (hw c (mem_erase.1 hc).1)).ne'
    calc ∑ e, pr e * (if edgeSym e = s(bfsPar G o c, c) then wmin / π c * f c z else 0)
        = ∑ e, (if edgeSym e = s(bfsPar G o c, c) then pr e else 0) * (wmin / π c * f c z) :=
          sum_congr rfl fun e _ => by split_ifs <;> simp
      _ = π c * (wmin / π c * f c z) := (sum_mul _ _ _).symm
      _ = wmin * f c z := by field_simp
  rw [← out_start hr wmin]
  simp only [out, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => havg z

/-! ## The rate -/

/-- `κ = (Q - λ)/((Q + λ) Ω)` satisfies the conditions of `window_le`, with `β = (Q - λ)/(Q + λ)`. -/
theorem rate_le {Q Ω : ℝ} (hl : 1 ≤ lam) (hlQ : lam ≤ Q) (hΩ : ∀ o, volW G lam o ≤ Ω) (hΩ1 : 1 ≤ Ω) :
    0 ≤ (Q - lam) / ((Q + lam) * Ω) ∧ (∀ o, (Q - lam) / ((Q + lam) * Ω) * volW G lam o ≤ (Q - lam) / (Q + lam)) ∧
      (Q - lam) / (Q + lam) ≤ 1 ∧
      lam * (1 + (Q - lam) / (Q + lam)) ≤ Q * (1 - (Q - lam) / (Q + lam)) := by
  have h1 : 0 < Q + lam := by linarith only [hl, hlQ]
  have h2 : 0 ≤ Q - lam := by linarith only [hlQ]
  have h3 : 0 < Ω := by linarith only [hΩ1]
  refine ⟨by positivity, fun o => ?_, (div_le_one h1).2 (by linarith only [hl]), le_of_eq (by field_simp; ring)⟩
  calc (Q - lam) / ((Q + lam) * Ω) * volW G lam o ≤ (Q - lam) / ((Q + lam) * Ω) * Ω :=
        mul_le_mul_of_nonneg_left (hΩ o) (by positivity)
    _ = (Q - lam) / (Q + lam) := by field_simp

/-! ## The smallest relative weight -/

/-- The smallest relative weight of the sites outside `S`, over all centres. -/
def relW (G : SimpleGraph (Fin n)) (lam : ℝ) (S : Finset (Fin n)) : ℝ :=
  ⨅ o : Fin n, defW G lam o S / volW G lam o

theorem relW_le (o : Fin n) (S : Finset (Fin n)) : relW G lam S ≤ defW G lam o S / volW G lam o :=
  ciInf_le (Finite.bddBelow_range _) o

theorem relW_nonneg (hl0 : 0 < lam) (S : Finset (Fin n)) : 0 ≤ relW G lam S :=
  Real.iInf_nonneg fun o => div_nonneg (defW_nonneg G hl0 o S) (zero_le_one.trans (one_le_volW G hl0 o))

theorem exists_isMin [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) (lam : ℝ) (S : Finset (Fin n)) :
    ∃ o, IsMin G lam o S ∧ relW G lam S = defW G lam o S / volW G lam o := by
  obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun o : Fin n => defW G lam o S / volW G lam o)
  exact ⟨o, fun o' => ho.le.trans (relW_le o' S), ho.symm⟩

theorem relW_univ [Nonempty (Fin n)] : relW G lam univ = 0 := by simp [relW, defW]

/-- An active centre has relative weight at most `1 - 1/Ω`. -/
theorem relW_le_of_nonempty (hl0 : 0 < lam) {Ω : ℝ} (hΩ : ∀ o, volW G lam o ≤ Ω) {S : Finset (Fin n)}
    (hS : S.Nonempty) : relW G lam S ≤ 1 - 1 / Ω := by
  obtain ⟨v, hv⟩ := hS
  have h1 := one_le_volW G hl0 v
  have h2 : 1 ≤ massW G lam v S := by
    have := single_le_sum (f := fun z => kWt G lam v z) (fun z _ => (kWt_pos G hl0 v z).le) hv
    simpa [massW, StrongDesign.kWt_self] using this
  have h3 := massW_add_defW G lam v S
  refine (relW_le v S).trans ?_
  have h4 : 0 < volW G lam v := by linarith only [h1]
  have h5 : defW G lam v S / volW G lam v ≤ 1 - 1 / volW G lam v := by
    rw [div_le_iff₀ h4, sub_mul, div_mul_cancel₀ _ h4.ne']
    linarith only [h2, h3]
  have h6 := one_div_le_one_div_of_le h4 (hΩ v)
  linarith only [h5, h6]

/-! ## The potential -/

/-- The potential of a set: `0` at the empty set, the smallest relative weight of the inactive sites otherwise. -/
def pot (G : SimpleGraph (Fin n)) (lam : ℝ) (D : Finset (Fin n)) : ℝ := if D = ∅ then 0 else relW G lam D

theorem pot_empty : pot G lam ∅ = 0 := by simp [pot]

theorem pot_of_ne {D : Finset (Fin n)} (hD : D ≠ ∅) : pot G lam D = relW G lam D := ite_eq_right hD

theorem pot_nonneg (hl0 : 0 < lam) (D : Finset (Fin n)) : 0 ≤ pot G lam D := by
  unfold pot
  split_ifs <;> [exact le_rfl; exact relW_nonneg hl0 _]

theorem pot_le (hl0 : 0 < lam) (o : Fin n) (D : Finset (Fin n)) :
    pot G lam D ≤ (volW G lam o)⁻¹ * defW G lam o D := by
  rw [← div_eq_inv_mul]
  unfold pot
  split_ifs
  exacts [div_nonneg (defW_nonneg G hl0 o _) (zero_le_one.trans (one_le_volW G hl0 o)), relW_le o _]

/-- A contraction for the minimising centre is a contraction of the potential. -/
theorem pot_contract (hl0 : 0 < lam) {B : List (Edge n)} {η : ℝ} {D : Finset (Fin n)} (hD : D ≠ ∅)
    (h : ∀ o, IsMin G lam o D → ex q B D (defW G lam o) ≤ η * defW G lam o D) :
    ex q B D (pot G lam) ≤ η * pot G lam D := by
  have : Nonempty (Fin n) := ⟨(nonempty_iff_ne_empty.2 hD).choose⟩
  obtain ⟨o, ho, he⟩ := exists_isMin G lam D
  have hv : 0 ≤ (volW G lam o)⁻¹ := inv_nonneg.2 (zero_le_one.trans (one_le_volW G hl0 o))
  refine (ex_mono q B D fun D' => pot_le hl0 o D').trans ?_
  rw [ex_smul, pot_of_ne hD, he, div_eq_inv_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h o ho) hv

end StrongDesign.Moving

end
