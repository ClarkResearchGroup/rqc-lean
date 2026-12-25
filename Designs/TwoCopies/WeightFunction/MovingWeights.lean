import Designs.Graphs.BfsTree
import Designs.TwoCopies.WeightFunction.WeightOneGate
import Designs.TwoCopies.VoterReduction.Coins

/-!
# Weights that move along an edge when the edge fires

`G` is a connected graph on `Fin m`. A state `D` (a set of sites) has a set `st D` of active vertices of `G`; an update
of the edge `{x, y}` makes both ends active with probability at least `p` if one of them is active, and changes no
other vertex (`Fires`). Two cases: the vertices are the sites and an update is one gate (`fires_gate`), or the
vertices are tiles and a tile is active if it is full.

For weights `u` on the vertices let `out u S` be the total weight of the vertices outside `S`. Two facts:

* One update of `{x, y}` does not increase `out` in expectation, even if weight is moved between `x` and `y` at that
  moment, as long as the ratio of the two weights before the update is between `1/Q` and `Q`, where
  `(1 - p) (Q + 1) ≤ 1` (`Fires.out_le`).
* Let `k_o(z) = λ^{-dist(o, z)}`, `λ < Q`. Let `o` be the centre with the smallest relative weight of inactive vertices.
  Start with the weights `(1 - κ) k_o` on the inactive vertices and a little more than `k_o` on the active ones, with the
  same total, and move the difference along the breadth-first tree from `o`, each tree edge at its last update. All
  weights on the way stay within a factor `1 ± κΩ` of `k_o`, so the ratio condition holds. At the end the weights are
  `k_o`.

Hence a list of updates that contains every edge of `G` multiplies the smallest relative weight of the inactive vertices
by at most `1 - κ` in expectation. No conflict has to be counted.

## Main results

* `window_le`: the contraction for a list of updates that contains every edge of `G`.
* `list_le`: no increase for an arbitrary list of updates of edges of `G`.
* `edge_le`: one gate on a random edge, `1 - κ w_min`.
* `rate_le`: the value `κ = (Q - λ)/((Q + λ) Ω)` is allowed.
* `pot_contract`: the same for the potential `pot`, the smallest relative weight over all centres.
-/

open Finset

noncomputable section

namespace StrongDesign.Moving

open StrongDesign.Coins

variable {m n q : ℕ} {G : SimpleGraph (Fin m)} {lam : ℝ} {o : Fin m}

/-- Total weight outside `S`. -/
def out (u : Fin m → ℝ) (S : Finset (Fin m)) : ℝ := ∑ z ∈ Sᶜ, u z

/-! ## One update -/

/-- The weights `a` and `b` differ only by a shift between `x` and `y`, and `a` satisfies the ratio condition there. -/
structure Shift (Q : ℝ) (a b : Fin m → ℝ) (x y : Fin m) : Prop where
  off : ∀ z, z ≠ x → z ≠ y → a z = b z
  sum : a x + a y = b x + b y
  nonneg : ∀ z, 0 ≤ b z
  left : a y ≤ Q * a x
  right : a x ≤ Q * a y

theorem Shift.symm {Q : ℝ} {a b : Fin m → ℝ} {x y : Fin m} (h : Shift Q a b x y) : Shift Q a b y x :=
  ⟨fun z h1 h2 => h.off z h2 h1, by linarith only [h.sum], h.nonneg, h.right, h.left⟩

/-- The gate list `W` is an update of the edge `{x, y}`. -/
structure Fires (q : ℕ) (st : Finset (Fin n) → Finset (Fin m)) (p : ℝ) (W : List (Edge n)) (x y : Fin m) :
    Prop where
  ne : x ≠ y
  outside : ∀ (D : Finset (Fin n)) (F F' : Finset (Fin n) → ℝ),
    (∀ D', (∀ z, z ≠ x → z ≠ y → (z ∈ st D' ↔ z ∈ st D)) → F D' ≤ F' D') → ex q W D F ≤ ex q W D F'
  stay : ∀ D, x ∈ st D → y ∈ st D → ∀ F : Finset (Fin n) → ℝ, ex q W D F = F D
  fill : ∀ D, x ∈ st D ∨ y ∈ st D → p ≤ ex q W D (fun D' => if x ∈ st D' ∧ y ∈ st D' then 1 else 0)

theorem out_split (u : Fin m → ℝ) {x y : Fin m} (hxy : x ≠ y) (S : Finset (Fin m)) :
    out u S = ∑ z ∈ (univ.erase x).erase y, (if z ∈ S then 0 else u z) + (if x ∈ S then 0 else u x) +
      (if y ∈ S then 0 else u y) := by
  have h : out u S = ∑ z, if z ∈ S then 0 else u z := by
    have h1 : out u S = ∑ z, if z ∈ Sᶜ then u z else 0 := by rw [sum_ite_mem, univ_inter]; rfl
    rw [h1]
    exact sum_congr rfl fun z _ => by by_cases hz : z ∈ S <;> simp [hz]
  rw [h, ← sum_erase_add _ _ (mem_univ x), ← sum_erase_add (univ.erase x) _ (mem_erase.2 ⟨hxy.symm, mem_univ y⟩)]
  ring

/-- One update does not increase the weight outside, even if weight is shifted between the two ends. -/
theorem Fires.out_le {st : Finset (Fin n) → Finset (Fin m)} {p Q : ℝ} {W : List (Edge n)} {x y : Fin m}
    (hf : Fires q st p W x y) (hp : p ≤ 1) (hQ : 0 ≤ Q) (hpQ : (1 - p) * (Q + 1) ≤ 1) {a b : Fin m → ℝ}
    (h : Shift Q a b x y) (D : Finset (Fin n)) : ex q W D (fun D' => out b (st D')) ≤ out a (st D) := by
  set C := ∑ z ∈ (univ.erase x).erase y, (if z ∈ st D then 0 else a z) with hC
  have hCb : ∀ D', (∀ z, z ≠ x → z ≠ y → (z ∈ st D' ↔ z ∈ st D)) →
      ∑ z ∈ (univ.erase x).erase y, (if z ∈ st D' then 0 else b z) = C := fun D' hD' => by
    refine sum_congr rfl fun z hz => ?_
    simp only [mem_erase, mem_univ, and_true] at hz
    simp only [hD' z hz.2 hz.1, h.off z hz.2 hz.1]
  have hx := h.nonneg x
  have hy := h.nonneg y
  have hs : 0 ≤ a x + a y := by rw [h.sum]; exact add_nonneg hx hy
  rw [out_split a hf.ne, ← hC]
  by_cases h2 : x ∈ st D ∧ y ∈ st D
  · rw [hf.stay D h2.1 h2.2, out_split b hf.ne, hCb D fun _ _ _ => Iff.rfl]
    simp [h2.1, h2.2]
  -- the weight after the update is at most `C + (b x + b y) (1 - 1[both ends active])`
  have key := hf.outside D (fun D' => out b (st D'))
    (fun D' => (C + (b x + b y)) + (-(b x + b y)) * (if x ∈ st D' ∧ y ∈ st D' then 1 else 0)) fun D' hD' => by
      rw [out_split b hf.ne, hCb D' hD']
      by_cases h3 : x ∈ st D' <;> by_cases h4 : y ∈ st D' <;> simp only [h3, h4, and_true, and_false, ↓reduceIte] <;>
        linarith only [hx, hy]
  rw [ex_add, ex_const, ex_smul] at key
  have h0 : 0 ≤ ex q W D (fun D' => if x ∈ st D' ∧ y ∈ st D' then (1 : ℝ) else 0) :=
    ex_nonneg _ _ _ fun D' => by split_ifs <;> norm_num
  by_cases h1 : x ∈ st D ∨ y ∈ st D
  · have h3 := mul_le_mul_of_nonneg_left (hf.fill D h1) (add_nonneg hx hy)
    have h4 : (a x + a y) * (1 - p) ≤ (if x ∈ st D then 0 else a x) + (if y ∈ st D then 0 else a y) := by
      have h1p : 0 ≤ 1 - p := by linarith only [hp]
      have aux : ∀ s t : ℝ, 0 ≤ s + t → s ≤ Q * t → (s + t) * (1 - p) ≤ t := fun s t hst hle => by
        have ht : 0 ≤ t := by
          by_contra hneg
          push Not at hneg
          nlinarith only [hst, hle, hneg, mul_nonneg hQ (by linarith only [hneg] : 0 ≤ -t)]
        have e1 : (s + t) * (1 - p) ≤ ((Q + 1) * t) * (1 - p) :=
          mul_le_mul_of_nonneg_right (by linarith only [hle]) h1p
        have e2 := mul_le_mul_of_nonneg_right hpQ ht
        linarith only [e1, e2]
      by_cases hxD : x ∈ st D
      · have hyD : y ∉ st D := fun h' => h2 ⟨hxD, h'⟩
        simpa only [hxD, hyD, ↓reduceIte, zero_add] using aux (a x) (a y) hs h.right
      · simpa only [hxD, h1.resolve_left hxD, ↓reduceIte, add_zero, add_comm (a y)] using
          aux (a y) (a x) (by linarith only [hs]) h.left
    rw [h.sum] at h4
    linarith only [key, h3, h4]
  · rw [not_or] at h1
    simp only [h1.1, h1.2, ↓reduceIte]
    have := mul_nonneg (add_nonneg hx hy) h0
    linarith only [key, this, h.sum]

/-- One gate is an update of its edge, with the sites as vertices. -/
theorem fires_gate (e : Edge n) : Fires q (fun D => D) (coefP q) [e] e.1.1 e.1.2 where
  ne := e.2
  outside D F F' h := by
    have hmem : ∀ β, F (step D e β) ≤ F' (step D e β) := fun β =>
      h _ fun z h1 h2 => mem_step_iff β (Or.inr ⟨h1, h2⟩)
    simp only [ex_cons, ex_nil]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmem _) (coefP_nonneg q))
      (mul_le_mul_of_nonneg_left (hmem _) (one_sub_coefP_nonneg q))
  stay D h1 h2 F := by
    have hc : ¬ IsConflict D e := by simp [IsConflict, h1, h2]
    simp only [ex_cons, ex_nil, step_of_not_conflict hc]
    ring
  fill D h := by
    have h1 := one_sub_coefP_nonneg q
    simp only [ex_cons, ex_nil]
    have ht : e.1.1 ∈ step D e true ∧ e.1.2 ∈ step D e true := by
      by_cases hc : IsConflict D e
      · rw [step_true hc]; simp
      · rw [step_of_not_conflict hc]
        unfold IsConflict at hc
        tauto
    rw [ite_eq_left ht, mul_one]
    refine le_add_of_nonneg_right (mul_nonneg h1 ?_)
    split_ifs <;> norm_num

theorem one_sub_coefP_mul (q : ℕ) : (1 - coefP q) * ((q : ℝ) ^ 2 + 1) ≤ 1 := by
  have : ((q : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  unfold coefP
  rw [sub_mul, div_mul_cancel₀ _ this]
  linarith only

/-! ## Sums over the descendants in the breadth-first tree -/

instance (t z : Fin m) : Decidable (BfsDesc G o t z) := by unfold BfsDesc; infer_instance

/-- The children of `x` in the breadth-first tree from `o`. -/
def ch (G : SimpleGraph (Fin m)) (o x : Fin m) : Finset (Fin m) := univ.filter fun c => c ≠ o ∧ bfsPar G o c = x

/-- Sum of `r` over the descendants of `x`, with `x` itself. -/
def amt (G : SimpleGraph (Fin m)) (o : Fin m) (r : Fin m → ℝ) (x : Fin m) : ℝ :=
  ∑ z ∈ univ.filter (BfsDesc G o x), r z

theorem mem_ch {x c : Fin m} : c ∈ ch G o x ↔ c ≠ o ∧ bfsPar G o c = x := by simp [ch]

theorem amt_eq (hG : G.Connected) (r : Fin m → ℝ) (x : Fin m) :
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
  have hdisj : (ch G o x : Set (Fin m)).PairwiseDisjoint fun c => univ.filter (BfsDesc G o c) := by
    intro c hc c' hc' hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    have h1 := (mem_filter.1 hz).2.2
    have h2 := (mem_filter.1 hz').2.2
    rw [← hd c hc] at h1
    rw [← hd c' hc'] at h2
    exact h1.symm.trans h2
  unfold amt
  rw [hset, sum_insert hnot, sum_biUnion hdisj]

theorem amt_root (hG : G.Connected) (r : Fin m → ℝ) : amt G o r o = ∑ z, r z := by
  unfold amt
  rw [filter_true_of_mem fun z _ => ?_]
  exact ⟨by simp, by simpa using iter_dist hG z⟩

theorem amt_nonneg {r : Fin m → ℝ} (h : ∀ z, 0 ≤ r z) (x : Fin m) : 0 ≤ amt G o r x := sum_nonneg fun z _ => h z

theorem amt_sub (g h : Fin m → ℝ) (x : Fin m) : amt G o (fun z => g z - h z) x = amt G o g x - amt G o h x :=
  sum_sub_distrib _ _

/-! ## The weights on the way -/

/-- The weights `w`, after the amount `amt r c` has been moved from `c` to its parent for every `c ∈ P`. -/
def mid (G : SimpleGraph (Fin m)) (o : Fin m) (w r : Fin m → ℝ) (P : Finset (Fin m)) (x : Fin m) : ℝ :=
  w x - (if x ∈ P then amt G o r x else 0) + ∑ c ∈ ch G o x, if c ∈ P then amt G o r c else 0

variable {w r : Fin m → ℝ}

theorem mid_empty (x : Fin m) : mid G o w r ∅ x = w x := by simp [mid]

/-- All amounts moved: the weights are `w - r`. -/
theorem mid_all (hG : G.Connected) (hr : ∑ z, r z = 0) {P : Finset (Fin m)} (hP : ∀ y, y ≠ o → y ∈ P) (x : Fin m) :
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

theorem mid_insert {P : Finset (Fin m)} {y : Fin m} (hy : y ∉ P) (hyo : y ≠ o) (x : Fin m) :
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
theorem abs_mid_sub_le (hG : G.Connected) {g h b : Fin m → ℝ} (hg0 : ∀ z, 0 ≤ g z) (hh0 : ∀ z, 0 ≤ h z)
    (hg : ∀ y, amt G o g y ≤ b y) (hh : ∀ y, amt G o h y ≤ b y) (P : Finset (Fin m)) (x : Fin m) :
    |mid G o w (fun z => g z - h z) P x - w x| ≤ b x := by
  have key : ∀ f : Fin m → ℝ, (∀ z, 0 ≤ f z) → 0 ≤ (∑ c ∈ ch G o x, if c ∈ P then amt G o f c else 0) ∧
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
theorem ratio_le {a : Fin m → ℝ} {Q β : ℝ} (hβ0 : 0 ≤ β) (hQ : 0 ≤ Q) (hβ : lam * (1 + β) ≤ Q * (1 - β))
    (ha : ∀ x, |a x - w x| ≤ β * w x) {x y : Fin m} (hy : 0 ≤ w y) (hxy : w x ≤ lam * w y) : a x ≤ Q * a y := by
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
    (hβ : lam * (1 + β) ≤ Q * (1 - β)) {a b : Fin m → ℝ} (ha : ∀ x, |a x - kWt G lam o x| ≤ β * kWt G lam o x)
    (hb : ∀ x, |b x - kWt G lam o x| ≤ β * kWt G lam o x) {x y : Fin m} (hxy : G.Adj x y)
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
theorem treeEdge_inj (hG : G.Connected) {c c' : Fin m} (hc : c ≠ o) (hc' : c' ≠ o)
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
    (hβ : lam * (1 + β) ≤ Q * (1 - β)) {a b : Fin m → ℝ} (ha : ∀ x, |a x - kWt G lam o x| ≤ β * kWt G lam o x)
    (hb : ∀ x, |b x - kWt G lam o x| ≤ β * kWt G lam o x) {c : Fin m} (hc : c ≠ o) {f : ℝ}
    (hab : ∀ x, a x = b x - (if x = c then f else 0) + (if x = bfsPar G o c then f else 0)) {x y : Fin m}
    (hxy : s(x, y) = s(bfsPar G o c, c)) : Shift Q a b x y := by
  have hne := bfsPar_ne hG hc
  have main : Shift Q a b (bfsPar G o c) c :=
    shift_of_close hG hl hβ0 hβ1 hQ hβ ha hb (bfsPar_adj hG hc)
      (fun z h1 h2 => by simp [hab z, h1, h2])
      (by rw [hab, hab]; simp [hne, hne.symm])
  rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [main, main.symm]

/-! ## A list of updates -/

section Lists

variable {γ : Type*} {st : Finset (Fin n) → Finset (Fin m)} {p Q β : ℝ} {W : γ → List (Edge n)} {x y : γ → Fin m}

open Classical in
/-- The vertices whose tree edge occurs in `l`. -/
def below (G : SimpleGraph (Fin m)) (o : Fin m) (x y : γ → Fin m) (l : List γ) : Finset (Fin m) :=
  univ.filter fun c => c ≠ o ∧ ∃ g ∈ l, s(x g, y g) = s(bfsPar G o c, c)

theorem mem_below {l : List γ} {c : Fin m} :
    c ∈ below G o x y l ↔ c ≠ o ∧ ∃ g ∈ l, s(x g, y g) = s(bfsPar G o c, c) := by simp [below]

/-- The induction over the list, first update removed: each amount moves at the last update of its tree edge. -/
theorem flow_le (hG : G.Connected) (hl : 1 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hQ : 0 ≤ Q)
    (hβ : lam * (1 + β) ≤ Q * (1 - β)) (hp : p ≤ 1) (hpQ : (1 - p) * (Q + 1) ≤ 1)
    (hclose : ∀ P z, |mid G o (kWt G lam o) r P z - kWt G lam o z| ≤ β * kWt G lam o z) (l : List γ)
    (hlf : ∀ g ∈ l, Fires q st p (W g) (x g) (y g)) (hla : ∀ g ∈ l, G.Adj (x g) (y g)) (D : Finset (Fin n)) :
    ex q (l.flatMap W) D (fun D' => defW G lam o (st D')) ≤
      out (mid G o (kWt G lam o) r (below G o x y l)) (st D) := by
  induction l generalizing D with
  | nil =>
    have h0 : below G o x y ([] : List γ) = ∅ := by ext c; simp [mem_below]
    rw [List.flatMap_nil, ex_nil, h0]
    exact le_of_eq (sum_congr rfl fun z _ => (mid_empty z).symm)
  | cons g l ih =>
    rw [List.flatMap_cons, ex_append]
    refine (ex_mono q _ D fun E => ih (fun g' h => hlf g' (List.mem_cons_of_mem _ h))
      (fun g' h => hla g' (List.mem_cons_of_mem _ h)) E).trans ?_
    refine (hlf g (by simp)).out_le hp hQ hpQ ?_ D
    by_cases hc : ∃ c, c ≠ o ∧ c ∉ below G o x y l ∧ s(x g, y g) = s(bfsPar G o c, c)
    · obtain ⟨c, hco, hcl, hcg⟩ := hc
      have h1 : below G o x y (g :: l) = insert c (below G o x y l) := by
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
    · have h1 : below G o x y (g :: l) = below G o x y l := by
        ext c
        by_cases hcl : c ∈ below G o x y l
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

/-- Updates of edges of `G` do not increase the weight of the inactive vertices. -/
theorem list_le (hG : G.Connected) (hl : 1 ≤ lam) (hlQ : lam ≤ Q) (hp : p ≤ 1) (hpQ : (1 - p) * (Q + 1) ≤ 1)
    (l : List γ) (hlf : ∀ g ∈ l, Fires q st p (W g) (x g) (y g)) (hla : ∀ g ∈ l, G.Adj (x g) (y g))
    (D : Finset (Fin n)) : ex q (l.flatMap W) D (fun D' => defW G lam o (st D')) ≤ defW G lam o (st D) := by
  have hmid : ∀ P z, mid G o (kWt G lam o) (fun _ => 0) P z = kWt G lam o z := fun P z => by simp [mid, amt]
  refine (flow_le (β := 0) (r := fun _ => 0) hG hl le_rfl zero_le_one (by linarith only [hl, hlQ])
    (by linarith only [hlQ]) hp hpQ (fun P z => by simp [hmid]) l hlf hla D).trans_eq ?_
  exact sum_congr rfl fun z _ => hmid _ z

end Lists

/-! ## The starting weights -/

/-- `o` has the smallest relative weight of the vertices outside `S`. -/
def IsMin (G : SimpleGraph (Fin m)) (lam : ℝ) (o : Fin m) (S : Finset (Fin m)) : Prop :=
  ∀ o', defW G lam o S / volW G lam o ≤ defW G lam o' S / volW G lam o'

/-- The amounts to move: with these `k_o - r` is `(1 - κ) k_o` outside `S`, the total is unchanged, and all weights on
the way are close to `k_o`. -/
theorem exists_start (hG : G.Connected) (hl : 1 ≤ lam) {κ β : ℝ} (hκ : 0 ≤ κ) (hκβ : ∀ o, κ * volW G lam o ≤ β)
    {S : Finset (Fin m)} (hS : S.Nonempty) (hmin : IsMin G lam o S) :
    ∃ r : Fin m → ℝ, ∑ z, r z = 0 ∧ (∀ z ∉ S, r z = κ * kWt G lam o z) ∧
      ∀ P z, |mid G o (kWt G lam o) r P z - kWt G lam o z| ≤ β * kWt G lam o z := by
  have hl0 : 0 < lam := by linarith only [hl]
  have hk := fun o z => (kWt_pos G hl0 o z).le
  set Z := defW G lam o S with hZ
  set A := massW G lam o S with hA
  have hZ0 : 0 ≤ Z := defW_nonneg G hl0 o S
  have hA0 : 0 < A := sum_pos (fun z _ => kWt_pos G hl0 o z) hS
  have hAZ : A + Z = volW G lam o := massW_add_defW G lam o S
  set g : Fin m → ℝ := fun z => if z ∈ S then 0 else κ * kWt G lam o z with hgdef
  set h : Fin m → ℝ := fun z => if z ∈ S then κ * (Z / A) * kWt G lam o z else 0 with hhdef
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

theorem out_start {κ : ℝ} {S : Finset (Fin m)} (hr : ∀ z ∉ S, r z = κ * kWt G lam o z) (t : ℝ) :
    out (fun z => kWt G lam o z - t * r z) S = (1 - t * κ) * defW G lam o S := by
  rw [out, defW, mul_sum]
  exact sum_congr rfl fun z hz => by rw [hr z (mem_compl.1 hz)]; ring

/-! ## The contraction -/

/-- **One window.** If `l` contains every edge of `G`, the weight of the inactive vertices for the minimising centre is
multiplied by at most `1 - κ`. -/
theorem window_le {γ : Type*} {st : Finset (Fin n) → Finset (Fin m)} {p Q κ β : ℝ} {W : γ → List (Edge n)}
    {x y : γ → Fin m} (hG : G.Connected) (hl : 1 ≤ lam) (hQ : 0 ≤ Q) (hκ : 0 ≤ κ)
    (hκβ : ∀ o, κ * volW G lam o ≤ β) (hβ1 : β ≤ 1) (hβ : lam * (1 + β) ≤ Q * (1 - β)) (hp : p ≤ 1)
    (hpQ : (1 - p) * (Q + 1) ≤ 1) (l : List γ) (hlf : ∀ g ∈ l, Fires q st p (W g) (x g) (y g))
    (hla : ∀ g ∈ l, G.Adj (x g) (y g)) (hcov : ∀ i j, G.Adj i j → ∃ g ∈ l, s(x g, y g) = s(i, j))
    {D : Finset (Fin n)} (hD : (st D).Nonempty) (hmin : IsMin G lam o (st D)) :
    ex q (l.flatMap W) D (fun D' => defW G lam o (st D')) ≤ (1 - κ) * defW G lam o (st D) := by
  have hβ0 : 0 ≤ β := (mul_nonneg hκ (zero_le_one.trans (one_le_volW G (by linarith only [hl]) o))).trans (hκβ o)
  obtain ⟨r, hr0, hr, hclose⟩ := exists_start hG hl hκ hκβ hD hmin
  refine (flow_le hG hl hβ0 hβ1 hQ hβ hp hpQ hclose l hlf hla D).trans_eq ?_
  have h := out_start hr 1
  rw [one_mul] at h
  rw [← h]
  refine sum_congr rfl fun z _ => ?_
  rw [mid_all hG hr0 (fun c hc => mem_below.2 ⟨hc, hcov _ _ (bfsPar_adj hG hc)⟩) z]
  simp only [one_mul]

/-- **One gate on a random edge.** The weight of the inactive sites for the minimising centre is multiplied by at most
`1 - w_min κ` in expectation. -/
theorem edge_le {G : SimpleGraph (Fin n)} {o : Fin n} {pr : Edge n → ℝ} {κ β wmin : ℝ} (hG : G.Connected)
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
    refine (fires_gate (q := q) e).out_le (Q := (q : ℝ) ^ 2) (coefP_le_one q) (by positivity) (one_sub_coefP_mul q)
      (a := a e) (b := k) ?_ V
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

/-- The smallest relative weight of the vertices outside `S`, over all centres. -/
def relW (G : SimpleGraph (Fin m)) (lam : ℝ) (S : Finset (Fin m)) : ℝ :=
  ⨅ o : Fin m, defW G lam o S / volW G lam o

theorem relW_le (o : Fin m) (S : Finset (Fin m)) : relW G lam S ≤ defW G lam o S / volW G lam o :=
  ciInf_le (Finite.bddBelow_range _) o

theorem relW_nonneg (hl0 : 0 < lam) (S : Finset (Fin m)) : 0 ≤ relW G lam S :=
  Real.iInf_nonneg fun o => div_nonneg (defW_nonneg G hl0 o S) (zero_le_one.trans (one_le_volW G hl0 o))

theorem exists_isMin [Nonempty (Fin m)] (G : SimpleGraph (Fin m)) (lam : ℝ) (S : Finset (Fin m)) :
    ∃ o, IsMin G lam o S ∧ relW G lam S = defW G lam o S / volW G lam o := by
  obtain ⟨o, ho⟩ := exists_eq_ciInf_of_finite (f := fun o : Fin m => defW G lam o S / volW G lam o)
  exact ⟨o, fun o' => ho.le.trans (relW_le o' S), ho.symm⟩

theorem relW_univ [Nonempty (Fin m)] : relW G lam univ = 0 := by simp [relW, defW]

/-- An active centre has relative weight at most `1 - 1/Ω`. -/
theorem relW_le_of_nonempty (hl0 : 0 < lam) {Ω : ℝ} (hΩ : ∀ o, volW G lam o ≤ Ω) {S : Finset (Fin m)}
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

/-- The potential of a state: `0` at the empty set, the smallest relative weight of the inactive vertices otherwise. -/
def pot (G : SimpleGraph (Fin m)) (lam : ℝ) (st : Finset (Fin n) → Finset (Fin m)) (D : Finset (Fin n)) : ℝ :=
  if D = ∅ then 0 else relW G lam (st D)

variable {st : Finset (Fin n) → Finset (Fin m)}

theorem pot_empty : pot G lam st ∅ = 0 := by simp [pot]

theorem pot_of_ne {D : Finset (Fin n)} (hD : D ≠ ∅) : pot G lam st D = relW G lam (st D) := ite_eq_right hD

theorem pot_nonneg (hl0 : 0 < lam) (D : Finset (Fin n)) : 0 ≤ pot G lam st D := by
  unfold pot
  split_ifs <;> [exact le_rfl; exact relW_nonneg hl0 _]

theorem pot_le (hl0 : 0 < lam) (o : Fin m) (D : Finset (Fin n)) :
    pot G lam st D ≤ (volW G lam o)⁻¹ * defW G lam o (st D) := by
  rw [← div_eq_inv_mul]
  unfold pot
  split_ifs
  exacts [div_nonneg (defW_nonneg G hl0 o _) (zero_le_one.trans (one_le_volW G hl0 o)), relW_le o _]

/-- A contraction for the minimising centre is a contraction of the potential. -/
theorem pot_contract [Nonempty (Fin m)] (hl0 : 0 < lam) {B : List (Edge n)} {η : ℝ} {D : Finset (Fin n)}
    (hD : D ≠ ∅) (h : ∀ o, IsMin G lam o (st D) →
      ex q B D (fun D' => defW G lam o (st D')) ≤ η * defW G lam o (st D)) :
    ex q B D (pot G lam st) ≤ η * pot G lam st D := by
  obtain ⟨o, ho, he⟩ := exists_isMin G lam (st D)
  have hv : 0 ≤ (volW G lam o)⁻¹ := inv_nonneg.2 (zero_le_one.trans (one_le_volW G hl0 o))
  refine (ex_mono q B D fun D' => pot_le hl0 o D').trans ?_
  rw [ex_smul, pot_of_ne hD, he, div_eq_inv_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h o ho) hv

end StrongDesign.Moving

end
