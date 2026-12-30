import Designs.Strong.Additive.HigherMoments.Matchings.OneLayer
import Designs.Strong.Relative.Matchings.PairLayer
import Misc.Designs.Sharpenings.MatchingStrongRelative.GateGain

/-!
# One layer on operators with few excited sites

Let `X` be a combination of strings with at most `J` excited sites that are excited in every copy. With probability at
least `1 - J² / (n - 1)` the excited sites of a given string are in different pairs of the matching. Then each of them
contributes the factor of `GateGain`.

## Main results

* `hsN_layT_separated_le`: the bound for one matching, if no pair of it has two excited sites.
* `card_not_separated_le`: the probability that some pair of the matching has two excited sites.
* **`hsRe_matchMean_le_of_covers`**: `⟨X, M X⟩ ≤ (√(θ^j) + J / √(n - 1))² ‖X‖²` for even `n`, if `2 m i ≤ θ ^ i`.

## Proof of the first bound

Split `X` by the set `S` of the copies that are excited on the pair `e`. The averaged gate on `e` keeps the parts
orthogonal, and it multiplies the squared norm of the part `S` by at most `2 m |S| ≤ θ ^ |S|`. So it is at most as large as
the diagonal operator with the entries `√(θ ^ |S|)`. This operator commutes with the averaged gates on the other pairs,
because they do not change the labels on `e`. By induction over the pairs the layer is at most as large as the diagonal
operator with the entries `√(θ ^ ∑ |S|)`, and `∑ |S| ≥ j`, because the sets `S` cover all copies.
-/

open Matrix

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

open StrongDesign hiding Experiment
open PermSpaces (layT matchMean edgeT)
open Rqc (hsRe)

variable {n q j : ℕ} [NeZero q]

/-- No pair of the matching of `σ` has two excited sites. -/
def Separated (σ : Equiv.Perm (Fin n)) (s : Fin j → PString n q) : Prop :=
  ∀ e ∈ matchLayer σ, copySupp s e.1.1 = ∅ ∨ copySupp s e.1.2 = ∅

/-! ## The copies that are excited on a pair -/

/-- The copies in which `s` is not the identity on the pair `e`. -/
def pat (e : Edge n) (s : Fin j → PString n q) : Finset (Fin j) :=
  Finset.univ.filter fun c => ¬ (s c e.1.1 = 0 ∧ s c e.1.2 = 0)

theorem mem_pat {e : Edge n} {s : Fin j → PString n q} {c : Fin j} :
    c ∈ pat e s ↔ ¬ (s c e.1.1 = 0 ∧ s c e.1.2 = 0) := by
  rw [pat, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ c, h⟩⟩

theorem copySupp_eq_empty {s : Fin j → PString n q} {x : Fin n} (h : x ∉ excited s) : copySupp s x = ∅ :=
  Finset.eq_empty_of_forall_notMem fun c hc => h (mem_excited.2 ⟨c, mem_copySupp.1 hc⟩)

theorem eq_zero_of_copySupp {s : Fin j → PString n q} {x : Fin n} (h : copySupp s x = ∅) (c : Fin j) : s c x = 0 := by
  by_contra h'
  have h1 : c ∈ copySupp s x := mem_copySupp.2 h'
  rw [h] at h1
  exact Finset.notMem_empty c h1

theorem pat_of_fst {e : Edge n} {s : Fin j → PString n q} (h : copySupp s e.1.1 = ∅) :
    pat e s = copySupp s e.1.2 := by
  ext c
  rw [mem_pat, mem_copySupp]
  exact ⟨fun h1 h2 => h1 ⟨eq_zero_of_copySupp h c, h2⟩, fun h1 h2 => h1 h2.2⟩

theorem pat_of_snd {e : Edge n} {s : Fin j → PString n q} (h : copySupp s e.1.2 = ∅) :
    pat e s = copySupp s e.1.1 := by
  ext c
  rw [mem_pat, mem_copySupp]
  exact ⟨fun h1 h2 => h1 ⟨h2, eq_zero_of_copySupp h c⟩, fun h1 h2 => h1 h2.1⟩

/-- The gate on `e` keeps these copies. -/
theorem SameOff.pat_eq {e : Edge n} {s t : Fin j → PString n q} (h : SameOff e s t) : pat e s = pat e t := by
  ext c
  rw [mem_pat, mem_pat]
  exact not_congr (h c).2

/-- A gate on another pair keeps the labels on `e`. -/
theorem SameOff.labels_eq {e f : Edge n} (hef : ¬ Touches e f) {s t : Fin j → PString n q} (h : SameOff f s t)
    (c : Fin j) : s c e.1.1 = t c e.1.1 ∧ s c e.1.2 = t c e.1.2 := by
  have h1 : e.1.1 ≠ f.1.1 := fun h' => hef (Or.inl h')
  have h2 : e.1.1 ≠ f.1.2 := fun h' => hef (Or.inr (Or.inl h'))
  have h3 : e.1.2 ≠ f.1.1 := fun h' => hef (Or.inr (Or.inr (Or.inl h')))
  have h4 : e.1.2 ≠ f.1.2 := fun h' => hef (Or.inr (Or.inr (Or.inr h')))
  exact ⟨(h c).1 _ h1 h2, (h c).1 _ h3 h4⟩

theorem SameOff.pat_eq_of_not_touches {e f : Edge n} (hef : ¬ Touches e f) {s t : Fin j → PString n q}
    (h : SameOff f s t) : pat e s = pat e t := by
  ext c
  rw [mem_pat, mem_pat, (h.labels_eq hef c).1, (h.labels_eq hef c).2]

theorem SameOff.copySupp_eq {e f : Edge n} (hef : ¬ Touches e f) {s t : Fin j → PString n q}
    (h : SameOff f s t) : copySupp s e.1.1 = copySupp t e.1.1 ∧ copySupp s e.1.2 = copySupp t e.1.2 := by
  constructor
  · ext c
    rw [mem_copySupp, mem_copySupp, (h.labels_eq hef c).1]
  · ext c
    rw [mem_copySupp, mem_copySupp, (h.labels_eq hef c).2]

/-! ## One gate -/

theorem dim_one_le (q : ℕ) [NeZero q] : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)

/-- The indicator function of the strings that are excited on `e` exactly in the copies of `S`. -/
def partInd (e : Edge n) (S : Finset (Fin j)) (s : Fin j → PString n q) : ℝ := if pat e s = S then 1 else 0

theorem partInd_self (e : Edge n) (s : Fin j → PString n q) : partInd e (pat e s) s = 1 := ite_eq_left rfl

theorem partInd_ne {e : Edge n} {S : Finset (Fin j)} {s : Fin j → PString n q} (h : pat e s ≠ S) :
    partInd e S s = 0 := ite_eq_right h

theorem partInd_congr {e : Edge n} (S : Finset (Fin j)) {s t : Fin j → PString n q} (h : SameOff e s t) :
    partInd e S s = partInd e S t := by
  unfold partInd
  rw [h.pat_eq]

/-- The parts are orthogonal. -/
theorem hsN_eq_sum_parts (e : Edge n) (Y : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN Y = ∑ S : Finset (Fin j), hsN (diagOp (partInd e S) Y) := by
  rw [Finset.sum_congr rfl fun S _ => hsN_diagOp (partInd e S) Y, ← Finset.mul_sum, Finset.sum_comm,
    hsN_eq_sum_coef (dim_one_le q) Y]
  refine congrArg (fun r : ℝ => (q : ℝ) ^ (n * j) * r) (Finset.sum_congr rfl fun s _ => ?_)
  have h : ∑ S : Finset (Fin j), partInd e S s ^ 2 * ‖coef Y s‖ ^ 2 = partInd e (pat e s) s ^ 2 * ‖coef Y s‖ ^ 2 :=
    Finset.sum_eq_single (pat e s)
      (fun S _ hS => by rw [partInd_ne (Ne.symm hS), zero_pow two_ne_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [h, partInd_self, one_pow, one_mul]

theorem norm_coef_diagOp_sqrt {θ : ℝ} (hθ0 : 0 < θ) (w : (Fin j → PString n q) → ℕ)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) (s : Fin j → PString n q) :
    ‖coef (diagOp (fun s => √(θ ^ w s)) X) s‖ ^ 2 = θ ^ w s * ‖coef X s‖ ^ 2 := by
  have h : coef (diagOp (fun s => √(θ ^ w s)) X) s = ((√(θ ^ w s) : ℝ) : ℂ) * coef X s := coef_diagOp _ X s
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (pow_pos hθ0 _).le]

theorem hsN_diagOp_sqrt {θ : ℝ} (hθ0 : 0 < θ) (w : (Fin j → PString n q) → ℕ)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN (diagOp (fun s => √(θ ^ w s)) X) = (q : ℝ) ^ (n * j) * ∑ s, θ ^ w s * ‖coef X s‖ ^ 2 := by
  rw [hsN_eq_sum_coef (dim_one_le q)]
  exact congrArg (fun r : ℝ => (q : ℝ) ^ (n * j) * r)
    (Finset.sum_congr rfl fun s _ => norm_coef_diagOp_sqrt hθ0 w X s)

omit [NeZero q] in
theorem hsN_edgeT_le (e : Edge n) (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) :
    hsN (edgeT q j e X) ≤ hsN X :=
  (Rqc.hsRe_proj_self (isHSProjection_edgeT e) X).trans_le (Rqc.hsRe_proj_le (isHSProjection_edgeT e) X)

/-- **One gate** on strings with at most one excited site on its pair. -/
theorem hsN_edgeT_le_diagOp {m : ℕ → ℝ} (hm : GateGain n q j m) {θ : ℝ} (hθ0 : 0 < θ)
    (hmθ : ∀ i, 1 ≤ i → i ≤ j → 2 * m i ≤ θ ^ i) (e : Edge n) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : ∀ s, coef X s ≠ 0 → copySupp s e.1.1 = ∅ ∨ copySupp s e.1.2 = ∅) :
    hsN (edgeT q j e X) ≤ hsN (diagOp (fun s => √(θ ^ (pat e s).card)) X) := by
  have h1 : ∀ S : Finset (Fin j), hsN (diagOp (partInd e S) (edgeT q j e X)) ≤
      θ ^ S.card * hsN (diagOp (partInd e S) X) := fun S => by
    have h0 : edgeT q j e (diagOp (partInd e S) X) = diagOp (partInd e S) (edgeT q j e X) :=
      edgeT_diagOp (fun s t h => partInd_congr S h) X
    rw [← h0]
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h2 : θ ^ S.card = 1 := by rw [hS, Finset.card_empty, pow_zero]
      rw [h2, one_mul]
      exact hsN_edgeT_le e _
    · have hsup : ∀ s, coef (diagOp (partInd e S) X) s ≠ 0 →
          (copySupp s e.1.1 = S ∧ copySupp s e.1.2 = ∅) ∨ (copySupp s e.1.1 = ∅ ∧ copySupp s e.1.2 = S) := by
        intro s hs
        rw [coef_diagOp] at hs
        have hp : pat e s = S := by
          by_contra hp
          refine left_ne_zero_of_mul hs ?_
          rw [partInd_ne hp, Complex.ofReal_zero]
        rcases hX s (right_ne_zero_of_mul hs) with h | h
        · exact Or.inr ⟨h, (pat_of_fst h).symm.trans hp⟩
        · exact Or.inl ⟨(pat_of_snd h).symm.trans hp, h⟩
      have h2 : hsN (edgeT q j e (diagOp (partInd e S) X)) ≤ 2 * m S.card * hsN (diagOp (partInd e S) X) :=
        hm e S (diagOp (partInd e S) X) hS hsup
      have hcard : S.card ≤ j := (Finset.card_le_univ S).trans_eq (Fintype.card_fin j)
      have h3 := hmθ S.card (Finset.card_pos.2 hS) hcard
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (hsN_nonneg _))
  have h2 : ∀ S : Finset (Fin j), θ ^ S.card * hsN (diagOp (partInd e S) X) =
      hsN (diagOp (partInd e S) (diagOp (fun s => √(θ ^ (pat e s).card)) X)) := fun S => by
    have h3 : ∑ s, partInd e S s ^ 2 * ‖coef (diagOp (fun s => √(θ ^ (pat e s).card)) X) s‖ ^ 2 =
        θ ^ S.card * ∑ s, partInd e S s ^ 2 * ‖coef X s‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [norm_coef_diagOp_sqrt hθ0 (fun s => (pat e s).card) X s]
      by_cases hp : pat e s = S
      · rw [hp]
        ring
      · rw [partInd_ne hp]
        ring
    rw [hsN_diagOp (partInd e S) X, hsN_diagOp (partInd e S) (diagOp (fun s => √(θ ^ (pat e s).card)) X), h3]
    ring
  calc hsN (edgeT q j e X) = ∑ S : Finset (Fin j), hsN (diagOp (partInd e S) (edgeT q j e X)) := hsN_eq_sum_parts e _
    _ ≤ ∑ S : Finset (Fin j), θ ^ S.card * hsN (diagOp (partInd e S) X) := Finset.sum_le_sum fun S _ => h1 S
    _ = ∑ S : Finset (Fin j), hsN (diagOp (partInd e S) (diagOp (fun s => √(θ ^ (pat e s).card)) X)) :=
        Finset.sum_congr rfl fun S _ => h2 S
    _ = _ := (hsN_eq_sum_parts e _).symm

/-! ## A list of disjoint gates -/

/-- The sum over the pairs of the numbers of excited copies. -/
def wt (l : List (Edge n)) (s : Fin j → PString n q) : ℕ := (l.map fun e => (pat e s).card).sum

theorem wt_nil (s : Fin j → PString n q) : wt ([] : List (Edge n)) s = 0 := by
  simp only [wt, List.map_nil, List.sum_nil]

theorem wt_cons (e : Edge n) (l : List (Edge n)) (s : Fin j → PString n q) :
    wt (e :: l) s = (pat e s).card + wt l s := by
  simp only [wt, List.map_cons, List.sum_cons]

theorem card_le_wt (s : Fin j → PString n q) (l : List (Edge n)) :
    ∀ T : Finset (Fin j), (∀ c ∈ T, ∃ e ∈ l, c ∈ pat e s) → T.card ≤ wt l s := by
  induction l with
  | nil =>
    intro T hT
    have h : T = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
      obtain ⟨e, he, _⟩ := hT c hc
      exact absurd he List.not_mem_nil
    rw [h, Finset.card_empty]
    exact Nat.zero_le _
  | cons e l ih =>
    intro T hT
    have h1 := ih (T.filter fun c => c ∉ pat e s) fun c hc => by
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      obtain ⟨f, hf, hcf⟩ := hT c hc1
      rcases List.mem_cons.1 hf with h | h
      · rw [h] at hcf
        exact absurd hcf hc2
      · exact ⟨f, h, hcf⟩
    have h2 : T ⊆ pat e s ∪ T.filter fun c => c ∉ pat e s := fun c hc => by
      by_cases h : c ∈ pat e s
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, h⟩)
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    rw [wt_cons]
    exact h3.trans (Nat.add_le_add_left h1 _)

theorem listComp_diagOp {f : (Fin j → PString n q) → ℝ} (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ)
    (l : List (Edge n)) (hf : ∀ e ∈ l, ∀ s t, SameOff e s t → f s = f t) :
    Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) (diagOp f X) =
      diagOp f (Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [listComp_symT_cons, listComp_symT_cons, ih fun g hg => hf g (List.mem_cons_of_mem e hg)]
    exact edgeT_diagOp (hf e List.mem_cons_self) _

theorem hsN_listComp_le {m : ℕ → ℝ} (hm : GateGain n q j m) {θ : ℝ} (hθ0 : 0 < θ)
    (hmθ : ∀ i, 1 ≤ i → i ≤ j → 2 * m i ≤ θ ^ i) (l : List (Edge n)) :
    (l.Pairwise fun e f => ¬ Touches e f) → ∀ X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ,
      (∀ s, coef X s ≠ 0 → ∀ e ∈ l, copySupp s e.1.1 = ∅ ∨ copySupp s e.1.2 = ∅) →
        hsN (Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X) ≤ hsN (diagOp (fun s => √(θ ^ wt l s)) X) := by
  induction l with
  | nil =>
    intro _ X _
    show hsN X ≤ _
    rw [hsN_diagOp_sqrt hθ0 (wt []) X, hsN_eq_sum_coef (dim_one_le q) X]
    refine le_of_eq (congrArg (fun r : ℝ => (q : ℝ) ^ (n * j) * r) (Finset.sum_congr rfl fun s _ => ?_))
    rw [wt_nil, pow_zero, one_mul]
  | cons e l ih =>
    intro hl X hX
    obtain ⟨hl1, hl2⟩ := List.pairwise_cons.1 hl
    rw [listComp_symT_cons]
    have h0 : ∀ s, coef (Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X) s ≠ 0 →
        copySupp s e.1.1 = ∅ ∨ copySupp s e.1.2 = ∅ :=
      of_coef_listComp_ne_zero (P := fun s => copySupp s e.1.1 = ∅ ∨ copySupp s e.1.2 = ∅)
        (fun s hs => hX s hs e List.mem_cons_self) l fun f hf s t hs hst => by
          have h := hst.copySupp_eq (hl1 f hf)
          show copySupp t e.1.1 = ∅ ∨ copySupp t e.1.2 = ∅
          rw [← h.1, ← h.2]
          exact hs
    have h1 := hsN_edgeT_le_diagOp hm hθ0 hmθ e h0
    have h2 : Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) (diagOp (fun s => √(θ ^ (pat e s).card)) X) =
        diagOp (fun s => √(θ ^ (pat e s).card)) (Rqc.listComp (PermSpaces.symT q j) (l.map edgeSym) X) :=
      listComp_diagOp X l fun f hf s t hst => by
        show √(θ ^ (pat e s).card) = √(θ ^ (pat e t).card)
        rw [hst.pat_eq_of_not_touches (hl1 f hf)]
    have h3 := ih hl2 (diagOp (fun s => √(θ ^ (pat e s).card)) X) fun s hs g hg => by
      rw [coef_diagOp] at hs
      exact hX s (right_ne_zero_of_mul hs) g (List.mem_cons_of_mem e hg)
    have h4 : hsN (diagOp (fun s => √(θ ^ wt l s)) (diagOp (fun s => √(θ ^ (pat e s).card)) X)) =
        hsN (diagOp (fun s => √(θ ^ wt (e :: l) s)) X) := by
      rw [hsN_diagOp_sqrt hθ0 (wt l) _, hsN_diagOp_sqrt hθ0 (wt (e :: l)) X]
      refine congrArg (fun r : ℝ => (q : ℝ) ^ (n * j) * r) (Finset.sum_congr rfl fun s _ => ?_)
      rw [norm_coef_diagOp_sqrt hθ0 (fun s => (pat e s).card) X s, wt_cons, pow_add]
      ring
    rw [h2] at h3
    exact (h1.trans h3).trans h4.le

/-- For even `n` every site is in a pair of the matching. -/
theorem exists_mem_matchLayer (hn : Even n) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ e ∈ matchLayer σ, x = e.1.1 ∨ x = e.1.2 := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨y, hy⟩ : ∃ y, σ y = x := ⟨σ.symm x, σ.apply_symm_apply x⟩
  have hlt : y.1 < n := y.2
  have key : ∃ z ∈ (matchLayer σ).map edgeSym, x ∈ z := by
    rcases Nat.mod_two_eq_zero_or_one y.1 with h | h
    · have h1 : y.1 + 1 < n := by omega
      exact ⟨s(σ y, σ ⟨y.1 + 1, h1⟩), PermSpaces.mem_matchLayer_map.2 ⟨y, h1, h, rfl⟩,
        Sym2.mem_iff.2 (Or.inl hy.symm)⟩
    · have h0 : y.1 - 1 < n := by omega
      have h1 : y.1 - 1 + 1 < n := by omega
      have h2 : (y.1 - 1) % 2 = 0 := by omega
      have h3 : (⟨y.1 - 1 + 1, h1⟩ : Fin n) = y := Fin.ext (by show y.1 - 1 + 1 = y.1; omega)
      refine ⟨s(σ ⟨y.1 - 1, h0⟩, σ ⟨y.1 - 1 + 1, h1⟩),
        PermSpaces.mem_matchLayer_map.2 ⟨⟨y.1 - 1, h0⟩, h1, h2, rfl⟩, Sym2.mem_iff.2 (Or.inr ?_)⟩
      rw [h3, hy]
  obtain ⟨z, hz, hx⟩ := key
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  unfold edgeSym at hx
  exact ⟨e, he, Sym2.mem_iff.1 hx⟩

/-- **One matching, separated strings.** For even `n` every site has a gate. -/
theorem hsN_layT_separated_le {m : ℕ → ℝ} (hm : GateGain n q j m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hmθ : ∀ i, 1 ≤ i → i ≤ j → 2 * m i ≤ θ ^ i) (hn : Even n) (σ : Equiv.Perm (Fin n))
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : ∀ s, coef X s ≠ 0 → Separated σ s ∧ Covers s) :
    hsN (layT q j σ X) ≤ θ ^ j * hsN X := by
  have h1 : hsN (layT q j σ X) ≤ hsN (diagOp (fun s => √(θ ^ wt (matchLayer σ) s)) X) :=
    hsN_listComp_le hm hθ0 hmθ (matchLayer σ) (pairwise_matchLayer σ) X fun s hs e he => (hX s hs).1 e he
  have h2 : ∑ s, θ ^ wt (matchLayer σ) s * ‖coef X s‖ ^ 2 ≤ θ ^ j * ∑ s, ‖coef X s‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : coef X s = 0
    · have h0 : ‖coef X s‖ ^ 2 = 0 := by rw [hs, norm_zero, zero_pow two_ne_zero]
      exact le_of_eq (by rw [h0, mul_zero, mul_zero])
    · have h3 : (Finset.univ : Finset (Fin j)).card ≤ wt (matchLayer σ) s := by
        refine card_le_wt s (matchLayer σ) Finset.univ fun c _ => ?_
        obtain ⟨x, hx⟩ := (hX s hs).2 c
        obtain ⟨e, he, hxe⟩ := exists_mem_matchLayer hn σ x
        refine ⟨e, he, mem_pat.2 fun h => ?_⟩
        rcases hxe with h' | h'
        · rw [h'] at hx
          exact hx h.1
        · rw [h'] at hx
          exact hx h.2
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0.le hθ1 h3) (sq_nonneg _)
  rw [hsN_diagOp_sqrt hθ0 (wt (matchLayer σ)) X] at h1
  refine h1.trans ?_
  rw [hsN_eq_sum_coef (dim_one_le q) X]
  calc (q : ℝ) ^ (n * j) * ∑ s, θ ^ wt (matchLayer σ) s * ‖coef X s‖ ^ 2
      ≤ (q : ℝ) ^ (n * j) * (θ ^ j * ∑ s, ‖coef X s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (Nat.cast_nonneg _) _)
    _ = θ ^ j * ((q : ℝ) ^ (n * j) * ∑ s, ‖coef X s‖ ^ 2) := by ring

/-! ## The probability that two excited sites are in one pair -/

/-- The positions of the pair number `i`. -/
def posA (i : Fin (n / 2)) : Fin n := ⟨2 * i.1, by have := i.2; omega⟩

/-- The second position of the pair number `i`. -/
def posB (i : Fin (n / 2)) : Fin n := ⟨2 * i.1 + 1, by have := i.2; omega⟩

theorem posA_ne_posB (i : Fin (n / 2)) : posA i ≠ posB i := fun h => by
  have h1 : 2 * i.1 = 2 * i.1 + 1 := congrArg Fin.val h
  omega

theorem exists_pair_of_not_separated {σ : Equiv.Perm (Fin n)} {s : Fin j → PString n q} (h : ¬ Separated σ s) :
    ∃ i : Fin (n / 2), σ (posA i) ∈ excited s ∧ σ (posB i) ∈ excited s := by
  by_contra hno
  refine h fun e he => ?_
  by_contra h'
  unfold matchLayer at he
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
  refine hno ⟨i, ?_, ?_⟩
  · by_contra hx
    exact h' (Or.inl (copySupp_eq_empty hx))
  · by_contra hx
    exact h' (Or.inr (copySupp_eq_empty hx))

open Classical in
/-- The indicator function of the strings that are not separated. -/
def badInd (σ : Equiv.Perm (Fin n)) (s : Fin j → PString n q) : ℝ := if Separated σ s then 0 else 1

theorem badInd_of_separated {σ : Equiv.Perm (Fin n)} {s : Fin j → PString n q} (h : Separated σ s) :
    badInd σ s = 0 := ite_eq_left h

theorem badInd_of_not {σ : Equiv.Perm (Fin n)} {s : Fin j → PString n q} (h : ¬ Separated σ s) :
    badInd σ s = 1 := ite_eq_right h

theorem badInd_nonneg (σ : Equiv.Perm (Fin n)) (s : Fin j → PString n q) : 0 ≤ badInd σ s := by
  by_cases h : Separated σ s
  · exact (badInd_of_separated h).symm.le
  · rw [badInd_of_not h]
    exact zero_le_one

theorem badInd_sq (σ : Equiv.Perm (Fin n)) (s : Fin j → PString n q) : badInd σ s ^ 2 = badInd σ s := by
  by_cases h : Separated σ s
  · rw [badInd_of_separated h, zero_pow two_ne_zero]
  · rw [badInd_of_not h, one_pow]

/-- The indicator function of a set of sites. -/
def siteInd (E : Finset (Fin n)) (a : Fin n) : ℝ := if a ∈ E then 1 else 0

theorem siteInd_nonneg (E : Finset (Fin n)) (a : Fin n) : 0 ≤ siteInd E a := by
  by_cases h : a ∈ E
  · have h1 : siteInd E a = 1 := ite_eq_left h
    rw [h1]
    exact zero_le_one
  · have h1 : siteInd E a = 0 := ite_eq_right h
    exact h1.symm.le

theorem sum_siteInd (E : Finset (Fin n)) : ∑ a, siteInd E a = E.card := by
  unfold siteInd
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem sum_siteInd_pair_le (E : Finset (Fin n)) :
    ∑ k, ∑ l, (if k = l then 0 else siteInd E k * siteInd E l) ≤ (E.card : ℝ) ^ 2 := by
  have h1 : ∑ k, ∑ l, siteInd E k * siteInd E l = (E.card : ℝ) ^ 2 := by
    rw [← Finset.sum_mul_sum, sum_siteInd, sq]
  rw [← h1]
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  have h2 := mul_nonneg (siteInd_nonneg E k) (siteInd_nonneg E l)
  by_cases h : k = l
  · rw [ite_eq_left h]
    exact h2
  · exact (ite_eq_right h).le

theorem sum_badInd_le (hn : 2 ≤ n) (s : Fin j → PString n q) :
    ∑ σ : Equiv.Perm (Fin n), badInd σ s ≤ n.factorial * (((excited s).card : ℝ) ^ 2 / (n - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn2]
  have hF : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have h1 : ∀ σ : Equiv.Perm (Fin n), badInd σ s ≤
      ∑ i : Fin (n / 2), siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)) := fun σ => by
    have h0 : ∀ i : Fin (n / 2), 0 ≤ siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)) := fun i =>
      mul_nonneg (siteInd_nonneg _ _) (siteInd_nonneg _ _)
    by_cases h : Separated σ s
    · rw [badInd_of_separated h]
      exact Finset.sum_nonneg fun i _ => h0 i
    · obtain ⟨i, hi1, hi2⟩ := exists_pair_of_not_separated h
      have e1 : siteInd (excited s) (σ (posA i)) = 1 := ite_eq_left hi1
      have e2 : siteInd (excited s) (σ (posB i)) = 1 := ite_eq_left hi2
      have h2 := Finset.single_le_sum
        (f := fun i : Fin (n / 2) => siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)))
        (fun i _ => h0 i) (Finset.mem_univ i)
      have h3 : siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)) = 1 := by rw [e1, e2, one_mul]
      rw [badInd_of_not h]
      exact h3.symm.le.trans h2
  have h2 : ∀ i : Fin (n / 2), ∑ σ : Equiv.Perm (Fin n),
      siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)) ≤
        n.factorial * ((excited s).card : ℝ) ^ 2 / (n * ((n : ℝ) - 1)) := fun i => by
    have h3 := sum_perm_pair (fun a b : Fin n => siteInd (excited s) a * siteInd (excited s) b) (posA_ne_posB i)
    have h4 := mul_le_mul_of_nonneg_left (sum_siteInd_pair_le (excited s)) hF
    rw [le_div_iff₀ (mul_pos hn0 hn1), mul_comm]
    exact h3.trans_le h4
  have h5 : ((n / 2 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 (Nat.div_le_self n 2)
  have h6 : (0 : ℝ) ≤ n.factorial * ((excited s).card : ℝ) ^ 2 / (n * ((n : ℝ) - 1)) :=
    div_nonneg (mul_nonneg hF (sq_nonneg _)) (mul_pos hn0 hn1).le
  calc ∑ σ : Equiv.Perm (Fin n), badInd σ s
      ≤ ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin (n / 2),
          siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)) := Finset.sum_le_sum fun σ _ => h1 σ
    _ = ∑ i : Fin (n / 2), ∑ σ : Equiv.Perm (Fin n),
          siteInd (excited s) (σ (posA i)) * siteInd (excited s) (σ (posB i)) := Finset.sum_comm
    _ ≤ ∑ _i : Fin (n / 2), n.factorial * ((excited s).card : ℝ) ^ 2 / (n * ((n : ℝ) - 1)) :=
        Finset.sum_le_sum fun i _ => h2 i
    _ = ((n / 2 : ℕ) : ℝ) * (n.factorial * ((excited s).card : ℝ) ^ 2 / (n * ((n : ℝ) - 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ n * (n.factorial * ((excited s).card : ℝ) ^ 2 / (n * ((n : ℝ) - 1))) := mul_le_mul_of_nonneg_right h5 h6
    _ = n.factorial * (((excited s).card : ℝ) ^ 2 / (n - 1)) := by
        rw [← mul_div_assoc, mul_div_mul_left _ _ hn0.ne', mul_div_assoc]

open Classical in
/-- **The probability of a pair inside a given set.** -/
theorem card_not_separated_le (hn : 2 ≤ n) (s : Fin j → PString n q) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ¬ Separated σ s).card : ℝ) ≤
      n.factorial * (((excited s).card : ℝ) ^ 2 / (n - 1)) := by
  have key : ∀ F : Finset (Equiv.Perm (Fin n)), (∀ σ ∈ F, ¬ Separated σ s) →
      (F.card : ℝ) ≤ ∑ σ : Equiv.Perm (Fin n), badInd σ s := fun F hF => by
    have h1 : (F.card : ℝ) = ∑ σ ∈ F, badInd σ s := by
      rw [Finset.sum_congr rfl fun σ hσ => badInd_of_not (hF σ hσ), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) fun σ _ _ => badInd_nonneg σ s
  refine (key _ ?_).trans (sum_badInd_le hn s)
  exact fun σ hσ => (Finset.mem_filter.1 hσ).2

/-! ## One averaged layer -/

theorem hsN_diagOp_le {f : (Fin j → PString n q) → ℝ} (hf : ∀ s, f s ^ 2 ≤ 1)
    (X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ) : hsN (diagOp f X) ≤ hsN X := by
  rw [hsN_diagOp, hsN_eq_sum_coef (dim_one_le q) X]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (pow_nonneg (Nat.cast_nonneg _) _)
  exact mul_le_of_le_one_left (sq_nonneg _) (hf s)

/-- One matching: the separated strings contract, and the other ones do not grow. -/
theorem hsNorm_layT_le {m : ℕ → ℝ} (hm : GateGain n q j m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hmθ : ∀ i, 1 ≤ i → i ≤ j → 2 * m i ≤ θ ^ i) (hn : Even n) {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hcov : ∀ s, coef X s ≠ 0 → Covers s) (σ : Equiv.Perm (Fin n)) :
    hsNorm (layT q j σ X) ≤ √(θ ^ j) * hsNorm X + hsNorm (diagOp (badInd σ) X) := by
  have hsum : X = diagOp (fun s => 1 - badInd σ s) X + diagOp (badInd σ) X := by
    refine ext_coef (dim_one_le q) fun s => ?_
    rw [coef_add, coef_diagOp, coef_diagOp]
    push_cast
    ring
  have h1 : hsN (layT q j σ (diagOp (fun s => 1 - badInd σ s) X)) ≤
      θ ^ j * hsN (diagOp (fun s => 1 - badInd σ s) X) := by
    refine hsN_layT_separated_le hm hθ0 hθ1 hmθ hn σ fun s hs => ?_
    rw [coef_diagOp] at hs
    refine ⟨?_, hcov s (right_ne_zero_of_mul hs)⟩
    by_contra h
    refine left_ne_zero_of_mul hs ?_
    show ((1 - badInd σ s : ℝ) : ℂ) = 0
    rw [badInd_of_not h, sub_self, Complex.ofReal_zero]
  have h2 : hsN (diagOp (fun s => 1 - badInd σ s) X) ≤ hsN X := by
    refine hsN_diagOp_le (fun s => ?_) X
    show (1 - badInd σ s) ^ 2 ≤ 1
    have h3 := badInd_sq σ s
    have h4 := badInd_nonneg σ s
    nlinarith only [h3, h4]
  have h3 : hsNorm (layT q j σ (diagOp (fun s => 1 - badInd σ s) X)) ≤ √(θ ^ j) * hsNorm X := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg X))).2
    rw [mul_pow, Real.sq_sqrt (pow_pos hθ0 j).le, hsNorm_sq, hsNorm_sq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_pos hθ0 j).le)
  have h4 : hsNorm (layT q j σ (diagOp (badInd σ) X)) ≤ hsNorm (diagOp (badInd σ) X) :=
    hsNorm_le_of_hsN_le (PermSpaces.hsN_layT_le σ _)
  have h5 : layT q j σ X =
      layT q j σ (diagOp (fun s => 1 - badInd σ s) X) + layT q j σ (diagOp (badInd σ) X) :=
    (congrArg (fun Z : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ => layT q j σ Z) hsum).trans (map_add (layT q j σ) _ _)
  rw [h5]
  exact (hsNorm_add_le _ _).trans (add_le_add h3 h4)

/-- The mean squared norm of the strings that are not separated. -/
theorem sum_hsN_badInd_le (hn2 : 2 ≤ n) {J : ℕ} {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ}
    (hX : X ∈ lowOps n q j J) : ∑ σ : Equiv.Perm (Fin n), hsN (diagOp (badInd σ) X) ≤
      n.factorial * ((J : ℝ) ^ 2 / (n - 1)) * hsN X := by
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn2']
  have h1 : ∑ σ : Equiv.Perm (Fin n), ∑ s, badInd σ s ^ 2 * ‖coef X s‖ ^ 2 ≤
      n.factorial * ((J : ℝ) ^ 2 / (n - 1)) * ∑ s, ‖coef X s‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun σ _ => badInd_sq σ s]
    by_cases hs : coef X s = 0
    · have h0 : ‖coef X s‖ ^ 2 = 0 := by rw [hs, norm_zero, zero_pow two_ne_zero]
      exact le_of_eq (by rw [h0, mul_zero, mul_zero])
    · have hJ : (excited s).card ≤ J := not_lt.1 fun hlt => hs (mem_lowOps.1 hX s hlt)
      have hJ' : ((excited s).card : ℝ) ≤ J := by exact_mod_cast hJ
      have h2 : ((excited s).card : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ' 2
      have h3 : ((excited s).card : ℝ) ^ 2 / ((n : ℝ) - 1) ≤ (J : ℝ) ^ 2 / (n - 1) :=
        div_le_div_of_nonneg_right h2 hn1.le
      exact mul_le_mul_of_nonneg_right
        ((sum_badInd_le hn2 s).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))) (sq_nonneg _)
  rw [Finset.sum_congr rfl fun σ _ => hsN_diagOp (badInd σ) X, ← Finset.mul_sum,
    hsN_eq_sum_coef (dim_one_le q) X]
  calc (q : ℝ) ^ (n * j) * ∑ σ : Equiv.Perm (Fin n), ∑ s, badInd σ s ^ 2 * ‖coef X s‖ ^ 2
      ≤ (q : ℝ) ^ (n * j) * (n.factorial * ((J : ℝ) ^ 2 / (n - 1)) * ∑ s, ‖coef X s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (Nat.cast_nonneg _) _)
    _ = n.factorial * ((J : ℝ) ^ 2 / (n - 1)) * ((q : ℝ) ^ (n * j) * ∑ s, ‖coef X s‖ ^ 2) := by ring

/-- The triangle inequality in the mean over a finite set. -/
theorem sum_sq_add_le {ι : Type*} [Fintype ι] {a b N : ℝ} (hN : (Fintype.card ι : ℝ) = N) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {u : ι → ℝ} (hu : ∑ i, u i ^ 2 ≤ N * b ^ 2) : ∑ i, (a + u i) ^ 2 ≤ N * (a + b) ^ 2 := by
  have hN0 : 0 ≤ N := by
    rw [← hN]
    exact Nat.cast_nonneg _
  have h1 : ∑ i, u i ≤ N * b := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hN0 hb)).2
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u fun _ => (1 : ℝ)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    rw [hN] at h2
    calc (∑ i, u i) ^ 2 ≤ (∑ i, u i ^ 2) * N := h2
      _ ≤ N * b ^ 2 * N := mul_le_mul_of_nonneg_right hu hN0
      _ = (N * b) ^ 2 := by ring
  have h3 : ∑ i, (a + u i) ^ 2 = N * a ^ 2 + 2 * a * ∑ i, u i + ∑ i, u i ^ 2 := by
    have h4 : ∀ i, (a + u i) ^ 2 = a ^ 2 + 2 * a * u i + u i ^ 2 := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hN, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two ha)
  rw [h3]
  calc N * a ^ 2 + 2 * a * ∑ i, u i + ∑ i, u i ^ 2 ≤ N * a ^ 2 + 2 * a * (N * b) + N * b ^ 2 := by
        linarith only [h5, hu]
    _ = N * (a + b) ^ 2 := by ring

/-- **One layer on operators with few excited sites.** -/
theorem hsRe_matchMean_le_of_covers {m : ℕ → ℝ} (hm : GateGain n q j m) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hmθ : ∀ i, 1 ≤ i → i ≤ j → 2 * m i ≤ θ ^ i) (hn : Even n) (hn2 : 2 ≤ n) {J : ℕ}
    {X : Matrix (Fin j → Reg n q) (Fin j → Reg n q) ℂ} (hX : X ∈ lowOps n q j J)
    (hcov : ∀ s, coef X s ≠ 0 → Covers s) :
    hsRe X (matchMean q j n X) ≤ (√(θ ^ j) + J / √((n : ℝ) - 1)) ^ 2 * hsN X := by
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn2']
  have hN : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hx := hsNorm_nonneg X
  have hb : (0 : ℝ) ≤ J / √((n : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hu : ∑ σ : Equiv.Perm (Fin n), hsNorm (diagOp (badInd σ) X) ^ 2 ≤
      n.factorial * (J / √((n : ℝ) - 1) * hsNorm X) ^ 2 := by
    rw [Finset.sum_congr rfl fun σ _ => hsNorm_sq (diagOp (badInd σ) X), mul_pow, div_pow, Real.sq_sqrt hn1.le,
      hsNorm_sq, ← mul_assoc]
    exact sum_hsN_badInd_le hn2 hX
  have h1 : ∑ σ : Equiv.Perm (Fin n), hsN (layT q j σ X) ≤
      n.factorial * (√(θ ^ j) * hsNorm X + J / √((n : ℝ) - 1) * hsNorm X) ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun σ _ => ?_)
      (sum_sq_add_le hcard (mul_nonneg (Real.sqrt_nonneg _) hx) (mul_nonneg hb hx) hu)
    rw [← hsNorm_sq]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_layT_le hm hθ0 hθ1 hmθ hn hcov σ) 2
  have h2 : (√(θ ^ j) * hsNorm X + J / √((n : ℝ) - 1) * hsNorm X) ^ 2 =
      (√(θ ^ j) + J / √((n : ℝ) - 1)) ^ 2 * hsN X := by
    rw [← add_mul, mul_pow, hsNorm_sq]
  rw [hsRe_matchMean_self, inv_mul_le_iff₀ hN, ← h2]
  exact h1

end StrongKDesign.MatchingStrongRelative

end
