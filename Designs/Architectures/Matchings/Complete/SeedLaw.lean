import StrongKDesign.Matching.Law
import Architectures.Matchings.Complete.RandomMatchings
import StrongKDesign.Bridge2

/-!
# The two-copy seed for independent random matchings

The averaged law `matchLaw n q T` of `T` independent uniform matching layers on the complete graph has strong
2-error and `(1,1)` error at most `z` once `T ≥ C_q log (2n/z)`. Since `matchLaw` is its own inverse law
(`StrongKDesign.matchLawSelfInverse`), this holds in both orders.

* **Mixed query types** are bounded schedule by schedule by the voter (`advantage_le_sum_alphaAt`, which also covers
  a site that is never touched), and the voter is averaged by `StrongDesign.randomMatchingsAll`.
* **Same query types** need connected windows (`sameTypeWindows`). Eight independent matching layers are connected
  with probability at least `6/7` (`matchAvg_noWindow_eight`), by a union bound over the cuts: a set `A` of at most
  `n/2` sites is not crossed by one layer with probability at most `C(n, |A|)^{-1/2}`.

## Main results

* `matchAvg_noCross_sq_le`: the bound for one cut and one layer.
* `matchAvg_noWindow_eight`: eight layers fail to be a window with probability at most `1/7`.
* `matchAvg_fail_le`: fewer than `R` windows among `8 J` layers with probability at most `2^R (4/7)^J`.
* `matchingSeed : MatchingSeed`.
-/

open Finset MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## One layer and one cut -/

/-- No gate of the list has exactly one endpoint in `A`. -/
def NoCross (A : Finset (Fin n)) (l : List (Edge n)) : Prop := ∀ e ∈ l, (e.1.1 ∈ A ↔ e.1.2 ∈ A)

instance (A : Finset (Fin n)) (l : List (Edge n)) : Decidable (NoCross A l) := by unfold NoCross; infer_instance

/-- The sets that are unions of pairs `(2i, 2i + 1)` up to the leftover position. -/
def PairSet (B : Finset (Fin n)) : Prop :=
  ∀ i : Fin (n / 2), ((⟨2 * i.val, by omega⟩ : Fin n) ∈ B ↔ (⟨2 * i.val + 1, by omega⟩ : Fin n) ∈ B)

instance (B : Finset (Fin n)) : Decidable (PairSet B) := by unfold PairSet; infer_instance

/-- The pairs contained in `B`. -/
def pairIdx (B : Finset (Fin n)) : Finset (Fin (n / 2)) := univ.filter fun i => (⟨2 * i.val, by omega⟩ : Fin n) ∈ B

theorem card_filter_lt_of_pairSet {B : Finset (Fin n)} (hB : PairSet B) :
    (B.filter fun x => x.val < 2 * (n / 2)).card = 2 * (pairIdx B).card := by
  let f : Fin (n / 2) × Fin 2 → Fin n := fun p => ⟨2 * p.1.val + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega⟩
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h' := congrArg Fin.val h
    simp only [f] at h'
    have ha := a.isLt
    have hb := b.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only <;> omega
  have himg : (B.filter fun x => x.val < 2 * (n / 2)) = ((pairIdx B) ×ˢ (univ : Finset (Fin 2))).image f := by
    ext x
    simp only [mem_filter, mem_image, mem_product, mem_univ, and_true, pairIdx, true_and, Prod.exists]
    constructor
    · rintro ⟨hx, hlt⟩
      have hi : x.val / 2 < n / 2 := by omega
      refine ⟨⟨x.val / 2, hi⟩, ⟨x.val % 2, by omega⟩, ?_, Fin.ext (by simp only [f]; omega)⟩
      rcases Nat.mod_two_eq_zero_or_one x.val with h | h
      · have e : (⟨2 * (x.val / 2), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e]
      · have e : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        exact (hB ⟨x.val / 2, hi⟩).2 (by simp only; rwa [e])
    · rintro ⟨i, a, hi, rfl⟩
      have h1 := i.isLt
      have h2 := a.isLt
      refine ⟨?_, by simp only [f]; omega⟩
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
      · have e : f (i, a) = ⟨2 * i.val, by omega⟩ := Fin.ext (by simp only [f]; omega)
        rwa [e]
      · have e : f (i, a) = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by simp only [f]; omega)
        rw [e]
        exact (hB i).1 hi
  rw [himg, card_image_of_injective _ hf, card_product, card_univ, Fintype.card_fin, mul_comm]

theorem card_pairIdx_of_pairSet {B : Finset (Fin n)} (hB : PairSet B) : (pairIdx B).card = B.card / 2 := by
  have h1 := card_filter_lt_of_pairSet hB
  have h2 := card_filter_add_card_filter_not (s := B) (fun x : Fin n => x.val < 2 * (n / 2))
  have h3 : (B.filter fun x => ¬ x.val < 2 * (n / 2)).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    have hx' := (mem_filter.1 hx).2
    have hy' := (mem_filter.1 hy).2
    have := x.isLt
    have := y.isLt
    exact Fin.ext (by omega)
  omega

/-- At most `C(n/2, s/2)` sets of size `s` are unions of pairs. -/
theorem card_pairSet_le (s : ℕ) :
    ((univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B).card ≤ (n / 2).choose (s / 2) := by
  have h : (n / 2).choose (s / 2) = ((univ : Finset (Fin (n / 2))).powersetCard (s / 2)).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [h]
  refine card_le_card_of_injOn pairIdx (fun B hB => ?_) fun B hB C hC hBC => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hB
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_pairIdx_of_pairSet h2, (mem_powersetCard.1 h1).2]⟩
  · obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
    have hcard : B.card = C.card := by rw [(mem_powersetCard.1 hB1).2, (mem_powersetCard.1 hC1).2]
    have hlow : ∀ x : Fin n, x.val < 2 * (n / 2) → (x ∈ B ↔ x ∈ C) := by
      intro x hx
      have hi : x.val / 2 < n / 2 := by omega
      have h0 : ((⟨2 * (x.val / 2), by omega⟩ : Fin n) ∈ B ↔ (⟨2 * (x.val / 2), by omega⟩ : Fin n) ∈ C) := by
        have := Finset.ext_iff.1 hBC ⟨x.val / 2, hi⟩
        simpa [pairIdx] using this
      rcases Nat.mod_two_eq_zero_or_one x.val with h | h
      · have e : (⟨2 * (x.val / 2), by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        rwa [e] at h0
      · have e : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin n) = x := Fin.ext (by simp only; omega)
        have hb := hB2 ⟨x.val / 2, hi⟩
        have hc := hC2 ⟨x.val / 2, hi⟩
        simp only [e] at hb hc
        exact hb.symm.trans (h0.trans hc)
    -- the sets agree below the leftover position and have the same size
    have hfl : (B.filter fun x => x.val < 2 * (n / 2)) = C.filter fun x => x.val < 2 * (n / 2) := by
      ext x
      simp only [mem_filter]
      exact and_congr_left fun hx => hlow x hx
    have key : ∀ B C : Finset (Fin n), B.card = C.card →
        (B.filter fun x => x.val < 2 * (n / 2)) = (C.filter fun x => x.val < 2 * (n / 2)) → B ⊆ C := by
      intro B C hcard hfl x hx
      by_cases hxl : x.val < 2 * (n / 2)
      · have : x ∈ C.filter fun x => x.val < 2 * (n / 2) := hfl ▸ mem_filter.2 ⟨hx, hxl⟩
        exact (mem_filter.1 this).1
      · have h1 := card_filter_add_card_filter_not (s := B) (fun x : Fin n => x.val < 2 * (n / 2))
        have h2 := card_filter_add_card_filter_not (s := C) (fun x : Fin n => x.val < 2 * (n / 2))
        have h3 : 0 < (B.filter fun x => ¬ x.val < 2 * (n / 2)).card := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxl⟩⟩
        rw [hfl] at h1
        obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (C.filter fun x => ¬ x.val < 2 * (n / 2)).card by omega)
        obtain ⟨hyC, hyl⟩ := mem_filter.1 hy
        have := x.isLt
        have := y.isLt
        have e : y = x := Fin.ext (by omega)
        exact e ▸ hyC
    exact Subset.antisymm (key B C hcard hfl) (key C B hcard.symm hfl.symm)

theorem sq_card_pairSet_le (s : ℕ) :
    ((univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B).card ^ 2 ≤ n.choose s := by
  set c := ((univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B).card with hc
  have hcle : c ≤ (n / 2).choose (s / 2) := card_pairSet_le s
  have hV : (n / 2).choose (s / 2) ^ 2 ≤ (2 * (n / 2)).choose (2 * (s / 2)) := by
    rw [two_mul (n / 2), two_mul (s / 2), Nat.add_choose_eq, sq]
    exact single_le_sum (f := fun p => (n / 2).choose p.1 * (n / 2).choose p.2) (fun _ _ => Nat.zero_le _)
      (show (s / 2, s / 2) ∈ antidiagonal (s / 2 + s / 2) by simp)
  by_cases h0 : c = 0
  · simp [h0]
  refine (Nat.pow_le_pow_left hcle 2).trans (hV.trans ?_)
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · rw [show 2 * (s / 2) = s by omega]
    exact Nat.choose_le_choose _ (by omega)
  · -- `s` odd: a set of pairs of odd size contains the leftover position, so `n` is odd
    obtain ⟨B, hB⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    have hn : n % 2 = 1 := by
      by_contra hn
      have h1 := card_filter_lt_of_pairSet hB2
      have h2 : (B.filter fun x => x.val < 2 * (n / 2)) = B :=
        filter_true_of_mem fun x _ => by have := x.isLt; omega
      rw [h2, (mem_powersetCard.1 hB1).2] at h1
      omega
    have h1 : n.choose s = (2 * (n / 2)).choose (2 * (s / 2)) + (2 * (n / 2)).choose (2 * (s / 2) + 1) := by
      conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega, show s = 2 * (s / 2) + 1 by omega]
      rw [Nat.choose_succ_succ']
    omega

/-- The number of permutations whose layer does not cross `A`, times `C(n, |A|)`. -/
theorem card_noCross_mul (A : Finset (Fin n)) :
    (univ.filter fun σ : Equiv.Perm (Fin n) => NoCross A (matchLayer σ)).card * n.choose A.card =
      ((univ.powersetCard A.card).filter fun B : Finset (Fin n) => PairSet B).card * n.factorial := by
  set s := A.card with hs
  let pre : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => univ.filter fun x => σ x ∈ A
  have hpre : ∀ σ, pre σ ∈ univ.powersetCard s := by
    intro σ
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    have : pre σ = A.image σ.symm := by
      ext x
      simp only [pre, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · exact fun h => ⟨σ x, h, σ.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [σ.apply_symm_apply]
    rw [this, card_image_of_injective _ σ.symm.injective]
  have hgood : ∀ σ, NoCross A (matchLayer σ) ↔ PairSet (pre σ) := by
    intro σ
    unfold NoCross PairSet
    rw [matchLayer_eq_ofFn]
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, pre, mem_filter, mem_univ, true_and]
    rfl
  -- all fibres of `pre` have the same size
  set N := (univ.filter fun σ : Equiv.Perm (Fin n) => pre σ = univ.filter fun x => x ∈ A).card with hN
  have hfib : ∀ B ∈ univ.powersetCard s, (univ.filter fun σ => pre σ = B).card = N := by
    intro B hB
    have hBs : B.card = s := (mem_powersetCard.1 hB).2
    have hAset : (univ.filter fun x => x ∈ A) = A := by ext; simp
    have hcard : Fintype.card {x // x ∈ B} = Fintype.card {x // x ∈ A} := by
      rw [Fintype.card_coe, Fintype.card_coe, hBs]
    let e : Equiv.Perm (Fin n) := (Fintype.equivOfCardEq hcard).extendSubtype
    have he : ∀ x, x ∈ B ↔ e x ∈ A := by
      intro x
      constructor
      · exact fun h => (Fintype.equivOfCardEq hcard).extendSubtype_mem x h
      · exact fun h => by
          by_contra hx
          exact (Fintype.equivOfCardEq hcard).extendSubtype_not_mem x hx h
    rw [hN, hAset]
    refine card_bij' (fun σ _ => σ * e.symm) (fun σ _ => σ * e) ?_ ?_ ?_ ?_
    · intro σ hσ
      have h := (mem_filter.1 hσ).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      ext x
      have h' := Finset.ext_iff.1 h (e.symm x)
      simp only [pre, mem_filter, mem_univ, true_and] at h' ⊢
      rw [Equiv.Perm.mul_apply, h', he, e.apply_symm_apply]
    · intro σ hσ
      have h := (mem_filter.1 hσ).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      ext x
      have h' := Finset.ext_iff.1 h (e x)
      simp only [pre, mem_filter, mem_univ, true_and] at h' ⊢
      rw [Equiv.Perm.mul_apply, h', he]
    · intro σ _
      ext x
      simp
    · intro σ _
      ext x
      simp
  have htot : n.factorial = n.choose s * N := by
    have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm (Fin n)))) (t := univ.powersetCard s)
      (f := pre) (fun σ _ => hpre σ)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, sum_congr rfl hfib, sum_const, card_powersetCard,
      card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hgoodc : (univ.filter fun σ : Equiv.Perm (Fin n) => NoCross A (matchLayer σ)).card =
      ((univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B).card * N := by
    have h := card_eq_sum_card_fiberwise
      (s := univ.filter fun σ : Equiv.Perm (Fin n) => NoCross A (matchLayer σ))
      (t := (univ.powersetCard s).filter fun B : Finset (Fin n) => PairSet B) (f := pre) (fun σ hσ =>
        mem_filter.2 ⟨hpre σ, (hgood σ).1 (mem_filter.1 hσ).2⟩)
    rw [h, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    rw [← hfib B hB1, filter_filter]
    congr 1
    refine filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨(hgood σ).2 (h ▸ hB2), h⟩⟩
  rw [hgoodc, htot]
  ring

/-- The indicator of `NoCross`. -/
def noCrossInd (A : Finset (Fin n)) (l : List (Edge n)) : ℝ := if NoCross A l then 1 else 0

theorem noCrossInd_append (A : Finset (Fin n)) (l l' : List (Edge n)) :
    noCrossInd A (l ++ l') = noCrossInd A l * noCrossInd A l' := by
  have h : NoCross A (l ++ l') ↔ NoCross A l ∧ NoCross A l' := by
    unfold NoCross
    simp only [List.mem_append, or_imp, forall_and]
  unfold noCrossInd
  by_cases h1 : NoCross A l <;> by_cases h2 : NoCross A l' <;> simp [h, h1, h2]

/-- **One layer, one cut.** `p² C(n, |A|) ≤ 1` for the probability `p` that a uniform matching does not cross `A`. -/
theorem matchAvg_noCross_sq_le (A : Finset (Fin n)) :
    matchAvg n 1 (noCrossInd A) ^ 2 * n.choose A.card ≤ 1 := by
  set G := (univ.filter fun σ : Equiv.Perm (Fin n) => NoCross A (matchLayer σ)).card with hG
  set c := ((univ.powersetCard A.card).filter fun B : Finset (Fin n) => PairSet B).card with hc
  have hp : matchAvg n 1 (noCrossInd A) = (G : ℝ) / n.factorial := by
    have h1 : matchAvg n 1 (noCrossInd A) =
        ∑ σ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ * noCrossInd A (matchLayer σ) := by
      unfold matchAvg
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))) _ _ fun σ => ?_
      have e : matchSched σ = matchLayer (σ 0) := by
        rw [matchSched_succ, matchSched_zero, List.append_nil]
      rw [e]
      simp [Fintype.card_perm]
    rw [h1, ← mul_sum, div_eq_inv_mul]
    unfold noCrossInd
    rw [sum_boole]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hch : (0 : ℝ) < n.choose A.card := by
    exact_mod_cast Nat.choose_pos (by simpa using card_le_univ A)
  have hmul : (G : ℝ) * n.choose A.card = c * n.factorial := by exact_mod_cast card_noCross_mul A
  have hsq : (c : ℝ) ^ 2 ≤ n.choose A.card := by exact_mod_cast sq_card_pairSet_le (n := n) A.card
  have hpv : matchAvg n 1 (noCrossInd A) = (c : ℝ) / n.choose A.card := by
    rw [hp, div_eq_div_iff hf.ne' hch.ne']
    exact hmul
  rw [hpv, div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
  calc (c : ℝ) ^ 2 * n.choose A.card ≤ n.choose A.card * n.choose A.card :=
        mul_le_mul_of_nonneg_right hsq hch.le
    _ = _ := by ring

theorem matchAvg_noCrossInd (A : Finset (Fin n)) (a : ℕ) :
    matchAvg n a (noCrossInd A) = matchAvg n 1 (noCrossInd A) ^ a := by
  induction a with
  | zero =>
    have h : ∀ σ : Fin 0 → Equiv.Perm (Fin n), noCrossInd A (matchSched σ) = 1 := fun σ => by
      rw [matchSched_zero]
      simp [noCrossInd, NoCross]
    rw [pow_zero]
    exact (matchAvg_congr (G := fun _ => 1) h).trans (matchAvg_const 1)
  | succ a ih =>
    rw [matchAvg_append a 1]
    simp_rw [noCrossInd_append, matchAvg_const_mul]
    rw [pow_succ, ← ih, mul_comm (matchAvg n a (noCrossInd A)), ← matchAvg_const_mul]
    exact matchAvg_congr fun σ => mul_comm _ _

/-! ## Eight layers are a window -/

theorem two_pow_le_choose {s : ℕ} (hs : 2 * s ≤ n) : 2 ^ s ≤ n.choose s := by
  have h : ∀ s : ℕ, 2 ^ s ≤ (2 * s).choose s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := Nat.succ_mul_centralBinom_succ s
      simp only [Nat.centralBinom_eq_two_mul_choose] at h1
      have h2 : 2 * (2 * s).choose s ≤ (2 * (s + 1)).choose (s + 1) := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos s)
        rw [Nat.succ_eq_add_one, h1]
        calc (s + 1) * (2 * (2 * s).choose s) = 2 * (s + 1) * (2 * s).choose s := by ring
          _ ≤ 2 * (2 * s + 1) * (2 * s).choose s := by
              exact Nat.mul_le_mul_right _ (by omega)
      rw [pow_succ, mul_comm]
      exact (Nat.mul_le_mul_left 2 ih).trans h2
  exact (h s).trans (Nat.choose_le_choose s hs)

theorem exists_noCross_of_not_isWindow (hn : 2 ≤ n) {l : List (Edge n)} (h : ¬ IsWindow l) :
    ∃ A : Finset (Fin n), 1 ≤ A.card ∧ 2 * A.card ≤ n ∧ NoCross A l := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  unfold IsWindow at h
  rw [SimpleGraph.connected_iff] at h
  have h' : ¬ (gateGraph l).Preconnected := fun hp => h ⟨hp, this⟩
  unfold SimpleGraph.Preconnected at h'
  push Not at h'
  obtain ⟨u, v, huv⟩ := h'
  set A := univ.filter fun w => (gateGraph l).Reachable u w with hA
  have hcr : NoCross A l := by
    intro e he
    have hadj : (gateGraph l).Adj e.1.1 e.1.2 := by
      unfold gateGraph
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨e, he, rfl⟩, e.2⟩
    simp only [hA, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  have huA : u ∈ A := by simp [hA]
  have hvA : v ∉ A := by simpa [hA] using huv
  by_cases hs : 2 * A.card ≤ n
  · exact ⟨A, card_pos.2 ⟨u, huA⟩, hs, hcr⟩
  · have hc : Aᶜ.card = n - A.card := by rw [card_compl, Fintype.card_fin]
    refine ⟨Aᶜ, card_pos.2 ⟨v, mem_compl.2 hvA⟩, by omega, fun e he => ?_⟩
    rw [mem_compl, mem_compl, hcr e he]

open Classical in
/-- The indicator that a gate list is not a window. -/
def noWindowInd (l : List (Edge n)) : ℝ := if IsWindow l then 0 else 1

theorem sum_inv_pow_le (m : ℕ) : ∑ s ∈ Ico 1 m, ((1 : ℝ) / 8) ^ s ≤ 1 / 7 := by
  have h := geom_sum_Ico_le_of_lt_one (m := 1) (n := m) (x := (1 : ℝ) / 8) (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_)
  norm_num

/-- Eight independent matching layers are disconnected with probability at most `1/7`. -/
theorem matchAvg_noWindow_eight (hn : 2 ≤ n) : matchAvg n 8 noWindowInd ≤ 1 / 7 := by
  classical
  set T := (univ : Finset (Finset (Fin n))).filter fun A => 1 ≤ A.card ∧ 2 * A.card ≤ n with hT
  have h1 : matchAvg n 8 noWindowInd ≤ ∑ A ∈ T, matchAvg n 8 (noCrossInd A) := by
    rw [← matchAvg_sum]
    refine matchAvg_mono fun σ => ?_
    have h0 : ∀ A ∈ T, 0 ≤ noCrossInd A (matchSched σ) := fun A _ => by
      unfold noCrossInd; split_ifs <;> norm_num
    unfold noWindowInd
    split_ifs with h
    · exact sum_nonneg h0
    · obtain ⟨A, hA1, hA2, hA⟩ := exists_noCross_of_not_isWindow hn h
      refine le_trans ?_ (single_le_sum h0 (show A ∈ T from mem_filter.2 ⟨mem_univ _, hA1, hA2⟩))
      simp [noCrossInd, hA]
  -- one cut
  have h2 : ∀ A ∈ T, matchAvg n 8 (noCrossInd A) ≤ (((n.choose A.card : ℝ)) ^ 4)⁻¹ := by
    intro A _
    have hch : (0 : ℝ) < n.choose A.card := by
      exact_mod_cast Nat.choose_pos (by simpa using card_le_univ A)
    have h := matchAvg_noCross_sq_le A
    have hp : matchAvg n 1 (noCrossInd A) ^ 2 ≤ ((n.choose A.card : ℝ))⁻¹ := by
      rw [← one_div, le_div_iff₀ hch]
      exact h
    rw [matchAvg_noCrossInd, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hp 4
  refine h1.trans ((sum_le_sum h2).trans ?_)
  -- sum over the sizes
  have hmaps : ∀ A ∈ T, A.card ∈ Ico 1 (n / 2 + 1) := fun A hA => by
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hA
    rw [mem_Ico]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine le_trans (sum_le_sum fun s hs => ?_) (sum_inv_pow_le (n / 2 + 1))
  rw [mem_Ico] at hs
  have hs2 : 2 * s ≤ n := by omega
  have hch : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (show s ≤ n by omega)
  have h8 : (2 : ℝ) ^ s ≤ n.choose s := by exact_mod_cast two_pow_le_choose hs2
  have hcard : (T.filter fun A => A.card = s).card ≤ n.choose s := by
    have : (T.filter fun A => A.card = s) ⊆ univ.powersetCard s := fun A hA =>
      mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hA).2⟩
    refine (card_le_card this).trans ?_
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [sum_congr rfl (g := fun _ => (((n.choose s : ℝ)) ^ 4)⁻¹) (fun A hA => by rw [(mem_filter.1 hA).2]),
    sum_const, nsmul_eq_mul]
  calc ((T.filter fun A => A.card = s).card : ℝ) * (((n.choose s : ℝ)) ^ 4)⁻¹
      ≤ n.choose s * (((n.choose s : ℝ)) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (((n.choose s : ℝ)) ^ 3)⁻¹ := by
        have := hch.ne'
        field_simp
    _ ≤ (((2 : ℝ) ^ s) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h8 3)
    _ = (1 / 8) ^ s := by
        rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, one_div]
        norm_num

/-! ## Many windows -/

/-- The gate list `l` contains `R` disjoint windows in order. -/
def HasW (l : List (Edge n)) (R : ℕ) : Prop := HasWindows l.get R IsWindow

theorem hasW_iff (l : List (Edge n)) (R : ℕ) : HasW l R ↔
    ∃ (W : Fin (R + 1) → List (Edge n)) (Bw : Fin R → List (Edge n)), (∀ k, IsWindow (Bw k)) ∧
      l = W 0 ++ (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten := by
  unfold HasW HasWindows
  rw [List.ofFn_get]

theorem hasW_zero (l : List (Edge n)) : HasW l 0 :=
  (hasW_iff l 0).2 ⟨fun _ => l, Fin.elim0, fun k => k.elim0, by simp⟩

theorem hasW_cons {B C : List (Edge n)} {R : ℕ} (hB : IsWindow B) (h : HasW C R) : HasW (B ++ C) (R + 1) := by
  obtain ⟨W, Bw, hw, hC⟩ := (hasW_iff C R).1 h
  refine (hasW_iff _ _).2 ⟨Fin.cons [] W, Fin.cons B Bw, fun k => ?_, ?_⟩
  · induction k using Fin.cases with
    | zero => simpa using hB
    | succ k => simpa using hw k
  · rw [hC]
    simp [List.ofFn_succ]

theorem hasW_append_left (B : List (Edge n)) {C : List (Edge n)} {R : ℕ} (h : HasW C R) : HasW (B ++ C) R := by
  obtain ⟨W, Bw, hw, hC⟩ := (hasW_iff C R).1 h
  refine (hasW_iff _ _).2 ⟨Function.update W 0 (B ++ W 0), Bw, hw, ?_⟩
  have e : (fun k : Fin R => Bw k ++ Function.update W 0 (B ++ W 0) k.succ) = fun k => Bw k ++ W k.succ := by
    funext k
    rw [Function.update_of_ne (Fin.succ_ne_zero k)]
  rw [e, Function.update_self, hC, List.append_assoc]

open Classical in
/-- The indicator that there are fewer than `R` windows. -/
def failInd (R : ℕ) (l : List (Edge n)) : ℝ := if HasW l R then 0 else 1

/-- Fewer than `R` windows among `8 J` matching layers with probability at most `2^R (4/7)^J`. -/
theorem matchAvg_fail_le (hn : 2 ≤ n) (J R : ℕ) :
    matchAvg n (8 * J) (failInd R) ≤ 2 ^ R * (4 / 7 : ℝ) ^ J := by
  classical
  have hle1 : ∀ (a R : ℕ), matchAvg n a (failInd (n := n) R) ≤ 1 := fun a R =>
    (matchAvg_mono (G := fun _ => 1) fun σ => by unfold failInd; split_ifs <;> norm_num).trans_eq (matchAvg_const 1)
  have h0 : ∀ a : ℕ, matchAvg n a (failInd (n := n) 0) = 0 := fun a =>
    (matchAvg_congr (G := fun _ => 0) fun σ => by simp [failInd, hasW_zero]).trans (matchAvg_const 0)
  induction J generalizing R with
  | zero =>
    rw [pow_zero, mul_one]
    exact (hle1 _ R).trans (one_le_pow₀ (by norm_num))
  | succ J ih =>
    cases R with
    | zero =>
      rw [h0]
      positivity
    | succ R =>
      set x : ℝ := 2 ^ R * (4 / 7 : ℝ) ^ J with hx
      have hx0 : 0 ≤ x := by positivity
      rw [show 8 * (J + 1) = 8 + 8 * J by ring, matchAvg_append]
      have hstep : ∀ σ : Fin 8 → Equiv.Perm (Fin n),
          matchAvg n (8 * J) (fun l' => failInd (R + 1) (matchSched σ ++ l')) ≤
            x + x * noWindowInd (matchSched σ) := by
        intro σ
        unfold noWindowInd
        split_ifs with h
        · rw [mul_zero, add_zero]
          refine le_trans (matchAvg_mono fun τ => ?_) (ih R)
          unfold failInd
          split_ifs with h1 h2 h2
          · exact le_rfl
          · norm_num
          · exact absurd (hasW_cons h h2) h1
          · exact le_rfl
        · have h2 : matchAvg n (8 * J) (fun l' => failInd (R + 1) (matchSched σ ++ l')) ≤ 2 * x := by
            refine le_trans (matchAvg_mono fun τ => ?_) ((ih (R + 1)).trans_eq (by rw [hx, pow_succ]; ring))
            unfold failInd
            split_ifs with h1 h2 h2
            · exact le_rfl
            · norm_num
            · exact absurd (hasW_append_left _ h2) h1
            · exact le_rfl
          linarith
      refine (matchAvg_mono (G := fun l => x + x * noWindowInd l) hstep).trans ?_
      rw [matchAvg_add, matchAvg_const, matchAvg_const_mul]
      have h8 := mul_le_mul_of_nonneg_left (matchAvg_noWindow_eight hn) hx0
      refine (add_le_add le_rfl h8).trans (le_of_eq ?_)
      rw [hx, pow_succ, pow_succ]
      ring

theorem matchAvg_fail_le_of_le (hn : 2 ≤ n) {J R T : ℕ} (hT : 8 * J ≤ T) :
    matchAvg n T (failInd R) ≤ 2 ^ R * (4 / 7 : ℝ) ^ J := by
  classical
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [matchAvg_append]
  refine (matchAvg_mono (G := fun _ => 2 ^ R * (4 / 7 : ℝ) ^ J) fun σ => ?_).trans_eq (matchAvg_const _)
  refine le_trans (matchAvg_mono fun τ => ?_) (matchAvg_fail_le hn J R)
  unfold failInd
  split_ifs with h1 h2 h2
  · exact le_rfl
  · norm_num
  · exact absurd (hasW_append_left _ h2) h1
  · exact le_rfl

/-! ## The voter -/

/-- The voter bound `∑_y α_y` of a gate list. -/
def alphaSum (q : ℕ) (l : List (Edge n)) : ℝ := ∑ y, alphaAt q l.get y

theorem alphaSum_nonneg (q : ℕ) (l : List (Edge n)) : 0 ≤ alphaSum q l :=
  sum_nonneg fun y _ => alphaAt_nonneg _ y

theorem sum_alphaAt_rev (q : ℕ) (l : List (Edge n)) :
    ∑ y, alphaAt q (StrongDesign.rev l.get) y = alphaSum q l.reverse := by
  have h : List.ofFn (StrongDesign.rev l.get) = List.ofFn l.reverse.get := by
    rw [List.ofFn_get]
    show List.ofFn (fun i => l.get i.rev) = _
    rw [← reverse_ofFn, List.ofFn_get]
  have hk : ∀ {a b : ℕ} (S : Fin a → Edge n) (S' : Fin b → Edge n), List.ofFn S = List.ofFn S' →
      voterKernel q S = voterKernel q S' := by
    intro a b S S' h
    have e : ∀ {a : ℕ} (S : Fin a → Edge n), voterKernel q S = ((List.ofFn S).map (voterGate q)).prod :=
      fun S => by
        unfold voterKernel
        rw [List.map_ofFn]
        rfl
    rw [e, e, h]
  unfold alphaSum alphaAt
  rw [hk _ _ h]

theorem matchAvg_alphaSum_le (q T : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    matchAvg n T (alphaSum q) ≤ (n : ℝ) ^ 3 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ T := by
  have h : ∀ y : Fin n, matchAvg n T (fun l => alphaAt q l.get y) ≤
      (n : ℝ) ^ 2 * (1 - cU q 1 / (4 * (1 + m0U q 1))) ^ T := by
    intro y
    refine le_trans (le_of_eq ?_) (randomMatchingsAll n q T {y} hq hn)
    unfold matchAvg
    rw [← mul_sum, div_eq_inv_mul]
    congr 1
    · simp [Fintype.card_perm]
    · refine sum_congr rfl fun σ _ => ?_
      beta_reduce
      rw [Coins.alphaAt_eq_alphaFrom]
      rfl
  unfold alphaSum
  rw [matchAvg_sum]
  refine (sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The error of one schedule -/

/-- A schedule's error: the two voter bounds, and `ε` or `1` according to whether it has `R` windows. -/
theorem measErrLe_matching [NeZero q] (hq : 2 ≤ q) (hn : 2 ≤ n) (l : List (Edge n)) {R : ℕ} {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1) (hR : sameTypeCount n q ε ≤ R) :
    MeasErrLe (q := q) l.get (alphaSum q l + alphaSum q l.reverse + (ε + failInd R l)) := by
  classical
  have ha := alphaSum_nonneg q l
  have hb := alphaSum_nonneg q l.reverse
  have hf : 0 ≤ failInd R l := by unfold failInd; split_ifs <;> norm_num
  refine measErrLe_of_advantage fun Q₁ Q₂ α _ _ x => ?_
  by_cases hQ : Q₁.forward = Q₂.forward
  · by_cases hW : HasW l R
    · have := sameTypeWindows n q _ R l.get ε hn hq h0 h1 hW hR Q₁ Q₂ hQ α x
      linarith
    · have hf1 : failInd R l = 1 := by simp [failInd, hW]
      have h2 := integral_accept_circuit_mem Q₁ Q₂ x l.get
      have h3 := integral_accept_haar_mem (q := q) Q₁ Q₂ x
      have : advantage l.get Q₁ Q₂ x ≤ 1 := by
        unfold advantage
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      linarith
  · have h := advantage_le_sum_alphaAt hq hn l.get Q₁ Q₂ hQ α x
    have hs : ∑ y, alphaAt q (schedFor Q₂ l.get) y ≤ alphaSum q l + alphaSum q l.reverse := by
      have e := sum_alphaAt_rev q l
      cases Q₂
      · exact (le_of_eq e).trans (le_add_of_nonneg_left ha)
      · exact le_add_of_nonneg_right hb
      · exact le_add_of_nonneg_right hb
      · exact (le_of_eq e).trans (le_add_of_nonneg_left ha)
    linarith

/-! ## The seed -/

/-- **`MatchingSeed` holds.** -/
theorem matchingSeed : MatchingSeed := by
  intro q hq
  have : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) < (q : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  set ρ := cU q 1 / (4 * (1 + m0U q 1)) with hρ
  have hm0 := m0U_pos q 1 hq1
  have hc0 := cU_pos q 1 hq1
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    have hg := gamU_pos q 1 hq1
    have hcU : cU q 1 ≤ 1 := by
      unfold cU
      rw [div_le_one (by linarith)]
      linarith
    rw [hρ, div_le_one (by positivity)]
    linarith
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set cq := 2 / Real.log (((q : ℝ) + 1) ^ 2 / (4 * q)) with hcq
  have hcq0 : 0 < cq := by
    refine div_pos two_pos (Real.log_pos ?_)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨8 * (3 * cq + 10) + 3 / ρ, by positivity, fun n z hn hz hz1 T hT => ?_⟩
  set L := Real.log (2 * n / z) with hL
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h4 : (4 : ℝ) ≤ 2 * n / z := by
    rw [le_div_iff₀ hz]; linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
    constructor
    · have := Real.log_two_gt_d9; linarith
    · have := Real.log_two_lt_d9; linarith
  have hL1 : 1 ≤ L := by
    have h : Real.log 4 ≤ L := Real.log_le_log (by norm_num) h4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [hlog2.1]
  have h2z : Real.log (2 / z) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_right (by linarith) hz.le
  set R := ⌈sameTypeCount n q (z / 2)⌉₊ with hR
  have hcount : sameTypeCount n q (z / 2) = cq * L := by
    unfold sameTypeCount
    rw [← hcq, hL, one_div_div, ← Real.log_mul hn0.ne' (by positivity)]
    congr 2
    ring
  have hRle : (R : ℝ) ≤ (cq + 1) * L := by
    have h := (Nat.ceil_lt_add_one (a := sameTypeCount n q (z / 2)) (by rw [hcount]; positivity)).le
    rw [← hR, hcount] at h
    nlinarith
  -- the number of blocks
  set ℓ := Real.log (7 / 4) with hℓ
  have hℓ0 : (1 : ℝ) / 3 ≤ ℓ := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (7 : ℝ) / 4) (by norm_num)
    rw [hℓ]
    refine le_trans ?_ h
    norm_num
  set Y := (R : ℝ) * Real.log 2 + Real.log (4 / z) with hY
  set J := ⌈Y / ℓ⌉₊ with hJ
  have h4z : Real.log (4 / z) ≤ 2 * L := by
    have e : Real.log (4 / z) = Real.log 2 + Real.log (2 / z) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    linarith [hlog2.2]
  have h4z0 : 0 ≤ Real.log (4 / z) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hz]; linarith
  have hY0 : 0 ≤ Y := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hJle : (8 * J : ℝ) ≤ 8 * ((3 * cq + 10) * L) := by
    have h1 := (Nat.ceil_lt_add_one (a := Y / ℓ) (div_nonneg hY0 (by linarith))).le
    rw [← hJ] at h1
    have h2 : Y / ℓ ≤ 3 * Y := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : Y ≤ (cq + 1) * L + 2 * L := by
      have h5 : (R : ℝ) * Real.log 2 ≤ R := mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2.2
      linarith
    nlinarith
  have hTA : 8 * ((3 * cq + 10) * L) ≤ T := by
    have : 0 ≤ 3 / ρ * L := by positivity
    nlinarith
  have hTB : 3 / ρ * L ≤ T := by
    have : 0 ≤ 8 * (3 * cq + 10) * L := by positivity
    nlinarith
  have hJT : 8 * J ≤ T := by
    have : (8 * J : ℝ) ≤ T := hJle.trans hTA
    exact_mod_cast this
  -- the failure probability
  have hfail : matchAvg n T (failInd R) ≤ z / 4 := by
    refine (matchAvg_fail_le_of_le hn hJT).trans ?_
    have h1 : Y ≤ J * ℓ := by
      have := Nat.le_ceil (Y / ℓ)
      rw [← hJ, div_le_iff₀ (by linarith)] at this
      exact this
    have e : (2 : ℝ) ^ R * (4 / 7) ^ J = Real.exp (R * Real.log 2 - J * ℓ) := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log two_pos, hℓ,
        Real.exp_log (by norm_num), div_eq_mul_inv (2 ^ R : ℝ), ← inv_pow, inv_div]
    rw [e, show z / 4 = Real.exp (-Real.log (4 / z)) by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
    exact Real.exp_le_exp.2 (by linarith)
  -- the voter
  have hvot : (n : ℝ) ^ 3 * (1 - ρ) ^ T ≤ z / 8 := by
    have h1 : (1 - ρ) ^ T ≤ Real.exp (-(ρ * T)) := by
      have := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ρ) T
      rwa [← Real.exp_nat_mul, show (T : ℝ) * -ρ = -(ρ * T) by ring] at this
    have h2 : Real.log (8 * (n : ℝ) ^ 3 / z) ≤ ρ * T := by
      have h3 : 8 * (n : ℝ) ^ 3 / z ≤ (2 * n / z) ^ 3 := by
        rw [div_pow, show (2 * (n : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 3 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_of_le_one hz.le hz1 (by norm_num))
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_pow, ← hL] at h4
      have h5 := mul_le_mul_of_nonneg_left hTB hρ0.le
      rw [show ρ * (3 / ρ * L) = 3 * L by field_simp] at h5
      push_cast at h4
      linarith
    have h6 : Real.exp (-(ρ * T)) ≤ z / (8 * (n : ℝ) ^ 3) := by
      refine (Real.exp_le_exp.2 (neg_le_neg h2)).trans_eq ?_
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    refine (mul_le_mul_of_nonneg_left (h1.trans h6) (by positivity)).trans_eq ?_
    have := hn0.ne'
    field_simp
  -- assembly
  set δ : List (Edge n) → ℝ := fun l => alphaSum q l + alphaSum q l.reverse + (z / 2 + failInd R l) with hδ
  have hδz : matchAvg n T δ ≤ z := by
    have h1 := matchAvg_alphaSum_le (n := n) q T hq hn
    rw [← hρ] at h1
    have h2 : matchAvg n T (fun l => alphaSum q l.reverse) = matchAvg n T (alphaSum q) :=
      matchAvg_reverse (alphaSum q)
    rw [hδ]
    simp only [matchAvg_add, matchAvg_const, h2]
    linarith
  have hmeas : ∀ σ : Fin T → Equiv.Perm (Fin n),
      MeasErrLe (q := q) (matchSched σ).get (δ (matchSched σ)) := fun σ =>
    measErrLe_matching hq hn _ (by linarith) (by linarith) (Nat.le_ceil _)
  exact ⟨sErrLe_matchLaw_of_forall δ (fun σ => sErrLe_two_of_measErrLe (hmeas σ)) hδz,
    parErrLe_matchLaw_of_forall δ (fun σ => parErrLe11_of_measErrLe (hmeas σ)) hδz⟩

end StrongKDesign

end
