import Designs.Weak.Relative.HigherMoments.ChainGap.WindowBound
import Designs.Weak.Relative.HigherMoments.Merging.WindowGap
import Designs.Weak.Relative.HigherMoments.TwoCopyControl.AnyGraph
import Misc.Designs.Sharpenings.GridStrongRel.RowSum
import Misc.Designs.Sharpenings.GridWeakThird.Defs

/-!
# The gap of a word of gates on a part of the sites

* `hsN_partition_window`: let `P` be a partition, and `W` a word on the sites of `S` that joins all sites of `S`. On matrices
  that the block twirls of `P` fix and that vanish once the blocks at `S` are joined, `W` contracts the squared norm by
  `2q/(q² + 1)`. For single sites and `S` equal to all sites this is `hsN_chanList_le_of_isWindow`.
* `hsN_region_jump`: let `W` be a word on the sites of `G ∪ S`. On matrices that the twirl of `G` fixes and the twirl of
  `G ∪ S` maps to zero, `W` contracts the squared norm by `δ`, if the weight `wt` of every nonempty part of `S` along
  `W^rev W` is at most `δ²`. The weight is a factor `2q/(q² + 1)` for each conflict. It is that of two copies.

The second theorem is for `q ≥ 3`, or `q = 2` and at most three copies, where the three-site bound holds.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign.GridK

open StrongDesign
open BlockEquilibration (eta zero_lt_eta eta_le_one)
open StrongDesign.GridWeak (wt)

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-! ## From many rounds to one word -/

omit [DecidableEq α] in
/-- The squared pairing is at most the product of the squared norms. -/
private theorem region_hsRe_sq_le (A B : MatA) : Rqc.hsRe A B ^ 2 ≤ hsN A * hsN B := by
  have h : |Rqc.hsRe A B| ≤ hsNorm A * hsNorm B := abs_re_trace_le A B
  rw [← hsNorm_sq A, ← hsNorm_sq B, ← mul_pow]
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- **Many rounds determine one word.** `E` is a conditional expectation that fixes `V`. If `m` rounds of `W`, `W^rev` and `E`
contract the squared norm of `V` by `C δ^(2m)` for every `m`, then `W` contracts it by `δ`. -/
theorem hsN_chanList_le_of_rounds {E : MatA →ₗ[ℂ] MatA} (hE : Rqc.IsCondExp E) (W : List (Edge n)) {δ C : ℝ} (hδ : 0 ≤ δ)
    {V : MatA} (hV : E V = V)
    (h : ∀ m : ℕ, hsN ((fun X => E (chanList t 0 α W.reverse (chanList t 0 α W X)))^[m] V) ≤ C * δ ^ (2 * m) * hsN V) :
    hsN (chanList t 0 α W V) ≤ δ * hsN V := by
  obtain ⟨f, hf⟩ : ∃ f : MatA → MatA, f = fun X => E (chanList t 0 α W.reverse (chanList t 0 α W X)) := ⟨_, rfl⟩
  have hfa : ∀ X, f X = E (chanList t 0 α W.reverse (chanList t 0 α W X)) := fun X => by rw [hf]
  have h' : ∀ m : ℕ, hsN (f^[m] V) ≤ C * δ ^ (2 * m) * hsN V := fun m => by
    subst hf
    exact h m
  have hfix : ∀ m : ℕ, E (f^[m] V) = f^[m] V := fun m => by
    cases m with
    | zero => exact hV
    | succ m => rw [Function.iterate_succ_apply', hfa, hE.idem]
  -- `f` is the square of the word on the range of `E`
  have hT : ∀ X Y : MatA, E X = X → Rqc.hsRe X (f Y) = Rqc.hsRe (chanList t 0 α W X) (chanList t 0 α W Y) := by
    intro X Y hX
    rw [hfa, ← Rqc.hsRe_condExp hE, hX, hsRe_chanList t α W.reverse, List.reverse_reverse]
  have hT' : ∀ X Y : MatA, E Y = Y → Rqc.hsRe (f X) Y = Rqc.hsRe (chanList t 0 α W X) (chanList t 0 α W Y) := by
    intro X Y hY
    rw [hfa, Rqc.hsRe_condExp hE, hY]
    exact (hsRe_chanList t α W _ _).symm
  have hpair : ∀ a b : ℕ, Rqc.hsRe (f^[a] V) (f^[b] V) = Rqc.hsRe V (f^[a + b] V) := by
    intro a
    induction a with
    | zero =>
      intro b
      show Rqc.hsRe V (f^[b] V) = Rqc.hsRe V (f^[0 + b] V)
      rw [Nat.zero_add]
    | succ a ih =>
      intro b
      have e : f (f^[b] V) = f^[b + 1] V := (Function.iterate_succ_apply' f b V).symm
      have e' : f^[a + 1] V = f (f^[a] V) := Function.iterate_succ_apply' f a V
      calc Rqc.hsRe (f^[a + 1] V) (f^[b] V) = Rqc.hsRe (f (f^[a] V)) (f^[b] V) := by rw [e']
        _ = Rqc.hsRe (f^[a] V) (f (f^[b] V)) := (hT' _ _ (hfix b)).trans (hT _ _ (hfix a)).symm
        _ = Rqc.hsRe (f^[a] V) (f^[b + 1] V) := by rw [e]
        _ = Rqc.hsRe V (f^[a + (b + 1)] V) := ih (b + 1)
        _ = Rqc.hsRe V (f^[a + 1 + b] V) := by rw [show a + (b + 1) = a + 1 + b by omega]
  have hsq : ∀ a : ℕ, hsN (f^[a] V) ^ 2 ≤ hsN V * hsN (f^[2 * a] V) := fun a => by
    have e : hsN (f^[a] V) = Rqc.hsRe V (f^[2 * a] V) := (hpair a a).trans (by rw [two_mul])
    rw [e]
    exact region_hsRe_sq_le t α _ _
  have h1 : hsN (f V) ≤ δ ^ 2 * hsN V := by
    rcases hδ.eq_or_lt with h0 | h0
    · have h2 := h' 1
      rw [Function.iterate_one, ← h0] at h2
      rw [← h0]
      simpa using h2
    · rcases (hsN_nonneg V).eq_or_lt with hx | hx
      · have h2 : hsN (f V) ≤ hsN V := by
          rw [hfa]
          exact (hsN_map_le hE _).trans ((hsN_chanList_le_hsN α _ _).trans (hsN_chanList_le_hsN α _ _))
        rw [← hx] at h2 ⊢
        rwa [mul_zero]
      · have key : hsN (f^[2 ^ 0] V) ≤ δ ^ 2 * hsN V := by
          refine le_mul_of_sq_le_mul_succ (y := fun r => hsN (f^[2 ^ r] V)) (C := C) (pow_pos h0 2) hx
            (fun r => hsN_nonneg _) (fun r => ?_) fun r => ?_
          · have h2 := hsq (2 ^ r)
            rw [← pow_succ' (2 : ℕ) r] at h2
            exact h2
          · have h2 := h' (2 ^ r)
            rw [pow_mul] at h2
            exact h2
        rwa [pow_zero, Function.iterate_one] at key
  have hM : hsN (chanList t 0 α W V) = Rqc.hsRe V (f V) := (hT V V hV).symm
  have h2 : hsN (chanList t 0 α W V) ^ 2 ≤ (δ * hsN V) ^ 2 := by
    rw [hM]
    refine (region_hsRe_sq_le t α _ _).trans ?_
    have h3 := mul_le_mul_of_nonneg_left h1 (hsN_nonneg V)
    linarith only [h3]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (mul_nonneg hδ (hsN_nonneg V)))

/-! ## Twirls of sets of sites -/

/-- A twirl inside `A` or away from `A` does not increase `‖E_A X‖²`. -/
private theorem hsN_region_region_le {A B : Finset (Fin n)} (h : Disjoint A B ∨ B ⊆ A) (X : MatA) :
    hsN (regionCE t 0 α A (regionCE t 0 α B X)) ≤ hsN (regionCE t 0 α A X) := by
  rcases h with h | h
  · have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t 0 α h) X
    simp only [LinearMap.comp_apply] at hc
    rw [hc]
    exact hsN_map_le (isCondExp_regionCE t 0 α B) _
  · exact (congrArg hsN (regionCE_regionCE_of_subset' α t 0 h X)).le

/-- The same for the twirls of several blocks. -/
private theorem hsN_region_partCE_le {A : Finset (Fin n)} {L : List (Finset (Fin n))}
    (h : ∀ B ∈ L, Disjoint A B ∨ B ⊆ A) (X : MatA) :
    hsN (regionCE t 0 α A (partCE t α L X)) ≤ hsN (regionCE t 0 α A X) := by
  induction L generalizing X with
  | nil => exact le_rfl
  | cons B L ih =>
    rw [siteTw_partCE_cons]
    exact (ih (fun C hC => h C (List.mem_cons_of_mem _ hC)) _).trans
      (hsN_region_region_le t α (h B List.mem_cons_self) X)

/-- A matrix that the twirls of the blocks fix is fixed by the twirl of a part of a block. -/
theorem regionCE_eq_self_of_partCE {P : List (Finset (Fin n))} (hP : ValidP P) {V : MatA} (hV : partCE t α P V = V)
    {B S : Finset (Fin n)} (hB : B ∈ P) (hS : S ⊆ B) : regionCE t 0 α S V = V := by
  have h := regionCE_partCE t α hP.1 hB hS V
  rwa [hV] at h

/-- **A maximum principle.** If a bound `m φ` of `K` improves at every place to `lam m φ` with `lam < 1` or to `b φ`,
then `b φ` is a bound. -/
private theorem region_le_of_max {ι : Type*} {s : Finset ι} {K φ : ι → ℝ} (hφ : ∀ A ∈ s, 0 < φ A) {lam b : ℝ}
    (hlam : lam < 1) (hb : 0 ≤ b) (h : ∀ m, 0 ≤ m → (∀ A ∈ s, K A ≤ m * φ A) →
      ∀ A ∈ s, K A ≤ lam * (m * φ A) ∨ K A ≤ b * φ A) : ∀ A ∈ s, K A ≤ b * φ A := by
  intro A₀ h₀
  by_contra hlt
  have hlt' : b * φ A₀ < K A₀ := not_le.1 hlt
  obtain ⟨A, hA, hmax⟩ := s.exists_max_image (fun A => K A / φ A) ⟨A₀, h₀⟩
  have h1 : b < K A / φ A := ((lt_div_iff₀ (hφ A₀ h₀)).2 hlt').trans_le (hmax A₀ h₀)
  have h2 : 0 < K A / φ A := hb.trans_lt h1
  have h3 := h (K A / φ A) h2.le (fun B hB => (div_le_iff₀ (hφ B hB)).1 (hmax B hB)) A hA
  have e : K A / φ A * φ A = K A := div_mul_cancel₀ _ (hφ A hA).ne'
  have h4 : 0 < K A := (mul_pos h2 (hφ A hA)).trans_eq e
  rw [e] at h3
  rcases h3 with h3 | h3
  · have h5 := mul_pos (sub_pos.2 hlam) h4
    linarith only [h3, h5]
  · exact absurd ((div_le_iff₀ (hφ A hA)).2 h3) (not_le.2 h1)

/-! ## The union of the blocks at a set -/

/-- The union of the blocks of `P` that meet `S`. -/
def joinSet (P : List (Finset (Fin n))) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => ∃ A ∈ P, x ∈ A ∧ ¬ Disjoint A S

theorem joinP_eq (P : List (Finset (Fin n))) (S : Finset (Fin n)) :
    joinP P S = joinSet P S :: P.filter fun A => Disjoint A S := rfl

theorem mem_joinSet {P : List (Finset (Fin n))} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ joinSet P S ↔ ∃ A ∈ P, x ∈ A ∧ ¬ Disjoint A S := by
  unfold joinSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

theorem subset_joinSet {P : List (Finset (Fin n))} (hP : ValidP P) (S : Finset (Fin n)) : S ⊆ joinSet P S :=
  fun x hx => by
    obtain ⟨A, hA, hxA⟩ := hP.2 x
    exact mem_joinSet.2 ⟨A, hA, hxA, fun h => Finset.disjoint_left.1 h hxA hx⟩

/-- A block that does not meet `S` is disjoint from the union of the blocks that do. -/
theorem disjoint_joinSet {P : List (Finset (Fin n))} (hP : ValidP P) {S B : Finset (Fin n)} (hB : B ∈ P)
    (h : Disjoint B S) : Disjoint (joinSet P S) B := by
  rw [Finset.disjoint_left]
  intro x hx hxB
  obtain ⟨A, hA, hxA, hAS⟩ := mem_joinSet.1 hx
  have hAB : A = B := by
    by_contra hne
    exact Finset.disjoint_left.1 (hP.disjoint_of_ne hA hB hne) hxA hxB
  exact hAS (by rw [hAB]; exact h)

theorem disjoint_or_subset_joinSet {P : List (Finset (Fin n))} (hP : ValidP P) {S B : Finset (Fin n)} (hB : B ∈ P) :
    Disjoint (joinSet P S) B ∨ B ⊆ joinSet P S := by
  by_cases h : Disjoint B S
  · exact Or.inl (disjoint_joinSet hP hB h)
  · exact Or.inr fun x hx => mem_joinSet.2 ⟨B, hB, hx, h⟩

/-- On matrices that the twirls of the blocks fix, joining the blocks at `S` is the twirl of their union. -/
theorem partCE_joinP_eq {P : List (Finset (Fin n))} (hP : ValidP P) {S : Finset (Fin n)} {V : MatA}
    (hV : partCE t α P V = V) : partCE t α (joinP P S) V = regionCE t 0 α (joinSet P S) V := by
  have h1 : ∀ B ∈ (P.filter fun A => Disjoint A S), B ∈ P ∧ Disjoint B S := fun B hB =>
    ⟨(List.mem_filter.1 hB).1, by simpa using (List.mem_filter.1 hB).2⟩
  have h2 : partCE t α (P.filter fun A => Disjoint A S) V = V := BrickWalls.partCE_eq_self t α fun B hB =>
    regionCE_eq_self_of_partCE t α hP hV (h1 B hB).1 (Finset.Subset.refl B)
  rw [joinP_eq, siteTw_partCE_cons,
    siteTw_regionCE_partCE_comm t α (fun B hB => disjoint_joinSet hP (h1 B hB).1 (h1 B hB).2), h2]

/-- A proper part of the union of the blocks at `S` cuts a gate of `W` or a block. -/
private theorem conflict_or_block {P : List (Finset (Fin n))} (hP : ValidP P) {S : Finset (Fin n)} {W : List (Edge n)}
    (hW : ∀ e ∈ W, e.1.1 ∈ S ∧ e.1.2 ∈ S) (hc : ∀ A ⊆ S, A.Nonempty → A ≠ S → ∃ e ∈ W, IsConflict A e)
    {A : Finset (Fin n)} (hA : A ⊆ joinSet P S) (hA0 : A.Nonempty) (hAT : A ≠ joinSet P S) :
    (∃ e ∈ W, IsConflict A e) ∨ ∃ B ∈ P, ∃ x ∈ A, ∃ y ∈ joinSet P S, y ∉ A ∧ x ∈ B ∧ y ∈ B := by
  by_cases h0 : (A ∩ S).Nonempty
  · by_cases h1 : A ∩ S = S
    · right
      have hSA : ∀ x ∈ S, x ∈ A := fun x hx => by
        rw [← h1] at hx
        exact (Finset.mem_inter.1 hx).1
      have h2 : ∃ y ∈ joinSet P S, y ∉ A := by
        by_contra h
        exact hAT (Finset.Subset.antisymm hA fun y hy => by_contra fun hyA => h ⟨y, hy, hyA⟩)
      obtain ⟨y, hy, hyA⟩ := h2
      obtain ⟨B, hB, hyB, hBS⟩ := mem_joinSet.1 hy
      obtain ⟨x, hxB, hxS⟩ := Finset.not_disjoint_iff.1 hBS
      exact ⟨B, hB, x, hSA x hxS, y, hy, hyA, hxB, hyB⟩
    · left
      obtain ⟨e, he, hconf⟩ := hc (A ∩ S) Finset.inter_subset_right h0 h1
      obtain ⟨k1, k2⟩ := hW e he
      refine ⟨e, he, ?_⟩
      rcases hconf with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨(Finset.mem_inter.1 h2).1, fun h => h3 (Finset.mem_inter.2 ⟨h, k2⟩)⟩
      · exact Or.inr ⟨fun h => h2 (Finset.mem_inter.2 ⟨h, k1⟩), (Finset.mem_inter.1 h3).1⟩
  · right
    obtain ⟨x, hx⟩ := hA0
    obtain ⟨B, hB, hxB, hBS⟩ := mem_joinSet.1 (hA hx)
    obtain ⟨y, hyB, hyS⟩ := Finset.not_disjoint_iff.1 hBS
    exact ⟨B, hB, x, hx, y, subset_joinSet hP S hyS, fun hyA => h0 ⟨y, Finset.mem_inter.2 ⟨hyA, hyS⟩⟩, hxB, hyB⟩

/-! ## One round between the blocks of a partition -/

/-- `BlockWeight.norm_sq_gate_le` with the bound only for the two sets that occur. -/
private theorem norm_sq_gate_le_of_weight {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [DecidableEq ι]
    {P : Finset ι → V →ₗ[ℂ] V} {lam : ℝ} {φ : ℕ → ℝ} (w : BlockWeight P lam φ) (h : RegionProj P) {c : ℝ} (hc : 0 ≤ c)
    {v : V} {A : Finset ι} {x y : ι} (hx : x ∈ A) (hy : y ∉ A) (h1 : ‖P (insert y A) v‖ ^ 2 ≤ c * φ (A.card + 1))
    (h2 : 2 ≤ A.card → ‖P (A.erase x) v‖ ^ 2 ≤ c * φ (A.card - 1)) :
    ‖P A (P {x, y} v)‖ ^ 2 ≤ lam * (c * φ A.card) := by
  have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨x, hx⟩
  rcases hcard.eq_or_lt with h3 | h3
  · have hAx : A = {x} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h3.symm
      rw [hz, Finset.mem_singleton] at hx
      rw [hz, hx]
    subst hAx
    rw [Finset.card_singleton, Finset.pair_comm y x] at h1
    have h1' : ‖P {x, y} v‖ ^ 2 ≤ c * φ 2 := h1
    rw [h.fix (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y})), Finset.card_singleton]
    have h4 := mul_le_mul_of_nonneg_left w.one hc
    linarith only [h1', h4]
  · obtain ⟨b, hb0, hb1, hb, hφ⟩ := w.gate A.card h3
    have h4 := h.norm_sq_gate_le hx hy hb0 hb v
    have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hb1)
    have h6 := mul_le_mul_of_nonneg_left (h2 h3) hb0
    have h7 := mul_le_mul_of_nonneg_left hφ hc
    linarith only [h4, h5, h6, h7]

/-- A pair `x ∈ A`, `y ∉ A` of sites of `T` improves a bound for the parts of `T` by the factor `lam`. -/
private theorem hsN_region_pair_le (hq : 2 ≤ q) {lam : ℝ} {φ : ℕ → ℝ}
    (w : BlockWeight (regionOp (n := n) (q := q) t 0 α) lam φ) {T : Finset (Fin n)} {c : ℝ} (hc : 0 ≤ c) {X : MatA}
    (hX : ∀ A ⊆ T, A.Nonempty → hsN (regionCE t 0 α A X) ≤ c * φ A.card) {A : Finset (Fin n)} (hA : A ⊆ T)
    {x y : Fin n} (hx : x ∈ A) (hy : y ∉ A) (hyT : y ∈ T) :
    hsN (regionCE t 0 α A (regionCE t 0 α {x, y} X)) ≤ lam * (c * φ A.card) := by
  rw [← norm_sq_regionOp_regionOp]
  refine norm_sq_gate_le_of_weight w (regionProj_regionOp (n := n) (q := q) t 0 α hq) hc hx hy ?_ fun h2 => ?_
  · rw [norm_sq_regionOp, ← Finset.card_insert_of_notMem hy]
    exact hX _ (Finset.insert_subset hyT hA) (Finset.insert_nonempty _ _)
  · rw [norm_sq_regionOp, ← Finset.card_erase_of_mem hx]
    exact hX _ ((Finset.erase_subset x A).trans hA) (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hx]; omega))

/-- A word on the sites of `T` keeps a bound for the parts of `T`, and improves it at the sets that a gate cuts. Without
such a gate the value does not increase. -/
private theorem hsN_region_word_le (hq : 2 ≤ q) {lam : ℝ} {φ : ℕ → ℝ} (hlam1 : lam ≤ 1)
    (w : BlockWeight (regionOp (n := n) (q := q) t 0 α) lam φ) {T : Finset (Fin n)} {c : ℝ} (hc : 0 ≤ c) {X : MatA}
    (hX : ∀ A ⊆ T, A.Nonempty → hsN (regionCE t 0 α A X) ≤ c * φ A.card) (l : List (Edge n))
    (hl : ∀ e ∈ l, e.1.1 ∈ T ∧ e.1.2 ∈ T) : ∀ A ⊆ T, A.Nonempty →
      hsN (regionCE t 0 α A (chanList t 0 α l X)) ≤ c * φ A.card ∧
      ((∃ e ∈ l, IsConflict A e) → hsN (regionCE t 0 α A (chanList t 0 α l X)) ≤ lam * (c * φ A.card)) ∧
      ((∀ e ∈ l, ¬ IsConflict A e) → hsN (regionCE t 0 α A (chanList t 0 α l X)) ≤ hsN (regionCE t 0 α A X)) := by
  induction l using List.reverseRecOn with
  | nil => exact fun A hA hA0 => ⟨hX A hA hA0, fun ⟨e, he, _⟩ => absurd he List.not_mem_nil, fun _ => le_rfl⟩
  | append_singleton l e ih =>
    have ih := ih fun f hf => hl f (List.mem_append_left _ hf)
    obtain ⟨k1, k2⟩ := hl e (List.mem_append_right _ (List.mem_singleton_self e))
    intro A hA hA0
    rw [chanList_append, chanList_cons, chanList_nil]
    by_cases he : IsConflict A e
    · have h1 : hsN (regionCE t 0 α A (gateCE t 0 α e (chanList t 0 α l X))) ≤ lam * (c * φ A.card) := by
        have hb : ∀ B ⊆ T, B.Nonempty → hsN (regionCE t 0 α B (chanList t 0 α l X)) ≤ c * φ B.card :=
          fun B hB hB0 => (ih B hB hB0).1
        rw [gateCE_eq_regionCE_pair]
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hsN_region_pair_le t α hq w hc hb hA h1 h2 k2
        · rw [Finset.pair_comm e.1.1 e.1.2]
          exact hsN_region_pair_le t α hq w hc hb hA h2 h1 k1
      refine ⟨h1.trans (mul_le_of_le_one_left (mul_nonneg hc (w.pos _).le) hlam1), fun _ => h1, fun h => ?_⟩
      exact absurd he (h e (List.mem_append_right _ (List.mem_singleton_self e)))
    · have h1 := hsN_regionCE_gateCE_le he (chanList t 0 α l X)
      obtain ⟨i1, i2, i3⟩ := ih A hA hA0
      refine ⟨h1.trans i1, ?_, fun h => h1.trans (i3 fun f hf => h f (List.mem_append_left _ hf))⟩
      rintro ⟨f, hf, hfA⟩
      rcases List.mem_append.1 hf with h' | h'
      · exact h1.trans (i2 ⟨f, h', hfA⟩)
      · rw [List.mem_singleton.1 h'] at hfA
        exact absurd hfA he

/-- **One round.** `W`, the reversed word and the twirls of the blocks improve a bound for the parts of `T` by `lam²`. -/
private theorem partition_round (hq : 2 ≤ q) {lam : ℝ} {φ : ℕ → ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (w : BlockWeight (regionOp (n := n) (q := q) t 0 α) lam φ) {P : List (Finset (Fin n))} (hP : ValidP P)
    {T : Finset (Fin n)} (hblk : ∀ B ∈ P, Disjoint T B ∨ B ⊆ T) {W : List (Edge n)}
    (hW : ∀ e ∈ W, e.1.1 ∈ T ∧ e.1.2 ∈ T)
    (hgeo : ∀ A ⊆ T, A.Nonempty → A ≠ T →
      (∃ e ∈ W, IsConflict A e) ∨ ∃ B ∈ P, ∃ x ∈ A, ∃ y ∈ T, y ∉ A ∧ x ∈ B ∧ y ∈ B)
    {c : ℝ} (hc : 0 ≤ c) {X : MatA} (hX : partCE t α P X = X) (hX0 : hsN (regionCE t 0 α T X) = 0)
    (hb : ∀ A ⊆ T, A.Nonempty → hsN (regionCE t 0 α A X) ≤ c * φ A.card) {Y : MatA}
    (hY : Y = partCE t α P (chanList t 0 α W.reverse (chanList t 0 α W X))) :
    partCE t α P Y = Y ∧ hsN (regionCE t 0 α T Y) = 0 ∧
      ∀ A ⊆ T, A.Nonempty → hsN (regionCE t 0 α A Y) ≤ lam ^ 2 * c * φ A.card := by
  have hWr : ∀ e ∈ W.reverse, e.1.1 ∈ T ∧ e.1.2 ∈ T := fun e he => hW e (List.mem_reverse.1 he)
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = chanList t 0 α W X := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = chanList t 0 α W.reverse X₁ := ⟨_, rfl⟩
  rw [← hX₁, ← hX₂] at hY
  have h1T : hsN (regionCE t 0 α T X₁) = 0 := by rw [hX₁, BrickWalls.regionCE_chanList_of_inside t α hW, hX0]
  have h2T : hsN (regionCE t 0 α T X₂) = 0 := by rw [hX₂, BrickWalls.regionCE_chanList_of_inside t α hWr, h1T]
  have hlc : 0 ≤ lam * c := mul_nonneg hlam0.le hc
  -- after `W`
  have b1 : ∀ A ⊆ T, A.Nonempty → hsN (regionCE t 0 α A X₁) ≤ lam * c * φ A.card := by
    intro A hA hA0
    by_cases hAT : A = T
    · rw [hAT, h1T]
      exact mul_nonneg hlc (w.pos _).le
    · obtain ⟨-, l2, l3⟩ := hsN_region_word_le t α hq hlam1.le w hc hb W hW A hA hA0
      rw [← hX₁] at l2 l3
      rw [mul_assoc]
      by_cases hcon : ∃ e ∈ W, IsConflict A e
      · exact l2 hcon
      · obtain ⟨B, hB, x, hx, y, hy, hyA, hxB, hyB⟩ := (hgeo A hA hA0 hAT).resolve_left hcon
        have hfix : regionCE t 0 α {x, y} X = X := regionCE_eq_self_of_partCE t α hP hX hB
          (Finset.insert_subset hxB (Finset.singleton_subset_iff.2 hyB))
        have h2 := hsN_region_pair_le t α hq w hc hb hA hx hyA hy
        rw [hfix] at h2
        exact (l3 fun e he h => hcon ⟨e, he, h⟩).trans h2
  -- after the reversed word
  have b2 : ∀ A ⊆ T, A.Nonempty → (∃ e ∈ W, IsConflict A e) →
      hsN (regionCE t 0 α A X₂) ≤ lam ^ 2 * c * φ A.card := by
    rintro A hA hA0 ⟨e, he, hcon⟩
    have l2 := (hsN_region_word_le t α hq hlam1.le w hlc b1 W.reverse hWr A hA hA0).2.1
      ⟨e, List.mem_reverse.2 he, hcon⟩
    rw [← hX₂] at l2
    exact l2.trans (le_of_eq (by ring))
  have hYfix : partCE t α P Y = Y := by rw [hY, (isCondExp_partCE t α hP.1).idem]
  have hYT : hsN (regionCE t 0 α T Y) = 0 := by
    refine le_antisymm ?_ (hsN_nonneg _)
    rw [hY, ← h2T]
    exact hsN_region_partCE_le t α hblk X₂
  have hs : ∀ A, A ∈ T.powerset.erase ∅ ↔ A ⊆ T ∧ A.Nonempty := fun A => by
    rw [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]
  have hb0 : 0 ≤ lam ^ 2 * c := mul_nonneg (sq_nonneg lam) hc
  -- after the twirls of the blocks
  have main : ∀ m : ℝ, 0 ≤ m → (∀ A ∈ T.powerset.erase ∅, hsN (regionCE t 0 α A Y) ≤ m * φ A.card) →
      ∀ A ∈ T.powerset.erase ∅, hsN (regionCE t 0 α A Y) ≤ lam * (m * φ A.card) ∨
        hsN (regionCE t 0 α A Y) ≤ lam ^ 2 * c * φ A.card := by
    intro m hm hmb A hA
    obtain ⟨hA, hA0⟩ := (hs A).1 hA
    by_cases hAT : A = T
    · right
      rw [hAT, hYT]
      exact mul_nonneg hb0 (w.pos _).le
    by_cases hu : ∀ B ∈ P, Disjoint A B ∨ B ⊆ A
    · right
      have hcon : ∃ e ∈ W, IsConflict A e := by
        refine (hgeo A hA hA0 hAT).resolve_right ?_
        rintro ⟨B, hB, x, hx, y, -, hyA, hxB, hyB⟩
        rcases hu B hB with h | h
        · exact Finset.disjoint_left.1 h hx hxB
        · exact hyA (h hyB)
      rw [hY]
      exact (hsN_region_partCE_le t α hu X₂).trans (b2 A hA hA0 hcon)
    · left
      obtain ⟨B, hB, h1, h2⟩ : ∃ B ∈ P, ¬ Disjoint A B ∧ ¬ B ⊆ A := by
        by_contra h
        exact hu fun B hB => by_contra fun h' => h ⟨B, hB, fun k => h' (Or.inl k), fun k => h' (Or.inr k)⟩
      obtain ⟨x, hx, hxB⟩ := Finset.not_disjoint_iff.1 h1
      obtain ⟨y, hyB, hyA⟩ := Finset.not_subset.1 h2
      have hBT : B ⊆ T := (hblk B hB).resolve_left fun h => Finset.disjoint_left.1 h (hA hx) hxB
      have hfix : regionCE t 0 α {x, y} Y = Y := regionCE_eq_self_of_partCE t α hP hYfix hB
        (Finset.insert_subset hxB (Finset.singleton_subset_iff.2 hyB))
      have h3 := hsN_region_pair_le t α hq w hm (fun C hC hC0 => hmb C ((hs C).2 ⟨hC, hC0⟩)) hA hx hyA (hBT hyB)
      rwa [hfix] at h3
  exact ⟨hYfix, hYT, fun A hA hA0 => region_le_of_max (s := T.powerset.erase ∅)
    (K := fun A => hsN (regionCE t 0 α A Y)) (φ := fun A => φ A.card) (fun A _ => w.pos _) hlam1 hb0 main A
    ((hs A).2 ⟨hA, hA0⟩)⟩

private theorem eta_cast_lt_one (hq : 2 ≤ q) : 0 < eta (q : ℝ) ∧ eta (q : ℝ) < 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨zero_lt_eta (by linarith only [hq2]), ?_⟩
  unfold eta
  rw [div_lt_one (by positivity)]
  nlinarith only [hq2]

/-- **One window between the blocks of a partition.** The gates of `W` are on `S`, and one of them is in conflict with every
proper nonempty part of `S`. Then `W` contracts the squared norm by `2q/(q² + 1)` on matrices that the block twirls of `P` fix
and the twirl of `P` with the blocks at `S` joined maps to zero. The number of copies is arbitrary. -/
theorem hsN_partition_window (hq : 2 ≤ q) {P : List (Finset (Fin n))} (hP : ValidP P) {S : Finset (Fin n)}
    {W : List (Edge n)} (hW : ∀ e ∈ W, e.1.1 ∈ S ∧ e.1.2 ∈ S)
    (hc : ∀ A ⊆ S, A.Nonempty → A ≠ S → ∃ e ∈ W, IsConflict A e) {V : MatA} (hV : partCE t α P V = V)
    (hV0 : partCE t α (joinP P S) V = 0) : hsN (chanList t 0 α W V) ≤ eta q * hsN V := by
  obtain ⟨hr0, hr1⟩ := eta_cast_lt_one (q := q) hq
  have hT0 : hsN (regionCE t 0 α (joinSet P S) V) = 0 := by
    rw [← partCE_joinP_eq t α hP hV, hV0]
    simp [hsN]
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hxS⟩
  · have e : joinSet P S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨A, -, -, h⟩ := mem_joinSet.1 hx
      exact h (by rw [hS]; exact Finset.disjoint_empty_right A)
    rw [e, regionCE_empty, LinearMap.id_apply] at hT0
    have h1 := hsN_chanList_le_hsN α W V
    rw [hT0] at h1 ⊢
    rwa [mul_zero]
  · obtain ⟨φ, w⟩ := exists_blockWeight n t 0 α hq
    obtain ⟨C, hC, hb⟩ := exists_blockBound w.pos V
    have hST := subset_joinSet hP S
    obtain ⟨f, hf⟩ : ∃ f : MatA → MatA,
      f = fun X => partCE t α P (chanList t 0 α W.reverse (chanList t 0 α W X)) := ⟨_, rfl⟩
    have hfa : ∀ X, f X = partCE t α P (chanList t 0 α W.reverse (chanList t 0 α W X)) := fun X => by rw [hf]
    have key : ∀ m : ℕ, partCE t α P (f^[m] V) = f^[m] V ∧ hsN (regionCE t 0 α (joinSet P S) (f^[m] V)) = 0 ∧
        ∀ A ⊆ joinSet P S, A.Nonempty →
          hsN (regionCE t 0 α A (f^[m] V)) ≤ eta (q : ℝ) ^ (2 * m) * (C * hsN V) * φ A.card := by
      intro m
      induction m with
      | zero =>
        refine ⟨hV, hT0, fun A _ hA => ?_⟩
        rw [Nat.mul_zero, pow_zero, one_mul]
        exact hb A hA
      | succ m ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        have e : f^[m + 1] V = partCE t α P (chanList t 0 α W.reverse (chanList t 0 α W (f^[m] V))) := by
          rw [Function.iterate_succ_apply', hfa]
        obtain ⟨r1, r2, r3⟩ := partition_round t α hq (lam := eta (q : ℝ)) hr0 hr1 w hP
          (fun B hB => disjoint_or_subset_joinSet hP hB) (fun e he => ⟨hST (hW e he).1, hST (hW e he).2⟩)
          (fun A hA hA0 hAT => conflict_or_block hP hW hc hA hA0 hAT)
          (mul_nonneg (pow_nonneg hr0.le (2 * m)) (mul_nonneg hC (hsN_nonneg V))) i1 i2 i3 e
        refine ⟨r1, r2, fun A hA hA0 => (r3 A hA hA0).trans (le_of_eq ?_)⟩
        rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
        ring
    have main : ∀ m : ℕ, hsN (f^[m] V) ≤ C * φ 1 * eta (q : ℝ) ^ (2 * m) * hsN V := fun m => by
      obtain ⟨k1, -, k3⟩ := key m
      obtain ⟨B, hB, hxB⟩ := hP.2 x
      have h1 := k3 {x} (Finset.singleton_subset_iff.2 (hST hxS)) (Finset.singleton_nonempty x)
      rw [regionCE_eq_self_of_partCE t α hP k1 hB (Finset.singleton_subset_iff.2 hxB), Finset.card_singleton] at h1
      exact h1.trans (le_of_eq (by ring))
    refine hsN_chanList_le_of_rounds t α (isCondExp_partCE t α hP.1) W (C := C * φ 1) hr0.le hV fun m => ?_
    subst hf
    exact main m

/-! ## The rule of two copies -/

/-- `[a] = q^a - q^(-a)`, the weight of a block of `a` sites. -/
def qWeight (q a : ℕ) : ℝ := (q : ℝ) ^ a - 1 / (q : ℝ) ^ a

private theorem qWeight_zero (q : ℕ) : qWeight q 0 = 0 := by
  unfold qWeight
  rw [pow_zero, div_one, sub_self]

private theorem qWeight_eq (hq : 2 ≤ q) (a : ℕ) : qWeight q a = (((q : ℝ) ^ a) ^ 2 - 1) / (q : ℝ) ^ a := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hz : (q : ℝ) ^ a ≠ 0 := (pow_pos hq0 a).ne'
  unfold qWeight
  rw [eq_div_iff hz, sub_mul, div_mul_cancel₀ _ hz, ← pow_two]

private theorem qWeight_nonneg (hq : 2 ≤ q) (a : ℕ) : 0 ≤ qWeight q a := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ a := one_le_pow₀ hq1
  unfold qWeight
  exact sub_nonneg.2 (((div_le_one (by linarith only [h1])).2 h1).trans h1)

private theorem qWeight_one_pos (hq : 2 ≤ q) : 0 < qWeight q 1 := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  rw [qWeight_eq hq, pow_one]
  exact div_pos (by nlinarith only [hq2]) hq0

private theorem qWeight_one (hq : 2 ≤ q) : qWeight q 1 = (q : ℝ) / ((q : ℝ) ^ 2 + 1) * qWeight q 2 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [qWeight_eq hq, qWeight_eq hq, pow_one, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The two numbers of the one-gate inequality for a block of `m + 1` sites. -/
private theorem qWeight_succ_mul (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    qWeight q (m + 1) * (1 - cornerSq ((q : ℝ) ^ 2) m) = (q : ℝ) / ((q : ℝ) ^ 2 + 1) * qWeight q (m + 1 + 1) ∧
      qWeight q (m + 1) * cornerSq ((q : ℝ) ^ 2) m = (q : ℝ) / ((q : ℝ) ^ 2 + 1) * qWeight q m := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have ha : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hq2]
  have hz : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq0 m
  obtain ⟨-, p2, -, p4, -⟩ := values_pos ha hm
  have ey : ((q : ℝ) ^ 2) ^ m = ((q : ℝ) ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have e1 : (q : ℝ) ^ (m + 1) = (q : ℝ) ^ m * q := pow_succ _ _
  have e2 : (q : ℝ) ^ (m + 1 + 1) = (q : ℝ) ^ m * q * q := by rw [pow_succ, pow_succ]
  rw [ey] at p4
  constructor
  · rw [qWeight_eq hq (m + 1), qWeight_eq hq (m + 1 + 1), one_sub_cornerSq ha hm, ey, e2, e1]
    generalize (q : ℝ) ^ m = z at hz p4 ⊢
    have d1 : z * q * ((((q : ℝ) ^ 2) ^ 2 - 1) * ((q : ℝ) ^ 2 * z ^ 2 - 1)) ≠ 0 :=
      (mul_pos (mul_pos hz hq0) (mul_pos p2 p4)).ne'
    have d2 : ((q : ℝ) ^ 2 + 1) * (z * q * q) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff d1 d2]
    ring
  · have ec : cornerSq ((q : ℝ) ^ 2) m = (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - 1) * (((q : ℝ) ^ m) ^ 2 - 1) /
        ((((q : ℝ) ^ 2) ^ 2 - 1) * ((q : ℝ) ^ 2 * ((q : ℝ) ^ m) ^ 2 - 1)) := by
      unfold cornerSq
      rw [pow_succ' ((q : ℝ) ^ 2) m, ey]
    rw [qWeight_eq hq (m + 1), qWeight_eq hq m, ec, e1]
    generalize (q : ℝ) ^ m = z at hz p4 ⊢
    have d1 : z * q * ((((q : ℝ) ^ 2) ^ 2 - 1) * ((q : ℝ) ^ 2 * z ^ 2 - 1)) ≠ 0 :=
      (mul_pos (mul_pos hz hq0) (mul_pos p2 p4)).ne'
    have d2 : ((q : ℝ) ^ 2 + 1) * z ≠ 0 := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff d1 d2]
    ring

/-- One gate at the boundary of a block: the rule of two copies as an inequality. -/
theorem qWeight_mul_hsN_gate_le (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3) {A : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ A) (hy : y ∉ A) (V : MatA) :
    qWeight q A.card * hsN (regionCE t 0 α A (regionCE t 0 α {x, y} V)) ≤
      (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (qWeight q (insert y A).card * hsN (regionCE t 0 α (insert y A) V) +
        qWeight q (A.erase x).card * hsN (regionCE t 0 α (A.erase x) V)) := by
  have hcard : 1 ≤ A.card := Finset.card_pos.2 ⟨x, hx⟩
  rcases hcard.eq_or_lt with h1 | h1
  · have hAx : A = {x} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1.symm
      rw [hz, Finset.mem_singleton] at hx
      rw [hz, hx]
    subst hAx
    have c1 : (insert y {x} : Finset (Fin n)).card = 2 := by
      rw [Finset.card_insert_of_notMem hy, Finset.card_singleton]
    have c2 : (({x} : Finset (Fin n)).erase x).card = 0 := by simp
    rw [siteTw_regionCE_subset_fix α t 0 (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x {y})), c1, c2,
      Finset.card_singleton, Finset.pair_comm y x, qWeight_zero, qWeight_one hq]
    exact le_of_eq (by ring)
  · obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have ha : (1 : ℝ) < (q : ℝ) ^ 2 := by nlinarith only [hq2]
    have h3 : PathGap.ThreeSiteBound q (t + 0) := threeSiteBound_of (k := t + 0) hqt
    have hb : BlockSq (regionOp (n := n) (q := q) t 0 α) 1 1 (A.card - 1) (cornerSq ((q : ℝ) ^ 2) m) := by
      rw [hm, Nat.add_sub_cancel]
      exact blockSq_regionOp_of_threeSiteBound t 0 α hq h3 hm1
    have h2 := (regionProj_regionOp (n := n) (q := q) t 0 α hq).norm_sq_gate_le hx hy (cornerSq_nonneg ha m) hb
      (Rqc.vecE V)
    rw [norm_sq_regionOp_regionOp, norm_sq_regionOp, norm_sq_regionOp] at h2
    obtain ⟨i1, i2⟩ := qWeight_succ_mul hq hm1
    have h5 := mul_le_mul_of_nonneg_left h2 (qWeight_nonneg hq (m + 1))
    rw [Finset.card_insert_of_notMem hy, Finset.card_erase_of_mem hx, hm, Nat.add_sub_cancel]
    refine h5.trans (le_of_eq ?_)
    linear_combination hsN (regionCE t 0 α (insert y A) V) * i1 + hsN (regionCE t 0 α (A.erase x) V) * i2

/-- The same for a gate, with the two sets in the form of `gateAct`. -/
private theorem qWeight_mul_hsN_gateCE_le (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3) {A : Finset (Fin n)} {e : Edge n}
    (he : IsConflict A e) (V : MatA) :
    qWeight q A.card * hsN (regionCE t 0 α A (gateCE t 0 α e V)) ≤ eta (q : ℝ) / 2 *
      (qWeight q (insert e.1.1 (insert e.1.2 A)).card * hsN (regionCE t 0 α (insert e.1.1 (insert e.1.2 A)) V) +
        qWeight q ((A.erase e.1.1).erase e.1.2).card *
          hsN (regionCE t 0 α ((A.erase e.1.1).erase e.1.2) V)) := by
  have h0 : eta (q : ℝ) / 2 = (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
    unfold eta
    ring
  rw [h0, gateCE_eq_regionCE_pair]
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : insert e.1.1 (insert e.1.2 A) = insert e.1.2 A :=
      Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)
    have e2 : (A.erase e.1.1).erase e.1.2 = A.erase e.1.1 :=
      Finset.erase_eq_of_notMem fun h => h2 (Finset.mem_of_mem_erase h)
    rw [e1, e2]
    exact qWeight_mul_hsN_gate_le t α hq hqt h1 h2 V
  · have e1 : insert e.1.1 (insert e.1.2 A) = insert e.1.1 A := by rw [Finset.insert_eq_of_mem h2]
    have e2 : (A.erase e.1.1).erase e.1.2 = A.erase e.1.2 := by rw [Finset.erase_eq_of_notMem h1]
    rw [e1, e2, Finset.pair_comm e.1.1 e.1.2]
    exact qWeight_mul_hsN_gate_le t α hq hqt h2 h1 V

/-- One gate keeps a bound by a function `F` of the sets, if `F` follows the rule `gateAct` of two copies. The second
statement is for the complement in `R`. -/
private theorem qWeight_step (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3) {R : Finset (Fin n)} {e : Edge n}
    (he : e.1.1 ∈ R ∧ e.1.2 ∈ R) {V : MatA} {b : ℝ} (F : Finset (Fin n) → ℝ) {A : Finset (Fin n)} (hA : A ⊆ R) :
    ((∀ B ⊆ R, qWeight q B.card * hsN (regionCE t 0 α B V) ≤ F B * b) →
      qWeight q A.card * hsN (regionCE t 0 α A (gateCE t 0 α e V)) ≤
        WeakRelativeLower.gateAct (q : ℝ) e F A * b) ∧
    ((∀ B ⊆ R, qWeight q B.card * hsN (regionCE t 0 α B V) ≤ F (R \ B) * b) →
      qWeight q A.card * hsN (regionCE t 0 α A (gateCE t 0 α e V)) ≤
        WeakRelativeLower.gateAct (q : ℝ) e F (R \ A) * b) := by
  have hU : insert e.1.1 (insert e.1.2 A) ⊆ R := Finset.insert_subset he.1 (Finset.insert_subset he.2 hA)
  have hD : (A.erase e.1.1).erase e.1.2 ⊆ R :=
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hA
  have hr : 0 ≤ eta (q : ℝ) / 2 := div_nonneg (eta_cast_lt_one hq).1.le zero_le_two
  by_cases hc : IsConflict A e
  · have h0 := qWeight_mul_hsN_gateCE_le t α hq hqt hc V
    have hc' : IsConflict (R \ A) e := by
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨fun h => (Finset.mem_sdiff.1 h).2 h1, Finset.mem_sdiff.2 ⟨he.2, h2⟩⟩
      · exact Or.inl ⟨Finset.mem_sdiff.2 ⟨he.1, h1⟩, fun h => (Finset.mem_sdiff.1 h).2 h2⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [GridSharp.gateAct_of_conflict _ hc]
      have h3 := mul_le_mul_of_nonneg_left (add_le_add (h _ hU) (h _ hD)) hr
      linarith only [h0, h3]
    · have s1 : insert e.1.1 (insert e.1.2 (R \ A)) = R \ ((A.erase e.1.1).erase e.1.2) := by
        ext i
        have a1 : i = e.1.1 → i ∈ R := fun h => by rw [h]; exact he.1
        have a2 : i = e.1.2 → i ∈ R := fun h => by rw [h]; exact he.2
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, ne_eq]
        tauto
      have s2 : ((R \ A).erase e.1.1).erase e.1.2 = R \ insert e.1.1 (insert e.1.2 A) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, ne_eq]
        tauto
      rw [GridSharp.gateAct_of_conflict _ hc', s1, s2]
      have h3 := mul_le_mul_of_nonneg_left (add_le_add (h _ hU) (h _ hD)) hr
      linarith only [h0, h3]
  · have h0 := mul_le_mul_of_nonneg_left (hsN_regionCE_gateCE_le hc V) (qWeight_nonneg hq A.card)
    have hc' : ¬ IsConflict (R \ A) e := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hc (Or.inr ⟨(Finset.mem_sdiff.1 h1).2, by_contra fun h => h2 (Finset.mem_sdiff.2 ⟨he.2, h⟩)⟩)
      · exact hc (Or.inl ⟨by_contra fun h => h1 (Finset.mem_sdiff.2 ⟨he.1, h⟩), (Finset.mem_sdiff.1 h2).2⟩)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [GridSharp.gateAct_of_not_conflict _ hc]
      exact h0.trans (h A hA)
    · rw [GridSharp.gateAct_of_not_conflict _ hc']
      exact h0.trans (h A hA)

private theorem wt_nil_of_nonempty (r : ℝ) {A : Finset (Fin n)} (hA : A.Nonempty) :
    wt r ([] : List (Edge n)) A = 1 := by
  have h : wt r ([] : List (Edge n)) A = if A = ∅ then 0 else 1 := rfl
  rw [h, ite_eq_right hA.ne_empty]

/-- A word on the sites of `R`: the blocks inside `R` follow the weight `wt`, if the block `R` itself has the value `0`. -/
theorem qWeight_mul_hsN_le_wt (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3) {R : Finset (Fin n)} {W : List (Edge n)}
    (hW : ∀ e ∈ W, e.1.1 ∈ R ∧ e.1.2 ∈ R) {V : MatA} (hV : regionCE t 0 α R V = 0) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ A ⊆ R, A.Nonempty → qWeight q A.card * hsN (regionCE t 0 α A V) ≤ b) {A : Finset (Fin n)} (hA : A ⊆ R)
    (_hA0 : A.Nonempty) : qWeight q A.card * hsN (regionCE t 0 α A (chanList t 0 α W V)) ≤ wt q W.reverse A * b ∧
      qWeight q A.card * hsN (regionCE t 0 α A (chanList t 0 α W V)) ≤ wt q W.reverse (R \ A) * b := by
  have aux : (∀ B ⊆ R, qWeight q B.card * hsN (regionCE t 0 α B (chanList t 0 α W V)) ≤ wt (q : ℝ) W.reverse B * b) ∧
      ∀ B ⊆ R, qWeight q B.card * hsN (regionCE t 0 α B (chanList t 0 α W V)) ≤ wt (q : ℝ) W.reverse (R \ B) * b := by
    clear hA
    induction W using List.reverseRecOn with
    | nil =>
      rw [List.reverse_nil]
      refine ⟨fun B hB => ?_, fun B hB => ?_⟩
      · rcases B.eq_empty_or_nonempty with h0 | h0
        · refine le_of_eq ?_
          rw [h0, Finset.card_empty, qWeight_zero, zero_mul, GridWeak.wt_empty, zero_mul]
        · rw [wt_nil_of_nonempty _ h0, one_mul]
          exact h B hB h0
      · rcases (R \ B).eq_empty_or_nonempty with h1 | h1
        · have h2 : B = R := Finset.Subset.antisymm hB (Finset.sdiff_eq_empty_iff_subset.1 h1)
          have h3 : hsN (regionCE t 0 α B (chanList t 0 α [] V)) = 0 := by
            rw [chanList_nil, h2, hV]
            simp [hsN]
          refine le_of_eq ?_
          rw [h3, h1, GridWeak.wt_empty, mul_zero, zero_mul]
        · rw [wt_nil_of_nonempty _ h1, one_mul]
          rcases B.eq_empty_or_nonempty with h0 | h0
          · rw [h0, Finset.card_empty, qWeight_zero, zero_mul]
            exact hb
          · exact h B hB h0
    | append_singleton W e ih =>
      obtain ⟨i1, i2⟩ := ih fun f hf => hW f (List.mem_append_left _ hf)
      have he := hW e (List.mem_append_right _ (List.mem_singleton_self e))
      have e1 : (W ++ [e]).reverse = e :: W.reverse := by simp
      have e2 : chanList t 0 α (W ++ [e]) V = gateCE t 0 α e (chanList t 0 α W V) := by
        rw [chanList_append, chanList_cons, chanList_nil]
      rw [e1, e2, GridWeak.wt_cons]
      exact ⟨fun B hB => (qWeight_step t α hq hqt he (wt (q : ℝ) W.reverse) hB).1 i1,
        fun B hB => (qWeight_step t α hq hqt he (wt (q : ℝ) W.reverse) hB).2 i2⟩
  exact ⟨aux.1 A hA, aux.2 A hA⟩

/-! ## A large block and a set next to it -/

/-- **One round.** The word `l` and the twirl of `G` improve a bound for all nonempty parts of `S ∪ G` by the factor `d`. The
sets that cut `G` follow from the others by the maximum principle. -/
private theorem jump_round (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3) {G S : Finset (Fin n)}
    {l : List (Edge n)} (hl : ∀ e ∈ l, e.1.1 ∈ S ∪ G ∧ e.1.2 ∈ S ∪ G) {d : ℝ} (hd : 0 ≤ d)
    (hwt : ∀ A ⊆ S, A.Nonempty → wt (q : ℝ) l.reverse A ≤ d) {b : ℝ} (hb0 : 0 ≤ b) {X : MatA}
    (hX0 : regionCE t 0 α (S ∪ G) X = 0)
    (hb : ∀ A ⊆ S ∪ G, A.Nonempty → qWeight q A.card * hsN (regionCE t 0 α A X) ≤ b) {Y : MatA}
    (hY : Y = regionCE t 0 α G (chanList t 0 α l X)) :
    regionCE t 0 α G Y = Y ∧ regionCE t 0 α (S ∪ G) Y = 0 ∧
      ∀ A ⊆ S ∪ G, A.Nonempty → qWeight q A.card * hsN (regionCE t 0 α A Y) ≤ d * b := by
  obtain ⟨-, hr1⟩ := eta_cast_lt_one (q := q) hq
  have hdb : 0 ≤ d * b := mul_nonneg hd hb0
  have hYfix : regionCE t 0 α G Y = Y := by rw [hY, (isCondExp_regionCE t 0 α G).idem]
  have hY0 : regionCE t 0 α (S ∪ G) Y = 0 := by
    rw [hY, regionCE_regionCE_of_subset' α t 0 Finset.subset_union_right,
      BrickWalls.regionCE_chanList_of_inside t α hl, hX0]
  have hs : ∀ A, A ∈ (S ∪ G).powerset.erase ∅ ↔ A ⊆ S ∪ G ∧ A.Nonempty := fun A => by
    rw [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]
  have main : ∀ m : ℝ, 0 ≤ m →
      (∀ A ∈ (S ∪ G).powerset.erase ∅, qWeight q A.card * hsN (regionCE t 0 α A Y) ≤ m * 1) →
      ∀ A ∈ (S ∪ G).powerset.erase ∅, qWeight q A.card * hsN (regionCE t 0 α A Y) ≤ eta (q : ℝ) * (m * 1) ∨
        qWeight q A.card * hsN (regionCE t 0 α A Y) ≤ d * b * 1 := by
    intro m hm hmb A hA
    obtain ⟨hA, hA0⟩ := (hs A).1 hA
    by_cases hsp : Disjoint A G ∨ G ⊆ A
    · right
      rw [mul_one]
      have h1 : qWeight q A.card * hsN (regionCE t 0 α A Y) ≤
          qWeight q A.card * hsN (regionCE t 0 α A (chanList t 0 α l X)) := by
        rw [hY]
        exact mul_le_mul_of_nonneg_left (hsN_region_region_le t α hsp _) (qWeight_nonneg hq _)
      obtain ⟨h2, h3⟩ := qWeight_mul_hsN_le_wt t α hq hqt hl hX0 hb0 hb hA hA0
      rcases hsp with hsp | hsp
      · have hAS : A ⊆ S := fun x hx =>
          (Finset.mem_union.1 (hA hx)).resolve_right (Finset.disjoint_left.1 hsp hx)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hwt A hAS hA0) hb0))
      · refine h1.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hb0))
        rcases ((S ∪ G) \ A).eq_empty_or_nonempty with h4 | h4
        · rw [h4, GridWeak.wt_empty]
          exact hd
        · refine hwt _ (fun x hx => ?_) h4
          obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hx
          exact (Finset.mem_union.1 h5).resolve_right fun h => h6 (hsp h)
    · left
      rw [not_or] at hsp
      obtain ⟨x, hx, hxG⟩ := Finset.not_disjoint_iff.1 hsp.1
      obtain ⟨y, hyG, hyA⟩ := Finset.not_subset.1 hsp.2
      have hfix : regionCE t 0 α {x, y} Y = Y := by
        have h1 := siteTw_regionCE_subset_fix α t 0
          (Finset.insert_subset hxG (Finset.singleton_subset_iff.2 hyG)) Y
        rwa [hYfix] at h1
      have h1 := qWeight_mul_hsN_gate_le t α hq hqt hx hyA Y
      rw [hfix] at h1
      have h2 := hmb (insert y A) ((hs _).2
        ⟨Finset.insert_subset (Finset.mem_union_right _ hyG) hA, Finset.insert_nonempty _ _⟩)
      have h3 : qWeight q (A.erase x).card * hsN (regionCE t 0 α (A.erase x) Y) ≤ m * 1 := by
        rcases (A.erase x).eq_empty_or_nonempty with h4 | h4
        · rw [h4, Finset.card_empty, qWeight_zero, zero_mul, mul_one]
          exact hm
        · exact hmb _ ((hs _).2 ⟨(Finset.erase_subset x A).trans hA, h4⟩)
      have h5 : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) h5
      refine (h1.trans h6).trans (le_of_eq ?_)
      unfold eta
      ring
  refine ⟨hYfix, hY0, fun A hA hA0 => ?_⟩
  have h1 := region_le_of_max (s := (S ∪ G).powerset.erase ∅)
    (K := fun A => qWeight q A.card * hsN (regionCE t 0 α A Y)) (φ := fun _ => 1) (fun _ _ => one_pos) hr1 hdb main A
    ((hs A).2 ⟨hA, hA0⟩)
  exact h1.trans_eq (mul_one _)

/-- **The gap between a large block and a set `S` next to it.** -/
theorem hsN_region_jump (hq : 2 ≤ q) (hqt : 3 ≤ q ∨ q = 2 ∧ t ≤ 3) {G S : Finset (Fin n)} (hG : G.Nonempty)
    (hGS : Disjoint S G) {W : List (Edge n)} (hW : ∀ e ∈ W, e.1.1 ∈ S ∪ G ∧ e.1.2 ∈ S ∪ G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hwt : ∀ A ⊆ S, A.Nonempty → wt q (W.reverse ++ W) A ≤ δ ^ 2) {V : MatA} (hV : regionCE t 0 α G V = V)
    (hV0 : regionCE t 0 α (S ∪ G) V = 0) : hsN (chanList t 0 α W.reverse V) ≤ δ * hsN V := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hw1 := qWeight_one_pos hq
  obtain ⟨x, hx⟩ := hG
  have _ := hGS
  have hl : ∀ e ∈ W.reverse ++ W, e.1.1 ∈ S ∪ G ∧ e.1.2 ∈ S ∪ G := fun e he => by
    rcases List.mem_append.1 he with he | he
    · exact hW e (List.mem_reverse.1 he)
    · exact hW e he
  have hrev : (W.reverse ++ W).reverse = W.reverse ++ W := by rw [List.reverse_append, List.reverse_reverse]
  have hwt' : ∀ A ⊆ S, A.Nonempty → wt (q : ℝ) (W.reverse ++ W).reverse A ≤ δ ^ 2 := by
    rw [hrev]
    exact hwt
  obtain ⟨f, hf⟩ : ∃ f : MatA → MatA,
    f = fun X => regionCE t 0 α G (chanList t 0 α W.reverse.reverse (chanList t 0 α W.reverse X)) := ⟨_, rfl⟩
  have hfa : ∀ X, f X = regionCE t 0 α G (chanList t 0 α (W.reverse ++ W) X) := fun X => by
    rw [hf, chanList_append, List.reverse_reverse]
  have hN : 0 ≤ (q : ℝ) ^ n * hsN V := mul_nonneg (pow_nonneg (zero_le_one.trans hq1) n) (hsN_nonneg V)
  have key : ∀ m : ℕ, regionCE t 0 α G (f^[m] V) = f^[m] V ∧ regionCE t 0 α (S ∪ G) (f^[m] V) = 0 ∧
      ∀ A ⊆ S ∪ G, A.Nonempty →
        qWeight q A.card * hsN (regionCE t 0 α A (f^[m] V)) ≤ δ ^ (2 * m) * ((q : ℝ) ^ n * hsN V) := by
    intro m
    induction m with
    | zero =>
      refine ⟨hV, hV0, fun A _ _ => ?_⟩
      rw [Nat.mul_zero, pow_zero, one_mul]
      have h1 : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
      have h2 : qWeight q A.card ≤ (q : ℝ) ^ n := by
        have h3 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ A.card := by positivity
        have h4 : (q : ℝ) ^ A.card ≤ (q : ℝ) ^ n := pow_le_pow_right₀ hq1 h1
        unfold qWeight
        linarith only [h3, h4]
      exact mul_le_mul h2 (hsN_map_le (isCondExp_regionCE t 0 α A) V) (hsN_nonneg _)
        (pow_nonneg (zero_le_one.trans hq1) n)
    | succ m ih =>
      obtain ⟨-, i2, i3⟩ := ih
      have e : f^[m + 1] V = regionCE t 0 α G (chanList t 0 α (W.reverse ++ W) (f^[m] V)) := by
        rw [Function.iterate_succ_apply', hfa]
      obtain ⟨r1, r2, r3⟩ := jump_round t α hq hqt hl (sq_nonneg δ) hwt'
        (mul_nonneg (pow_nonneg hδ (2 * m)) hN) i2 i3 e
      refine ⟨r1, r2, fun A hA hA0 => (r3 A hA hA0).trans (le_of_eq ?_)⟩
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      ring
  have main : ∀ m : ℕ, hsN (f^[m] V) ≤ (q : ℝ) ^ n / qWeight q 1 * δ ^ (2 * m) * hsN V := fun m => by
    obtain ⟨k1, -, k3⟩ := key m
    have hfix : regionCE t 0 α {x} (f^[m] V) = f^[m] V := by
      have h1 := siteTw_regionCE_subset_fix α t 0 (Finset.singleton_subset_iff.2 hx) (f^[m] V)
      rwa [k1] at h1
    have h1 := k3 {x} (Finset.singleton_subset_iff.2 (Finset.mem_union_right _ hx)) (Finset.singleton_nonempty x)
    rw [hfix, Finset.card_singleton, mul_comm (qWeight q 1)] at h1
    refine ((le_div_iff₀ hw1).2 h1).trans (le_of_eq ?_)
    ring
  refine hsN_chanList_le_of_rounds t α (isCondExp_regionCE t 0 α G) W.reverse
    (C := (q : ℝ) ^ n / qWeight q 1) hδ hV fun m => ?_
  subst hf
  exact main m

end StrongKDesign.GridK

end
