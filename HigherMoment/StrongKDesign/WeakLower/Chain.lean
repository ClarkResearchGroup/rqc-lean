import StrongDesign.LightconeProof
import RqcLean.Probability.Bernoulli

/-!
# Depth lower bound for weak designs: the Pauli chain on diagonal strings

Paper: "Weak unitary designs on bounded-degree graphs" (4 Dec 2026), Lemmas 8.2 and 8.3, for general `q`. The
statement is in `StrongKDesign/WeakLowerStatement.lean`, the assembly in `StrongKDesign/WeakLower/Proof.lean`.

The chain `K_S` of `StrongDesign/Statement.lean` processes the gates of a list one at a time (`gateKernel`). For a
list `c` of gates (head processed first) `dmass c s` is the mass that the chain started at the string `s` puts on
diagonal strings (`Z`-type at every site). For `c = (List.ofFn S).reverse` it is `E_S |⟨0|U† s U|0⟩|²`
(`StrongKDesign/WeakLower/Proof.lean`).

## Main results

* `dmass_add`: if `s`, `s'` are supported in `A`, `A'` and the cones `cone c A`, `cone c A'` are disjoint, then
  `dmass c (s + s') = dmass c s · dmass c s'`. Disjoint final cones force disjoint cones at every time, so no gate
  joins the two chains (Lemma 8.3, the independence part).
* `dmass_eq_prod_single`: for sites with pairwise disjoint cones, `dmass` of a string supported on them is the
  product of the one-site values.
* `dmass_single_lower`: one-site survival (Lemma 8.2 for general `q`). After `t` layers of pairwise disjoint gates,
  every one-site string `a ≠ 0` that is diagonal has `dmass ≥ (q + 1)⁻¹ (2/(q² + 1))^t`. Each layer meets the
  current site in at most one gate, which keeps a one-site string with probability `2(q² − 1)/(q⁴ − 1)`.
* `exists_packing`: a depth-`t` layered schedule on `n` sites has a set `P` of sites with pairwise disjoint
  lightcones and `n ≤ 4^t |P|` (Lemma 8.3, the packing part).
-/

open Finset

noncomputable section

namespace StrongKDesign.WeakLower

open StrongDesign

variable {n q : ℕ}

/-! ## Cones along a list of gates -/

/-- The cone of `A` along `c` (head processed first): `lcStep` over the gates of `c` in order. -/
def cone (c : List (Edge n)) (A : Finset (Fin n)) : Finset (Fin n) := c.foldl (fun T e => lcStep e T) A

theorem cone_cons (e : Edge n) (c : List (Edge n)) (A : Finset (Fin n)) :
    cone (e :: c) A = cone c (lcStep e A) := rfl

theorem subset_lcStep (e : Edge n) (T : Finset (Fin n)) : T ⊆ lcStep e T := fun _ hx =>
  mem_lcStep.mpr (Or.inl hx)

theorem subset_cone : ∀ (c : List (Edge n)) (A : Finset (Fin n)), A ⊆ cone c A
  | [], _ => subset_refl _
  | e :: c, A => (subset_lcStep e A).trans (subset_cone c _)

theorem lcStep_union (e : Edge n) (A B : Finset (Fin n)) : lcStep e (A ∪ B) = lcStep e A ∪ lcStep e B := by
  ext x
  simp only [mem_lcStep, mem_union]
  tauto

theorem cone_union : ∀ (c : List (Edge n)) (A B : Finset (Fin n)), cone c (A ∪ B) = cone c A ∪ cone c B
  | [], _, _ => rfl
  | e :: c, A, B => by rw [cone_cons, lcStep_union, cone_union c]; rfl

theorem cone_empty : ∀ c : List (Edge n), cone c ∅ = ∅
  | [] => rfl
  | e :: c => by
    rw [cone_cons, lcStep_neg (by simp)]
    exact cone_empty c

theorem cone_eq_biUnion (c : List (Edge n)) (T : Finset (Fin n)) :
    cone c T = T.biUnion fun u => cone c {u} := by
  induction T using Finset.induction_on with
  | empty => simp [cone_empty]
  | insert v T _ ih => rw [Finset.biUnion_insert, ← ih, ← cone_union, ← insert_eq]

theorem cone_reverse (l : List (Edge n)) (A : Finset (Fin n)) : cone l.reverse A = l.foldr lcStep A := by
  rw [cone, List.foldl_reverse]

/-! ## The gate kernel -/

section Kernel

variable [NeZero q]

theorem gateKernel_nonneg (hq : 2 ≤ q) (e : Edge n) (s r : PString n q) : 0 ≤ gateKernel (q := q) e s r := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : (0 : ℝ) < (q : ℝ) ^ 4 - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hq' 4]
  unfold gateKernel
  split_ifs
  all_goals first | exact (one_div_pos.mpr h4).le | norm_num

theorem gateKernel_off {e : Edge n} {s : PString n q} (h : s e.1.1 = 0 ∧ s e.1.2 = 0) (r : PString n q) :
    gateKernel (q := q) e s r = if r = s then 1 else 0 := by
  unfold gateKernel
  rw [ite_eq_left h]

theorem gateKernel_on {e : Edge n} {s r : PString n q} (hs : ¬(s e.1.1 = 0 ∧ s e.1.2 = 0))
    (hr1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → r k = s k) (hr2 : ¬(r e.1.1 = 0 ∧ r e.1.2 = 0)) :
    gateKernel (q := q) e s r = 1 / ((q : ℝ) ^ 4 - 1) := by
  unfold gateKernel
  rw [ite_eq_right hs, ite_eq_left ⟨hr1, hr2⟩]

theorem gateKernel_add {e : Edge n} {s s' r : PString n q} (h1 : s' e.1.1 = 0) (h2 : s' e.1.2 = 0) :
    gateKernel (q := q) e (s + s') (r + s') = gateKernel e s r := by
  unfold gateKernel
  simp only [Pi.add_apply, h1, h2, add_zero, add_left_inj]

/-- A target of nonzero weight agrees with the source off the gate. -/
theorem gateKernel_ne_zero {e : Edge n} {s r : PString n q} (h : gateKernel (q := q) e s r ≠ 0) :
    ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → r k = s k := by
  unfold gateKernel at h
  split_ifs at h with h1 h2 h3
  · intro k _ _; rw [h2]
  · exact absurd rfl h
  · exact h3.1
  · exact absurd rfl h

end Kernel

/-! ## Diagonal mass -/

section Mass

variable [NeZero q]

/-- Diagonal strings: `Z`-type (no `X` part) at every site. -/
def IsDiagStr (s : PString n q) : Prop := ∀ i, (s i).1 = 0

instance (s : PString n q) : Decidable (IsDiagStr s) := Fintype.decidableForallFintype

/-- `s` is the identity outside `A`. -/
def SuppIn (s : PString n q) (A : Finset (Fin n)) : Prop := ∀ i, i ∉ A → s i = 0

/-- The mass on diagonal strings of the chain along `c` (head processed first) started at `s`. -/
def dmass : List (Edge n) → PString n q → ℝ
  | [], s => if IsDiagStr s then 1 else 0
  | e :: c, s => ∑ r, gateKernel (q := q) e s r * dmass c r

theorem dmass_eq_prod (c : List (Edge n)) (s : PString n q) :
    dmass c s = ∑ s', (c.map fun e => gateKernel (q := q) e).prod s s' * (if IsDiagStr s' then 1 else 0) := by
  induction c generalizing s with
  | nil =>
    simp only [dmass, List.map_nil, List.prod_nil, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  | cons e c ih =>
    simp only [dmass, List.map_cons, List.prod_cons, Matrix.mul_apply, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dmass_nonneg (hq : 2 ≤ q) : ∀ (c : List (Edge n)) (s : PString n q), 0 ≤ dmass c s
  | [], s => by unfold dmass; split_ifs <;> norm_num
  | e :: c, s => Finset.sum_nonneg fun r _ => mul_nonneg (gateKernel_nonneg hq e s r) (dmass_nonneg hq c r)

theorem dmass_cons_off {e : Edge n} (c : List (Edge n)) {s : PString n q} (h : s e.1.1 = 0 ∧ s e.1.2 = 0) :
    dmass (e :: c) s = dmass c s := by
  simp only [dmass, gateKernel_off h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem dmass_zero : ∀ c : List (Edge n), dmass c (0 : PString n q) = 1
  | [] => by simp [dmass, IsDiagStr]
  | e :: c => by rw [dmass_cons_off c (by simp)]; exact dmass_zero c

/-- After a gate, a target of nonzero weight is supported in `lcStep e A`. -/
theorem suppIn_of_gateKernel {e : Edge n} {s r : PString n q} {A : Finset (Fin n)} (hs : SuppIn s A)
    (h : gateKernel (q := q) e s r ≠ 0) : SuppIn r (lcStep e A) := by
  intro i hi
  simp only [mem_lcStep, not_or, not_and] at hi
  by_cases hm : e.1.1 ∈ A ∨ e.1.2 ∈ A
  · have hne := hi.2 hm
    rw [gateKernel_ne_zero h i hne.1 hne.2]
    exact hs i hi.1
  · simp only [not_or] at hm
    rw [gateKernel_off ⟨hs _ hm.1, hs _ hm.2⟩] at h
    have : r = s := by by_contra hrs; simp [hrs] at h
    rw [this]
    exact hs i hi.1

theorem isDiagStr_add {s s' : PString n q} {A A' : Finset (Fin n)} (hs : SuppIn s A) (hs' : SuppIn s' A')
    (hd : Disjoint A A') : IsDiagStr (s + s') ↔ IsDiagStr s ∧ IsDiagStr s' := by
  have key : ∀ i, (s i).1 = 0 ∨ (s' i).1 = 0 := by
    intro i
    by_cases hi : i ∈ A
    · right; rw [hs' i (Finset.disjoint_left.mp hd hi)]; rfl
    · left; rw [hs i hi]; rfl
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := h i
      simp only [Pi.add_apply, Prod.fst_add] at this
      rcases key i with k | k
      · exact k
      · rwa [k, add_zero] at this
    · have := h i
      simp only [Pi.add_apply, Prod.fst_add] at this
      rcases key i with k | k
      · rwa [k, zero_add] at this
      · exact k
  · rintro ⟨h, h'⟩ i
    simp only [Pi.add_apply, Prod.fst_add, h i, h' i, add_zero]

/-- **Factorization.** Strings supported in sets with disjoint cones evolve independently. -/
theorem dmass_add (hq : 2 ≤ q) : ∀ (c : List (Edge n)) (s s' : PString n q) (A A' : Finset (Fin n)),
    SuppIn s A → SuppIn s' A' → Disjoint (cone c A) (cone c A') → dmass c (s + s') = dmass c s * dmass c s'
  | [], s, s', A, A', hs, hs', hd => by
    simp only [dmass]
    rw [if_congr (isDiagStr_add hs hs' hd) rfl rfl]
    by_cases h : IsDiagStr s <;> by_cases h' : IsDiagStr s' <;> simp [h, h']
  | e :: c, s, s', A, A', hs, hs', hd => by
    have key : ∀ (s s' : PString n q) (A A' : Finset (Fin n)), SuppIn s A → SuppIn s' A' →
        Disjoint (cone c (lcStep e A)) (cone c (lcStep e A')) → ¬(e.1.1 ∈ A' ∨ e.1.2 ∈ A') →
        dmass (e :: c) (s + s') = dmass (e :: c) s * dmass (e :: c) s' := by
      intro s s' A A' hs hs' hd hA'
      have h1 : s' e.1.1 = 0 := hs' _ fun h => hA' (Or.inl h)
      have h2 : s' e.1.2 = 0 := hs' _ fun h => hA' (Or.inr h)
      rw [lcStep_neg hA'] at hd
      rw [dmass_cons_off c ⟨h1, h2⟩]
      simp only [dmass]
      rw [← Equiv.sum_comp (Equiv.addRight s')]
      simp only [Equiv.coe_addRight, gateKernel_add h1 h2]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hk : gateKernel (q := q) e s r = 0
      · simp [hk]
      · rw [dmass_add hq c r s' (lcStep e A) A' (suppIn_of_gateKernel hs hk) hs' hd]
        ring
    rw [cone_cons, cone_cons] at hd
    by_cases hA' : e.1.1 ∈ A' ∨ e.1.2 ∈ A'
    · have hA : ¬(e.1.1 ∈ A ∨ e.1.2 ∈ A) := by
        intro hA
        have m1 : e.1.1 ∈ cone c (lcStep e A) := subset_cone c _ (mem_lcStep.mpr (Or.inr ⟨hA, Or.inl rfl⟩))
        have m2 : e.1.1 ∈ cone c (lcStep e A') := subset_cone c _ (mem_lcStep.mpr (Or.inr ⟨hA', Or.inl rfl⟩))
        exact Finset.disjoint_left.mp hd m1 m2
      rw [add_comm s s', mul_comm]
      exact key s' s A' A hs' hs hd.symm hA
    · exact key s s' A A' hs hs' hd hA'

/-- **Factorization over sites with disjoint cones.** -/
theorem dmass_eq_prod_single (hq : 2 ≤ q) (c : List (Edge n)) (P : Finset (Fin n))
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (cone c {u}) (cone c {v})) :
    ∀ T ⊆ P, ∀ b : PString n q, SuppIn b T → dmass c b = ∏ v ∈ T, dmass c (Pi.single v (b v)) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ b hb
    have : b = 0 := funext fun i => hb i (Finset.notMem_empty i)
    rw [this, dmass_zero, Finset.prod_empty]
  | insert v T hvT ih =>
    intro hTP b hb
    have hvP : v ∈ P := hTP (mem_insert_self v T)
    set b' : PString n q := Function.update b v 0
    have hsplit : b = Pi.single v (b v) + b' := by
      funext i
      by_cases hi : i = v
      · subst hi; simp [b']
      · simp [b', hi]
    have hs1 : SuppIn (Pi.single v (b v)) {v} := fun i hi => by
      simp only [mem_singleton] at hi
      simp [hi]
    have hs2 : SuppIn b' T := fun i hi => by
      by_cases hiv : i = v
      · subst hiv; simp [b']
      · simp only [b', Function.update_apply, hiv, ite_false]
        exact hb i (by simp [hiv, hi])
    have hd : Disjoint (cone c {v}) (cone c T) := by
      rw [cone_eq_biUnion c T, Finset.disjoint_biUnion_right]
      intro u hu
      exact hP v hvP u (hTP (mem_insert_of_mem hu)) (fun h => hvT (h ▸ hu))
    rw [Finset.prod_insert hvT]
    conv_lhs => rw [hsplit]
    rw [dmass_add hq c _ _ {v} T hs1 hs2 hd, ih (fun x hx => hTP (mem_insert_of_mem hx)) b' hs2]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have : u ≠ v := fun h => hvT (h ▸ hu)
    simp [b', this]

/-! ## One-site survival -/

/-- Gates that miss the support leave `dmass` unchanged. -/
theorem dmass_append_untouched (M : List (Edge n)) (c : List (Edge n)) {s : PString n q} {u : Fin n}
    (hs : SuppIn s {u}) (hM : ∀ e ∈ M, e.1.1 ≠ u ∧ e.1.2 ≠ u) : dmass (M ++ c) s = dmass c s := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rw [List.cons_append, dmass_cons_off _ ⟨hs _ (by simpa using (hM e (by simp)).1),
      hs _ (by simpa using (hM e (by simp)).2)⟩]
    exact ih fun f hf => hM f (List.mem_cons_of_mem _ hf)

theorem suppIn_single (u : Fin n) (a : Fin q × Fin q) : SuppIn (Pi.single u a : PString n q) {u} := by
  intro i hi
  simp only [mem_singleton] at hi
  simp [hi]

/-- One gate of a layer on the site of a one-site string `a ≠ 0`: the string stays a one-site string on one of the
two sites of the gate with weight `1/(q⁴ − 1)` for each label. -/
theorem dmass_layer_touched (hq : 2 ≤ q) (M : List (Edge n)) (hM : M.Pairwise GateDisjoint) {e : Edge n}
    (he : e ∈ M) (c : List (Edge n)) {u : Fin n} (hu : u = e.1.1 ∨ u = e.1.2) {a : Fin q × Fin q} (ha : a ≠ 0) :
    1 / ((q : ℝ) ^ 4 - 1) * (∑ b ∈ univ.erase 0, dmass c (Pi.single e.1.1 b : PString n q) +
      ∑ b ∈ univ.erase 0, dmass c (Pi.single e.1.2 b : PString n q)) ≤
      dmass (M ++ c) (Pi.single u a : PString n q) := by
  obtain ⟨M1, M2, rfl⟩ := List.append_of_mem he
  rw [List.pairwise_append, List.pairwise_cons] at hM
  obtain ⟨-, ⟨he2, -⟩, h12⟩ := hM
  have hne : e.1.1 ≠ e.1.2 := e.2
  -- the gates before `e` miss `u`
  have hM1 : ∀ f ∈ M1, f.1.1 ≠ u ∧ f.1.2 ≠ u := by
    intro f hf
    have hd := h12 f hf e (by simp)
    rcases hu with rfl | rfl
    · exact ⟨hd.1, hd.2.2.1⟩
    · exact ⟨hd.2.1, hd.2.2.2⟩
  rw [List.append_assoc, dmass_append_untouched M1 _ (suppIn_single u a) hM1, List.cons_append]
  -- the gates after `e` miss both sites of `e`
  have hM2 : ∀ w, (w = e.1.1 ∨ w = e.1.2) → ∀ f ∈ M2, f.1.1 ≠ w ∧ f.1.2 ≠ w := by
    intro w hw f hf
    have hd := he2 f hf
    rcases hw with rfl | rfl
    · exact ⟨Ne.symm hd.1, Ne.symm hd.2.1⟩
    · exact ⟨Ne.symm hd.2.2.1, Ne.symm hd.2.2.2⟩
  have hsrc : ¬((Pi.single u a : PString n q) e.1.1 = 0 ∧ (Pi.single u a : PString n q) e.1.2 = 0) := by
    rintro ⟨h1, h2⟩
    rcases hu with rfl | rfl
    · simp at h1; exact ha h1
    · simp at h2; exact ha h2
  have hK : ∀ w, (w = e.1.1 ∨ w = e.1.2) → ∀ b ∈ (univ : Finset (Fin q × Fin q)).erase 0,
      gateKernel (q := q) e (Pi.single u a) (Pi.single w b) = 1 / ((q : ℝ) ^ 4 - 1) := by
    intro w hw b hb
    have hb0 : b ≠ 0 := (mem_erase.mp hb).1
    refine gateKernel_on hsrc (fun k hk1 hk2 => ?_) ?_
    · have hkw : k ≠ w := by rcases hw with rfl | rfl <;> assumption
      have hku : k ≠ u := by rcases hu with rfl | rfl <;> assumption
      simp [hkw, hku]
    · rintro ⟨h1, h2⟩
      rcases hw with rfl | rfl
      · simp at h1; exact hb0 h1
      · simp at h2; exact hb0 h2
  simp only [dmass]
  set F1 := ((univ : Finset (Fin q × Fin q)).erase 0).image fun b => (Pi.single e.1.1 b : PString n q)
  set F2 := ((univ : Finset (Fin q × Fin q)).erase 0).image fun b => (Pi.single e.1.2 b : PString n q)
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hr1
    obtain ⟨b', hb', hbb⟩ := mem_image.mp hr2
    have := congrFun hbb e.1.1
    simp [hne] at this
    exact (mem_erase.mp hb).1 this.symm
  have hnn : ∀ r, 0 ≤ gateKernel (q := q) e (Pi.single u a) r * dmass (M2 ++ c) r := fun r =>
    mul_nonneg (gateKernel_nonneg hq e _ r) (dmass_nonneg hq _ r)
  calc _ = ∑ r ∈ F1 ∪ F2, gateKernel (q := q) e (Pi.single u a) r * dmass (M2 ++ c) r := by
        rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Pi.single_injective _ h),
          Finset.sum_image (fun x _ y _ h => Pi.single_injective _ h), mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun b hb => ?_
          rw [hK _ (Or.inl rfl) b hb, dmass_append_untouched M2 c (suppIn_single _ _) (hM2 _ (Or.inl rfl))]
        · refine Finset.sum_congr rfl fun b hb => ?_
          rw [hK _ (Or.inr rfl) b hb, dmass_append_untouched M2 c (suppIn_single _ _) (hM2 _ (Or.inr rfl))]
    _ ≤ ∑ r, gateKernel (q := q) e (Pi.single u a) r * dmass (M2 ++ c) r :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ => hnn r

/-- `κ = 1/(q + 1)`, the fraction of diagonal labels among the non-identity one-site labels. -/
def kappa (q : ℕ) : ℝ := 1 / ((q : ℝ) + 1)

/-- `ρ = 2/(q² + 1)`, the one-gate survival probability of a one-site string. -/
def rho (q : ℕ) : ℝ := 2 / ((q : ℝ) ^ 2 + 1)

theorem card_erase_zero_pair : (((univ : Finset (Fin q × Fin q)).erase 0).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have : 1 ≤ q * q := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne q) (NeZero.ne q))
  push_cast [this]
  ring

theorem card_erase_zero : (((univ : Finset (Fin q)).erase 0).card : ℝ) = (q : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
  have : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  push_cast [this]
  ring

/-- **One-site survival** (Lemma 8.2, general `q`). After the layers `ls` (each of pairwise disjoint gates, head
processed first), every diagonal one-site string `a ≠ 0` has `dmass ≥ κ ρ^t`, and the non-identity labels of one
site have total `dmass ≥ (q² − 1) κ ρ^t`, `t = |ls|`. -/
theorem dmass_single_lower (hq : 2 ≤ q) : ∀ ls : List (List (Edge n)), (∀ M ∈ ls, M.Pairwise GateDisjoint) →
    ∀ u : Fin n,
      (∀ a : Fin q × Fin q, a ≠ 0 → a.1 = 0 →
        kappa q * rho q ^ ls.length ≤ dmass ls.flatten (Pi.single u a : PString n q)) ∧
      ((q : ℝ) ^ 2 - 1) * (kappa q * rho q ^ ls.length) ≤
        ∑ a ∈ univ.erase 0, dmass ls.flatten (Pi.single u a : PString n q) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk0 : 0 < kappa q := by unfold kappa; positivity
  have hρ0 : 0 < rho q := by unfold rho; positivity
  have hρ1 : rho q ≤ 1 := by
    unfold rho; rw [div_le_one (by positivity)]; nlinarith
  intro ls
  induction ls with
  | nil =>
    intro _ u
    have hdiag : ∀ a : Fin q × Fin q, a.1 = 0 → IsDiagStr (Pi.single u a : PString n q) := by
      intro a ha i
      by_cases hi : i = u
      · subst hi; simpa using ha
      · simp [hi]
    refine ⟨fun a _ ha => ?_, ?_⟩
    · simp only [List.flatten_nil, List.length_nil, pow_zero, mul_one, dmass]
      rw [ite_eq_left (hdiag a ha)]
      unfold kappa
      rw [div_le_one (by positivity)]
      linarith
    · simp only [List.flatten_nil, List.length_nil, pow_zero, mul_one]
      have hsub : (((univ : Finset (Fin q)).erase 0).image fun b => ((0 : Fin q), b)) ⊆
          (univ : Finset (Fin q × Fin q)).erase 0 := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
        exact mem_erase.mpr ⟨fun h => (mem_erase.mp hb).1 (congrArg Prod.snd h), mem_univ _⟩
      calc ((q : ℝ) ^ 2 - 1) * kappa q = (q : ℝ) - 1 := by
            unfold kappa; field_simp; ring
        _ = ∑ a ∈ ((univ : Finset (Fin q)).erase 0).image fun b => ((0 : Fin q), b),
              dmass [] (Pi.single u a : PString n q) := by
            rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
            rw [← card_erase_zero, Finset.card_eq_sum_ones, Nat.cast_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp [dmass, hdiag ((0 : Fin q), b) rfl]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => dmass_nonneg hq _ _
  | cons M ls ih =>
    intro hP u
    have hM := hP M (by simp)
    have ih' := ih fun N hN => hP N (List.mem_cons_of_mem _ hN)
    simp only [List.flatten_cons, List.length_cons]
    by_cases ht : ∃ e ∈ M, u = e.1.1 ∨ u = e.1.2
    · obtain ⟨e, he, hu⟩ := ht
      have hall : ∀ a : Fin q × Fin q, a ≠ 0 →
          kappa q * rho q ^ (ls.length + 1) ≤ dmass (M ++ ls.flatten) (Pi.single u a : PString n q) := by
        intro a ha
        refine le_trans ?_ (dmass_layer_touched hq M hM he ls.flatten hu ha)
        have h1 := (ih' e.1.1).2
        have h2 := (ih' e.1.2).2
        have hq4 : (q : ℝ) ^ 4 - 1 = ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 + 1) := by ring
        have hq2 : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith
        have hpos : 0 < (q : ℝ) ^ 4 - 1 := by rw [hq4]; positivity
        calc kappa q * rho q ^ (ls.length + 1)
            = 1 / ((q : ℝ) ^ 4 - 1) * (2 * (((q : ℝ) ^ 2 - 1) * (kappa q * rho q ^ ls.length))) := by
              rw [hq4, pow_succ]; unfold rho; field_simp
          _ ≤ _ := by gcongr; linarith
      refine ⟨fun a ha _ => hall a ha, ?_⟩
      calc ((q : ℝ) ^ 2 - 1) * (kappa q * rho q ^ (ls.length + 1))
          = ∑ _a ∈ (univ : Finset (Fin q × Fin q)).erase 0, kappa q * rho q ^ (ls.length + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, card_erase_zero_pair]
        _ ≤ _ := Finset.sum_le_sum fun a ha => hall a (mem_erase.mp ha).1
    · push Not at ht
      have hun : ∀ e ∈ M, e.1.1 ≠ u ∧ e.1.2 ≠ u := fun e he => by
        have := ht e he; exact ⟨Ne.symm this.1, Ne.symm this.2⟩
      have hsame : ∀ a : Fin q × Fin q, dmass (M ++ ls.flatten) (Pi.single u a : PString n q) =
          dmass ls.flatten (Pi.single u a) := fun a => dmass_append_untouched M _ (suppIn_single u a) hun
      have hmono : kappa q * rho q ^ (ls.length + 1) ≤ kappa q * rho q ^ ls.length := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hρ0.le _) hρ1) hk0.le
      refine ⟨fun a ha ha1 => ?_, ?_⟩
      · rw [hsame]; exact hmono.trans ((ih' u).1 a ha ha1)
      · simp_rw [hsame]
        refine le_trans ?_ (ih' u).2
        exact mul_le_mul_of_nonneg_left hmono (by nlinarith)

end Mass

/-! ## Packing sites with disjoint lightcones -/

/-- A gate of a list that meets `U` ends up inside the lightcone of `U`. -/
theorem mem_foldr_of_mem (U : Finset (Fin n)) :
    ∀ (M : List (Edge n)) (e : Edge n), e ∈ M → (e.1.1 ∈ U ∨ e.1.2 ∈ U) →
      e.1.1 ∈ M.foldr lcStep U ∧ e.1.2 ∈ M.foldr lcStep U
  | [], _, he, _ => absurd he (List.not_mem_nil)
  | f :: M, e, he, hU => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp he with rfl | he
    · have hm : e.1.1 ∈ M.foldr lcStep U ∨ e.1.2 ∈ M.foldr lcStep U :=
        hU.imp (fun h => subset_foldr M U h) (fun h => subset_foldr M U h)
      exact ⟨mem_lcStep.mpr (Or.inr ⟨hm, Or.inl rfl⟩), mem_lcStep.mpr (Or.inr ⟨hm, Or.inr rfl⟩)⟩
    · obtain ⟨h1, h2⟩ := mem_foldr_of_mem U M e he hU
      exact ⟨subset_lcStep f _ h1, subset_lcStep f _ h2⟩
where
  subset_foldr : ∀ (M : List (Edge n)) (U : Finset (Fin n)), U ⊆ M.foldr lcStep U
    | [], _ => subset_refl _
    | f :: M, U => (subset_foldr M U).trans (subset_lcStep f _)

/-- After a layer of pairwise disjoint gates, a site of the lightcone of `U` has a site of `U` in its own
lightcone through the layer. -/
theorem exists_mem_of_mem_foldr {M : List (Edge n)} (hM : M.Pairwise GateDisjoint) {U : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ M.foldr lcStep U) : ∃ y ∈ U, y ∈ M.foldr lcStep {x} := by
  rcases mem_foldr_matching M hM U x hx with hxU | ⟨e, he, hmeet, hxe⟩
  · exact ⟨x, hxU, mem_foldr_of_mem.subset_foldr M {x} (mem_singleton_self x)⟩
  · have hx' : e.1.1 ∈ ({x} : Finset (Fin n)) ∨ e.1.2 ∈ ({x} : Finset (Fin n)) := by
      rcases hxe with rfl | rfl <;> simp
    obtain ⟨h1, h2⟩ := mem_foldr_of_mem {x} M e he hx'
    rcases hmeet with hm | hm
    · exact ⟨_, hm, h1⟩
    · exact ⟨_, hm, h2⟩

/-- The lightcone through the layers `ls`. -/
def layersCone (ls : List (List (Edge n))) (T : Finset (Fin n)) : Finset (Fin n) :=
  ls.foldr (fun M T => M.foldr lcStep T) T

/-- A site lies in the lightcones of at most `2^t` sites. -/
theorem card_filter_mem_layersCone (x : Fin n) :
    ∀ ls : List (List (Edge n)), (∀ M ∈ ls, M.Pairwise GateDisjoint) →
      (univ.filter fun w => x ∈ layersCone ls {w}).card ≤ 2 ^ ls.length
  | [], _ => by
    simp only [layersCone, List.foldr_nil, mem_singleton, List.length_nil, pow_zero]
    rw [Finset.card_le_one]
    intro a ha b hb
    exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
  | M :: ls, hP => by
    have hM := hP M (by simp)
    have ih : ∀ y, (univ.filter fun w => y ∈ layersCone ls {w}).card ≤ 2 ^ ls.length := fun y =>
      card_filter_mem_layersCone y ls fun N hN => hP N (List.mem_cons_of_mem _ hN)
    have hsub : (univ.filter fun w => x ∈ layersCone (M :: ls) {w}) ⊆
        (M.foldr lcStep {x}).biUnion fun y => univ.filter fun w => y ∈ layersCone ls {w} := by
      intro w hw
      have hx : x ∈ M.foldr lcStep (layersCone ls {w}) := (mem_filter.mp hw).2
      obtain ⟨y, hy, hyx⟩ := exists_mem_of_mem_foldr hM hx
      exact mem_biUnion.mpr ⟨y, hyx, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
    have h2 : (M.foldr lcStep {x}).card ≤ 2 := by
      have := card_foldr_matching_aux M hM {x}
      have h1 : (({x} : Finset (Fin n)).filter fun u => ∃ f ∈ M, u = f.1.1 ∨ u = f.1.2).card ≤ 1 :=
        (card_filter_le _ _).trans (by simp)
      simp only [card_singleton] at this
      omega
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ y ∈ M.foldr lcStep {x}, (univ.filter fun w => y ∈ layersCone ls {w}).card := card_biUnion_le
      _ ≤ ∑ _y ∈ M.foldr lcStep {x}, 2 ^ ls.length := Finset.sum_le_sum fun y _ => ih y
      _ = (M.foldr lcStep {x}).card * 2 ^ ls.length := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * 2 ^ ls.length := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (M :: ls).length := by rw [List.length_cons, pow_succ, mul_comm]

/-- **Packing** (Lemma 8.3). A schedule of depth `t` on `n` sites has a set `P` of sites with pairwise disjoint
lightcones and `n ≤ 4^t |P|`. -/
theorem exists_packing {L t : ℕ} (S : Fin L → Edge n) (hS : IsLayered S t) :
    ∃ P : Finset (Fin n), n ≤ 4 ^ t * P.card ∧
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v → Disjoint (lightcone S {u}) (lightcone S {v}) := by
  obtain ⟨ls, hlen, hP, hfl⟩ := hS
  have hcone : ∀ T, lightcone S T = layersCone ls T := fun T => lightcone_eq_layers S ls hfl T
  have hdeg : ∀ v ∈ (univ : Finset (Fin n)),
      ((univ : Finset (Fin n)).filter fun w => ¬Disjoint (lightcone S {v}) (lightcone S {w})).card ≤ 4 ^ t := by
    intro v _
    have hsub : ((univ : Finset (Fin n)).filter fun w => ¬Disjoint (lightcone S {v}) (lightcone S {w})) ⊆
        (lightcone S {v}).biUnion fun x => univ.filter fun w => x ∈ layersCone ls {w} := by
      intro w hw
      obtain ⟨x, hxv, hxw⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hw).2
      exact mem_biUnion.mpr ⟨x, hxv, mem_filter.mpr ⟨mem_univ _, by rw [← hcone]; exact hxw⟩⟩
    have hcard : (lightcone S {v}).card ≤ 2 ^ t := by
      rw [hcone]
      have := card_foldr_layers_le {v} ls hP
      rw [card_singleton, mul_one, hlen] at this
      exact this
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ x ∈ lightcone S {v}, (univ.filter fun w => x ∈ layersCone ls {w}).card := card_biUnion_le
      _ ≤ ∑ _x ∈ lightcone S {v}, 2 ^ t := Finset.sum_le_sum fun x _ => by
          rw [← hlen]; exact card_filter_mem_layersCone x ls hP
      _ = (lightcone S {v}).card * 2 ^ t := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right _ hcard
      _ = 4 ^ t := by rw [← mul_pow]; norm_num
  have hself : ∀ v : Fin n, v ∈ lightcone S {v} := fun v => by
    rw [lightcone]; exact mem_foldr_of_mem.subset_foldr _ {v} (mem_singleton_self v)
  obtain ⟨P, -, hcard, hpair⟩ := Rqc.exists_large_indep
    (fun v w => ¬Disjoint (lightcone S {v}) (lightcone S {w}))
    (fun v => Finset.not_disjoint_iff.mpr ⟨v, hself v, hself v⟩)
    (fun v w h => fun h' => h h'.symm) (4 ^ t) univ hdeg
  refine ⟨P, by simpa using hcard, fun u hu v hv huv => ?_⟩
  have := hpair u hu v hv huv
  simpa using this

end StrongKDesign.WeakLower
