import Misc.Designs.Sharpenings.MatchingStrongAdditive.ConeProduct
import Misc.Designs.Sharpenings.MatchingStrongAdditive.Truncation
import Misc.Designs.Sharpenings.MatchingWeakHigherMoments.SmallComponents

/-!
# From bounds on testers to bounds on the components

A component on `B` of an operator is a sum over products of traceless unitaries on the sites of `B`, and there are at most
`q^(2t|B|)` of them. For a circuit and a positive semidefinite input the unitaries are moved through the circuit. The bound of
`TesterBound`, which concerns states without a reference, then bounds the component for every reference. Only permutations of
the copies that are through occur here.

## Main results

* **`compNorm_through_matchOut_le`**: the components of the output;
* **`compNorm_through_truncErr_le`**: the components of the propagated truncation error.
-/

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-! ## Auxiliary facts -/

namespace TestersAux

/-! ### Products of matrices over a finite index set -/

section Tens

variable {q : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- The tensor product of the matrices `F k`. -/
def tens (F : K → Matrix (Fin q) (Fin q) ℂ) : Matrix (K → Fin q) (K → Fin q) ℂ :=
  Matrix.of fun x y => ∏ k, F k (x k) (y k)

omit [DecidableEq K] in
theorem tens_apply (F : K → Matrix (Fin q) (Fin q) ℂ) (x y : K → Fin q) : tens F x y = ∏ k, F k (x k) (y k) := rfl

theorem tens_mul (F G : K → Matrix (Fin q) (Fin q) ℂ) : tens F * tens G = tens fun k => F k * G k := by
  ext x y
  have h1 : (tens F * tens G) x y = ∑ z : K → Fin q, ∏ k, F k (x k) (z k) * G k (z k) (y k) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib.symm
  rw [h1, tens_apply]
  refine (Fintype.prod_sum fun k j => F k (x k) j * G k j (y k)).symm.trans ?_
  exact Finset.prod_congr rfl fun k _ => (Matrix.mul_apply).symm

omit [DecidableEq K] in
theorem tens_one : tens (fun _ : K => (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  ext x y
  rw [tens_apply]
  by_cases h : x = y
  · subst h
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun k _ => Matrix.one_apply_eq _
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

omit [DecidableEq K] in
theorem tens_conjTranspose (F : K → Matrix (Fin q) (Fin q) ℂ) : (tens F)ᴴ = tens fun k => (F k)ᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply, tens_apply, tens_apply, star_prod]
  rfl

theorem tens_trace (F : K → Matrix (Fin q) (Fin q) ℂ) : (tens F).trace = ∏ k, (F k).trace :=
  (Fintype.prod_sum fun k j => F k j j).symm

end Tens

/-! ### Products over the sites and the copies -/

section Mixed

variable {n q p p' : ℕ}

/-- A configuration as one family of values. -/
def cfgE (n q p p' : ℕ) : PReg n q p p' × Unit ≃ (Fin n × (Fin p ⊕ Fin p') → Fin q) where
  toFun x k := Sum.elim x.1.1 x.1.2 k.2 k.1
  invFun f := ((fun c i => f (i, Sum.inl c), fun c i => f (i, Sum.inr c)), ())
  left_inv _ := rfl
  right_inv f := by
    funext k
    obtain ⟨i, c | c⟩ := k
    · rfl
    · rfl

/-- The tensor product of matrices on all sites of all copies. -/
def mixT (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) : SecOp n q p p' Unit :=
  (tens F).submatrix (cfgE n q p p') (cfgE n q p p')

theorem mixT_apply (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) (x y : PReg n q p p' × Unit) :
    mixT F x y = ∏ k, F k (cfgE n q p p' x k) (cfgE n q p p' y k) := rfl

theorem mixT_mul (F G : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) :
    mixT F * mixT G = mixT fun k => F k * G k := by
  unfold mixT
  rw [submatrix_mul_equiv, tens_mul]

theorem mixT_one : mixT (n := n) (q := q) (p := p) (p' := p') (fun _ => 1) = 1 := by
  unfold mixT
  rw [tens_one, submatrix_one_equiv]

theorem mixT_conjTranspose (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) :
    (mixT F)ᴴ = mixT fun k => (F k)ᴴ := by
  unfold mixT
  rw [conjTranspose_submatrix, tens_conjTranspose]

theorem mixT_trace (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) : (mixT F).trace = ∏ k, (F k).trace := by
  unfold mixT
  rw [Rqc.trace_submatrix_equiv, tens_trace]

/-- A tensor product of unitaries is unitary. -/
theorem mixT_mul_conjTranspose_self {F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ}
    (h : ∀ k, F k * (F k)ᴴ = 1) : mixT F * (mixT F)ᴴ = 1 := by
  rw [mixT_conjTranspose, mixT_mul, ← mixT_one]
  exact congrArg mixT (funext h)

theorem mixT_split (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) (x y : PReg n q p p' × Unit) :
    mixT F x y = ∏ i, ((∏ c, F (i, Sum.inl c) (x.1.1 c i) (y.1.1 c i)) * ∏ c, F (i, Sum.inr c) (x.1.2 c i) (y.1.2 c i)) := by
  rw [mixT_apply, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fintype.prod_sum_type _

/-- The part of `F` on the site `i`. -/
def siteF (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) (i : Fin n)
    (k : Fin n × (Fin p ⊕ Fin p')) : Matrix (Fin q) (Fin q) ℂ := if k.1 = i then F k else 1

theorem siteF_self (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) {i : Fin n}
    {k : Fin n × (Fin p ⊕ Fin p')} (h : k.1 = i) : siteF F i k = F k := ite_eq_left h

theorem siteF_ne (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) {i : Fin n}
    {k : Fin n × (Fin p ⊕ Fin p')} (h : k.1 ≠ i) : siteF F i k = 1 := ite_eq_right h

theorem prod_map_mixT (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun i => mixT (siteF F i)).prod = mixT fun k => if k.1 ∈ l then F k else 1 := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, ← mixT_one]
    refine congrArg mixT (funext fun k => ?_)
    simp
  | cons j l ih =>
    have hj := (List.nodup_cons.1 hl).1
    rw [List.map_cons, List.prod_cons, ih (List.nodup_cons.1 hl).2, mixT_mul]
    refine congrArg mixT (funext fun k => ?_)
    by_cases h1 : k.1 = j
    · have h2 : k.1 ∉ l := fun h => hj (h1 ▸ h)
      have h3 : k.1 ∈ j :: l := List.mem_cons.2 (Or.inl h1)
      rw [siteF_self F h1, ite_eq_right h2, ite_eq_left h3, Matrix.mul_one]
    · rw [siteF_ne F h1, Matrix.one_mul]
      by_cases h2 : k.1 ∈ l
      · have h3 : k.1 ∈ j :: l := List.mem_cons.2 (Or.inr h2)
        rw [ite_eq_left h2, ite_eq_left h3]
      · have h3 : k.1 ∉ j :: l := fun h => (List.mem_cons.1 h).elim h1 h2
        rw [ite_eq_right h2, ite_eq_right h3]

/-- A tensor product that is trivial off `B` is the product of its parts on the sites of `B`. -/
theorem siteProd_mixT {B : Finset (Fin n)} (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ)
    (h : ∀ k, k.1 ∉ B → F k = 1) : siteProd B (fun i => mixT (siteF F i)) = mixT F := by
  unfold siteProd
  rw [prod_map_mixT F B.toList (Finset.nodup_toList B)]
  refine congrArg mixT (funext fun k => ?_)
  by_cases hk : k.1 ∈ B
  · exact ite_eq_left (Finset.mem_toList.2 hk)
  · rw [h k hk]
    exact ite_eq_right fun h' => hk (Finset.mem_toList.1 h')

theorem actsOn_mixT (F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ) (i : Fin n) :
    ActsOn p p' Unit {i} (mixT (siteF F i)) := by
  refine ⟨fun z w hne => ?_, fun z w z₁ w₁ h h' hz hw => ?_⟩
  · have h : ∀ k : Fin n × (Fin p ⊕ Fin p'), k.1 ≠ i → cfgE n q p p' z k = cfgE n q p p' w k := by
      intro k hk
      by_contra hc
      refine hne ?_
      rw [mixT_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [siteF_ne F hk, Matrix.one_apply_ne hc]
    exact ⟨fun c k hk => h (k, Sum.inl c) fun e => hk (Finset.mem_singleton.2 e),
      fun c k hk => h (k, Sum.inr c) fun e => hk (Finset.mem_singleton.2 e), rfl⟩
  · rw [mixT_apply, mixT_apply]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases hk : k.1 = i
    · have hm : k.1 ∈ ({i} : Finset (Fin n)) := Finset.mem_singleton.2 hk
      have h1 : cfgE n q p p' z k = cfgE n q p p' z₁ k := by
        obtain ⟨j, c | c⟩ := k
        · exact hz.1 c j hm
        · exact hz.2 c j hm
      have h2 : cfgE n q p p' w k = cfgE n q p p' w₁ k := by
        obtain ⟨j, c | c⟩ := k
        · exact hw.1 c j hm
        · exact hw.2 c j hm
      rw [h1, h2]
    · have hm : k.1 ∉ ({i} : Finset (Fin n)) := fun e => hk (Finset.mem_singleton.1 e)
      have h1 : cfgE n q p p' z k = cfgE n q p p' w k := by
        obtain ⟨j, c | c⟩ := k
        · exact h.1 c j hm
        · exact h.2.1 c j hm
      have h2 : cfgE n q p p' z₁ k = cfgE n q p p' w₁ k := by
        obtain ⟨j, c | c⟩ := k
        · exact h'.1 c j hm
        · exact h'.2.1 c j hm
      rw [siteF_ne F hk, h1, h2, Matrix.one_apply_eq, Matrix.one_apply_eq]

/-- The parts of a tensor product of unitaries are testers on the sites with a traceless factor. -/
theorem siteTester_mixT {F : Fin n × (Fin p ⊕ Fin p') → Matrix (Fin q) (Fin q) ℂ} (hF : ∀ k, F k * (F k)ᴴ = 1)
    {i : Fin n} {k : Fin n × (Fin p ⊕ Fin p')} (hk : k.1 = i) (h0 : (F k).trace = 0) :
    SiteTester n q p p' i (mixT (siteF F i)) := by
  refine ⟨actsOn_mixT F i, ?_, ?_⟩
  · rw [mixT_trace]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [siteF_self F hk, h0]
  · have h1 : ∀ k', siteF F i k' * (siteF F i k')ᴴ = 1 := by
      intro k'
      by_cases h : k'.1 = i
      · rw [siteF_self F h, hF]
      · rw [siteF_ne F h, conjTranspose_one, Matrix.one_mul]
    rw [mixT_mul_conjTranspose_self h1, sub_self]
    exact PosSemidef.zero

end Mixed

/-! ### Unitary strings on the forward copies -/

section Strings

variable {n q t : ℕ}

/-- The product of the Weyl operators `S (i, c)` on the site `i` of the copy `c`. -/
def strOp (S : Fin n × Fin t → Fin q × Fin q) : SecOp n q t 0 Unit :=
  Matrix.of fun x y => ∏ k, Rqc.weyl q (S k) (x.1.1 k.2 k.1) (y.1.1 k.2 k.1)

theorem strOp_apply (S : Fin n × Fin t → Fin q × Fin q) (x y : PReg n q t 0 × Unit) :
    strOp S x y = ∏ k, Rqc.weyl q (S k) (x.1.1 k.2 k.1) (y.1.1 k.2 k.1) := rfl

/-- The factor of `strOp S` on the site `i`. -/
def strF (S : Fin n × Fin t → Fin q × Fin q) (i : Fin n) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  tens fun c => Rqc.weyl q (S (i, c))

theorem strOp_eq_prodOp (S : Fin n × Fin t → Fin q × Fin q) : strOp S = Ops.prodOp (strF S) := by
  ext x y
  rw [strOp_apply, Fintype.prod_prod_type]
  rfl

theorem siteComp_prodOp (hq : 1 ≤ q) (B : Finset (Fin n)) (f : Fin n → Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    siteComp B (Ops.prodOp f) = Ops.prodOp fun i => if i ∈ B then
      f i - (((q : ℂ) ^ t)⁻¹ * (f i).trace) • (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ)
      else (((q : ℂ) ^ t)⁻¹ * (f i).trace) • (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) := by
  ext x y
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℂ, ∀ i, F i = f i (Ops.col x i) (Ops.col y i) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin n → ℂ, ∀ i, G i = ((((q : ℂ) ^ t)⁻¹ * (f i).trace) •
    (1 : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ)) (Ops.col x i) (Ops.col y i) := ⟨_, fun _ => rfl⟩
  have h : ∀ S ∈ B.powerset, (((-1 : ℂ) ^ S.card) • depol (Bᶜ ∪ S) (Ops.prodOp f)) x y =
      (-1 : ℂ) ^ S.card * ∏ i, (if i ∈ Bᶜ ∪ S then G i else F i) := by
    intro S _
    rw [Matrix.smul_apply, Ops.depol_prodOp hq, smul_eq_mul, Ops.prodOp_apply]
    refine congrArg (fun w => (-1 : ℂ) ^ S.card * w) (Finset.prod_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ Bᶜ ∪ S
    · rw [ite_eq_left hi, ite_eq_left hi, hG]
    · rw [ite_eq_right hi, ite_eq_right hi, hF]
  rw [Ops.siteComp_eq_sum, Matrix.sum_apply, Finset.sum_congr rfl h, Ops.sum_powerset_prod_ite, Ops.prodOp_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi, ite_eq_left hi, hF, hG, Matrix.sub_apply]
  · rw [ite_eq_right hi, ite_eq_right hi, hG]

variable [NeZero q]

/-- `B` is the set of the sites on which `S` is not trivial. -/
def HasSupp (B : Finset (Fin n)) (S : Fin n × Fin t → Fin q × Fin q) : Prop := ∀ i, i ∈ B ↔ ∃ c, S (i, c) ≠ 0

theorem strF_eq_one {S : Fin n × Fin t → Fin q × Fin q} {i : Fin n} (h : ¬ ∃ c, S (i, c) ≠ 0) : strF S i = 1 := by
  unfold strF
  rw [← tens_one]
  refine congrArg tens (funext fun c => ?_)
  have hc : S (i, c) = 0 := by
    by_contra h'
    exact h ⟨c, h'⟩
  rw [hc, Rqc.weyl_zero]

theorem trace_strF_eq_zero {S : Fin n × Fin t → Fin q × Fin q} {i : Fin n} (h : ∃ c, S (i, c) ≠ 0) :
    (strF S i).trace = 0 := by
  obtain ⟨c, hc⟩ := h
  unfold strF
  rw [tens_trace]
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  rw [Rqc.trace_weyl]
  exact ite_eq_right hc

theorem strOp_zero : strOp (0 : Fin n × Fin t → Fin q × Fin q) = 1 := by
  rw [strOp_eq_prodOp, ← Ops.prodOp_one]
  exact congrArg Ops.prodOp (funext fun i => strF_eq_one fun h => h.elim fun _ hc => hc rfl)

theorem siteComp_strOp (hq : 1 ≤ q) {B : Finset (Fin n)} {S : Fin n × Fin t → Fin q × Fin q} (h : HasSupp B S) :
    siteComp B (strOp S) = strOp S := by
  rw [strOp_eq_prodOp, siteComp_prodOp hq]
  refine congrArg Ops.prodOp (funext fun i => ?_)
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi, trace_strF_eq_zero ((h i).1 hi), mul_zero, zero_smul, sub_zero]
  · rw [ite_eq_right hi, strF_eq_one fun h' => hi ((h i).2 h'), Ops.trace_one_cols,
      inv_mul_cancel₀ (Ops.pow_cast_ne_zero hq t), one_smul]

theorem siteComp_strOp_eq_zero (hq : 1 ≤ q) {B : Finset (Fin n)} {S : Fin n × Fin t → Fin q × Fin q}
    (h : ¬ HasSupp B S) : siteComp B (strOp S) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  rw [strOp_eq_prodOp, siteComp_prodOp hq]
  ext x y
  rw [Ops.prodOp_apply, Matrix.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_cases hB : i ∈ B
  · have h1 : ¬ ∃ c, S (i, c) ≠ 0 := fun h' => hi ⟨fun _ => h', fun _ => hB⟩
    rw [ite_eq_left hB, strF_eq_one h1, Ops.trace_one_cols, inv_mul_cancel₀ (Ops.pow_cast_ne_zero hq t), one_smul,
      sub_self, Matrix.zero_apply]
  · have h1 : ∃ c, S (i, c) ≠ 0 := by
      by_contra h'
      exact hi ⟨fun h'' => absurd h'' hB, fun h'' => absurd h'' h'⟩
    rw [ite_eq_right hB, trace_strF_eq_zero h1, mul_zero, zero_smul, Matrix.zero_apply]

/-- The strings are a complete family. -/
theorem sum_strOp_mul_star (x y x' y' : PReg n q t 0 × Unit) :
    ∑ S : Fin n × Fin t → Fin q × Fin q, strOp S x y * star (strOp S x' y') =
      if x = x' ∧ y = y' then (((q : ℝ) ^ (n * t) : ℝ) : ℂ) else 0 := by
  have h1 : ∀ S : Fin n × Fin t → Fin q × Fin q, strOp S x y * star (strOp S x' y') =
      ∏ k, (Rqc.weyl q (S k) (x.1.1 k.2 k.1) (y.1.1 k.2 k.1) *
        star (Rqc.weyl q (S k) (x'.1.1 k.2 k.1) (y'.1.1 k.2 k.1))) := fun S => by
    rw [strOp_apply, strOp_apply, star_prod, ← Finset.prod_mul_distrib]
  have h2 : ∑ S : Fin n × Fin t → Fin q × Fin q, ∏ k, (Rqc.weyl q (S k) (x.1.1 k.2 k.1) (y.1.1 k.2 k.1) *
        star (Rqc.weyl q (S k) (x'.1.1 k.2 k.1) (y'.1.1 k.2 k.1))) =
      ∏ k : Fin n × Fin t, if x.1.1 k.2 k.1 = x'.1.1 k.2 k.1 ∧ y.1.1 k.2 k.1 = y'.1.1 k.2 k.1 then (q : ℂ) else 0 := by
    refine (Fintype.prod_sum fun (k : Fin n × Fin t) (l : Fin q × Fin q) =>
      Rqc.weyl q l (x.1.1 k.2 k.1) (y.1.1 k.2 k.1) * star (Rqc.weyl q l (x'.1.1 k.2 k.1) (y'.1.1 k.2 k.1))).symm.trans ?_
    exact Finset.prod_congr rfl fun k _ => Rqc.sum_weyl_mul_star _ _ _ _
  rw [Finset.sum_congr rfl fun S _ => h1 S, h2]
  by_cases h : x = x' ∧ y = y'
  · rw [ite_eq_left h]
    have h4 : ∀ k : Fin n × Fin t, (if x.1.1 k.2 k.1 = x.1.1 k.2 k.1 ∧ y.1.1 k.2 k.1 = y.1.1 k.2 k.1 then (q : ℂ)
        else 0) = q := fun k => ite_eq_left ⟨rfl, rfl⟩
    rw [← h.1, ← h.2, Finset.prod_congr rfl fun k _ => h4 k, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Complex.ofReal_pow, Complex.ofReal_natCast]
  · rw [ite_eq_right h]
    by_contra h0
    have h3 : ∀ k : Fin n × Fin t, x.1.1 k.2 k.1 = x'.1.1 k.2 k.1 ∧ y.1.1 k.2 k.1 = y'.1.1 k.2 k.1 := by
      intro k
      by_contra hk
      exact h0 (Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk))
    exact h ⟨cfg_ext (fun c i => (h3 (i, c)).1) rfl, cfg_ext (fun c i => (h3 (i, c)).2) rfl⟩

/-- **Parseval** for a complete family. -/
theorem sum_norm_sq_trace {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] (P : β → Matrix ι ι ℂ) (c : ℝ)
    (hP : ∀ x y x' y', ∑ b, P b x y * star (P b x' y') = if x = x' ∧ y = y' then (c : ℂ) else 0) (M : Matrix ι ι ℂ) :
    ∑ b, ‖((P b)ᴴ * M).trace‖ ^ 2 = c * hsN M := by
  have h : (Mᴴ * ∑ b, ((P b)ᴴ * M).trace • P b).trace = (Mᴴ * ((c : ℂ) • M)).trace :=
    congrArg (fun W => (Mᴴ * W).trace) (Rqc.sum_trace_smul P (c : ℂ) hP M)
  have h1 : ∀ b, (Mᴴ * (((P b)ᴴ * M).trace • P b)).trace = ((‖((P b)ᴴ * M).trace‖ ^ 2 : ℝ) : ℂ) := fun b => by
    have h2 : (Mᴴ * P b).trace = star ((P b)ᴴ * M).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.mul_sum, trace_sum, Finset.sum_congr rfl fun b _ => h1 b, ← Complex.ofReal_sum, Matrix.mul_smul, trace_smul,
    smul_eq_mul] at h
  have h3 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h3
  exact h3

open Classical in
/-- The number of the strings on `B`. -/
theorem card_hasSupp_le (B : Finset (Fin n)) :
    ((Finset.univ.filter fun S : Fin n × Fin t → Fin q × Fin q => HasSupp B S).card : ℝ) ≤
      ((q : ℝ) ^ (t * B.card)) ^ 2 := by
  have h1 : Fintype.card {S : Fin n × Fin t → Fin q × Fin q // HasSupp B S} ≤
      Fintype.card ({i // i ∈ B} × Fin t → Fin q × Fin q) := by
    refine Fintype.card_le_of_injective (fun S k => S.1 (k.1.1, k.2)) fun S S' h => Subtype.ext (funext fun k => ?_)
    by_cases hk : k.1 ∈ B
    · exact congrFun h (⟨k.1, hk⟩, k.2)
    · have h2 : ∀ T : {S : Fin n × Fin t → Fin q × Fin q // HasSupp B S}, T.1 k = 0 := fun T => by
        by_contra h'
        exact hk ((T.2 k.1).2 ⟨k.2, h'⟩)
      rw [h2 S, h2 S']
  have h3 : Fintype.card ({i // i ∈ B} × Fin t → Fin q × Fin q) = (q ^ (t * B.card)) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      ← sq, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [Fintype.card_subtype, h3] at h1
  exact_mod_cast h1

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **A component is a sum over the strings.** -/
theorem hsN_siteComp_permR_le (hq : 1 ≤ q) (π : Equiv.Perm (Fin t)) (B : Finset (Fin n)) (Z : SecOp n q t 0 α) {b : ℝ}
    (h : ∀ S : Fin n × Fin t → Fin q × Fin q, HasSupp B S →
      hsN (traceOut ((Ops.dropU ((strOp S)ᴴ * permR n q Unit π) ⊗ₖ (1 : Matrix α α ℂ)) * Z)) ≤ b) (hb : 0 ≤ b) :
    (q : ℝ) ^ (n * t) * hsN (siteComp B (permR n q α π * Z)) ≤ ((q : ℝ) ^ (t * B.card)) ^ 2 * b := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : (Fin n × Fin t → Fin q × Fin q) → Matrix α α ℂ, ∀ S, T S =
      traceOut ((Ops.dropU ((strOp S)ᴴ * permR n q Unit π) ⊗ₖ (1 : Matrix α α ℂ)) * Z) := ⟨_, fun _ => rfl⟩
  have h1 : ∀ r s, (q : ℝ) ^ (n * t) * hsN (Ops.refBlock (siteComp B (permR n q α π * Z)) r s) =
      ∑ S, if HasSupp B S then ‖T S r s‖ ^ 2 else 0 := by
    intro r s
    rw [← sum_norm_sq_trace (strOp (n := n) (q := q) (t := t)) ((q : ℝ) ^ (n * t)) sum_strOp_mul_star]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h2 : ((strOp S)ᴴ * Ops.refBlock (siteComp B (permR n q α π * Z)) r s).trace =
        ((siteComp B (strOp S))ᴴ * (permR n q Unit π * Ops.refBlock Z r s)).trace := by
      rw [Ops.refBlock_siteComp, Ops.refBlock_permR_mul, ← Ops.trace_siteComp_mul hq, Ops.siteComp_conjTranspose hq]
    by_cases hS : HasSupp B S
    · rw [ite_eq_left hS, h2, siteComp_strOp hq hS, hT, Ops.traceOut_dropU_mul, Matrix.mul_assoc]
    · rw [ite_eq_right hS, h2, siteComp_strOp_eq_zero hq hS, conjTranspose_zero, Matrix.zero_mul, trace_zero, norm_zero,
        zero_pow two_ne_zero]
  have h3 : (q : ℝ) ^ (n * t) * hsN (siteComp B (permR n q α π * Z)) = ∑ S, if HasSupp B S then hsN (T S) else 0 := by
    rw [Ops.hsN_eq_sum_refBlock, Finset.mul_sum]
    have h4 : ∀ s, (q : ℝ) ^ (n * t) * ∑ r, hsN (Ops.refBlock (siteComp B (permR n q α π * Z)) r s) =
        ∑ S, ∑ r, if HasSupp B S then ‖T S r s‖ ^ 2 else 0 := fun s => by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => h1 r s, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun s _ => h4 s, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : HasSupp B S
    · rw [ite_eq_left hS, hsN_eq_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ite_eq_left hS
    · rw [ite_eq_right hS]
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ite_eq_right hS
  rw [h3, ← Finset.sum_filter]
  have h5 : ∑ S ∈ Finset.univ.filter (fun S : Fin n × Fin t → Fin q × Fin q => HasSupp B S), hsN (T S) ≤
      ∑ _S ∈ Finset.univ.filter (fun S : Fin n × Fin t → Fin q × Fin q => HasSupp B S), b := by
    refine Finset.sum_le_sum fun S hS => ?_
    rw [hT]
    exact h S (Finset.mem_filter.1 hS).2
  refine h5.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hb
  convert card_hasSupp_le (q := q) (t := t) B

end Strings

/-! ### Permutations that are through -/

section Through

variable {n q p p' : ℕ}

/-- A permutation that is through permutes the first `p` and the last `p'` copies. -/
theorem exists_perms {π : Equiv.Perm (Fin (p + p'))} (hπ : IsThrough p p' π) :
    ∃ (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin p')), (∀ c, π (Fin.castAdd p' c) = Fin.castAdd p' (σ c)) ∧
      ∀ c, π (Fin.natAdd p c) = Fin.natAdd p (τ c) := by
  obtain ⟨s, hs⟩ : ∃ s : Fin p → Fin p, ∀ c, π (Fin.castAdd p' c) = Fin.castAdd p' (s c) :=
    ⟨fun c => ⟨(π (Fin.castAdd p' c)).val, hπ c⟩, fun c => Fin.ext rfl⟩
  have hsi : Function.Injective s := by
    intro c c' h
    have h1 : π (Fin.castAdd p' c) = π (Fin.castAdd p' c') := by rw [hs, hs, h]
    exact Fin.castAdd_injective _ _ (π.injective h1)
  have hss : Function.Surjective s := Finite.injective_iff_surjective.1 hsi
  have hge : ∀ c : Fin p', p ≤ (π (Fin.natAdd p c)).val := by
    intro c
    by_contra hlt
    obtain ⟨d, hd⟩ := hss ⟨(π (Fin.natAdd p c)).val, not_le.1 hlt⟩
    have h1 : π (Fin.castAdd p' d) = π (Fin.natAdd p c) := by
      rw [hs, hd]
      exact Fin.ext rfl
    have h2 : d.val = p + c.val := congrArg Fin.val (π.injective h1)
    have h3 := d.isLt
    omega
  obtain ⟨u, hu⟩ : ∃ u : Fin p' → Fin p', ∀ c, π (Fin.natAdd p c) = Fin.natAdd p (u c) := by
    refine ⟨fun c => ⟨(π (Fin.natAdd p c)).val - p, ?_⟩, fun c => Fin.ext ?_⟩
    · have h1 := hge c
      have h2 := (π (Fin.natAdd p c)).isLt
      omega
    · show (π (Fin.natAdd p c)).val = p + ((π (Fin.natAdd p c)).val - p)
      have h1 := hge c
      omega
  have hui : Function.Injective u := by
    intro c c' h
    have h1 : π (Fin.natAdd p c) = π (Fin.natAdd p c') := by rw [hu, hu, h]
    have h2 : p + c.val = p + c'.val := congrArg Fin.val (π.injective h1)
    exact Fin.ext (by omega)
  exact ⟨Equiv.ofBijective s ⟨hsi, hss⟩, Equiv.ofBijective u (Finite.injective_iff_bijective.1 hui), hs, hu⟩

/-- The permutation of the configurations. -/
def thrE (n q : ℕ) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin p')) : PReg n q p p' × Unit ≃ PReg n q p p' × Unit where
  toFun a := ((fun c => a.1.1 (σ c), fun c => a.1.2 (τ.symm c)), a.2)
  invFun b := ((fun c => b.1.1 (σ.symm c), fun c => b.1.2 (τ c)), b.2)
  left_inv a := Prod.ext (Prod.ext (funext fun c => congrArg a.1.1 (σ.apply_symm_apply c))
    (funext fun c => congrArg a.1.2 (τ.symm_apply_apply c))) rfl
  right_inv b := Prod.ext (Prod.ext (funext fun c => congrArg b.1.1 (σ.symm_apply_apply c))
    (funext fun c => congrArg b.1.2 (τ.apply_symm_apply c))) rfl

/-- The operator of the permutations `σ` and `τ`. -/
def thrOp (n q : ℕ) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin p')) : SecOp n q p p' Unit :=
  Matrix.of fun a b => if b = thrE n q σ τ a then 1 else 0

theorem thrOp_apply (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin p')) (a b : PReg n q p p' × Unit) :
    thrOp n q σ τ a b = if b = thrE n q σ τ a then 1 else 0 := rfl

theorem mul_thrOp_apply (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin p')) (M : SecOp n q p p' Unit)
    (a b : PReg n q p p' × Unit) : (M * thrOp n q σ τ) a b = M a ((thrE n q σ τ).symm b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((thrE n q σ τ).symm b)]
  · rw [thrOp_apply, ite_eq_left ((thrE n q σ τ).apply_symm_apply b).symm, mul_one]
  · intro w _ hw
    rw [thrOp_apply, ite_eq_right fun h => hw (by rw [h, Equiv.symm_apply_apply]), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem thrOp_mul_conjTranspose_self (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin p')) :
    thrOp n q σ τ * (thrOp n q σ τ)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (thrE n q σ τ a)]
  · rw [thrOp_apply, ite_eq_left rfl, one_mul, conjTranspose_apply, thrOp_apply]
    by_cases h : a = b
    · rw [h, ite_eq_left rfl, star_one, Matrix.one_apply_eq]
    · rw [ite_eq_right fun h' => h ((thrE n q σ τ).injective h'), star_zero, Matrix.one_apply_ne h]
  · intro w _ hw
    rw [thrOp_apply, ite_eq_right hw, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The factors of the operator before the partial transposition. -/
def thrF (τ : Equiv.Perm (Fin p')) (S : Fin n × Fin (p + p') → Fin q × Fin q) (k : Fin n × (Fin p ⊕ Fin p')) :
    Matrix (Fin q) (Fin q) ℂ :=
  Sum.elim (fun c => (Rqc.weyl q (S (k.1, Fin.castAdd p' c)))ᴴ)
    (fun c => ((Rqc.weyl q (S (k.1, Fin.natAdd p (τ c))))ᴴ)ᵀ) k.2

theorem strOp_split (S : Fin n × Fin (p + p') → Fin q × Fin q) (x y : PReg n q (p + p') 0 × Unit) :
    strOp S x y = ∏ i, ((∏ c, Rqc.weyl q (S (i, Fin.castAdd p' c)) (x.1.1 (Fin.castAdd p' c) i)
      (y.1.1 (Fin.castAdd p' c) i)) * ∏ c, Rqc.weyl q (S (i, Fin.natAdd p c)) (x.1.1 (Fin.natAdd p c) i)
        (y.1.1 (Fin.natAdd p c) i)) := by
  rw [strOp_apply, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_add _

/-- **A string against a permutation that is through** is the partial transpose of a tensor product of unitaries times a
permutation. -/
theorem pT_mixT_mul_thrOp {π : Equiv.Perm (Fin (p + p'))} {σ : Equiv.Perm (Fin p)} {τ : Equiv.Perm (Fin p')}
    (h1 : ∀ c, π (Fin.castAdd p' c) = Fin.castAdd p' (σ c)) (h2 : ∀ c, π (Fin.natAdd p c) = Fin.natAdd p (τ c))
    (S : Fin n × Fin (p + p') → Fin q × Fin q) :
    pT (mixT (thrF τ S) * thrOp n q σ τ) = (strOp S)ᴴ * permR n q Unit π := by
  have h1' : ∀ c, π.symm (Fin.castAdd p' c) = Fin.castAdd p' (σ.symm c) := fun c => by
    rw [Equiv.symm_apply_eq, h1, Equiv.apply_symm_apply]
  have h2' : ∀ c, π.symm (Fin.natAdd p (τ c)) = Fin.natAdd p c := fun c => by
    rw [Equiv.symm_apply_eq, h2]
  ext x y
  rw [pT_apply, mul_thrOp_apply, mul_permR_apply, conjTranspose_apply, mixT_split, strOp_split, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [star_mul', star_prod, star_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_) ?_
  · show star (Rqc.weyl q (S (i, Fin.castAdd p' c)) (y.1.1 (Fin.castAdd p' (σ.symm c)) i) (x.1.1 (Fin.castAdd p' c) i)) =
      star (Rqc.weyl q (S (i, Fin.castAdd p' c)) (y.1.1 (π.symm (Fin.castAdd p' c)) i) (x.1.1 (Fin.castAdd p' c) i))
    rw [h1' c]
  · refine Eq.trans (Finset.prod_congr rfl fun c _ => ?_) (Equiv.prod_comp τ fun c =>
      star (Rqc.weyl q (S (i, Fin.natAdd p c)) (y.1.1 (π.symm (Fin.natAdd p c)) i) (x.1.1 (Fin.natAdd p c) i)))
    show star (Rqc.weyl q (S (i, Fin.natAdd p (τ c))) (y.1.1 (Fin.natAdd p c) i) (x.1.1 (Fin.natAdd p (τ c)) i)) =
      star (Rqc.weyl q (S (i, Fin.natAdd p (τ c))) (y.1.1 (π.symm (Fin.natAdd p (τ c))) i)
        (x.1.1 (Fin.natAdd p (τ c)) i))
    rw [h2' c]

section Unitary

variable [NeZero q]

theorem thrF_mul_conjTranspose_self (τ : Equiv.Perm (Fin p')) (S : Fin n × Fin (p + p') → Fin q × Fin q)
    (k : Fin n × (Fin p ⊕ Fin p')) : thrF τ S k * (thrF τ S k)ᴴ = 1 := by
  obtain ⟨i, c | c⟩ := k
  · show (Rqc.weyl q (S (i, Fin.castAdd p' c)))ᴴ * ((Rqc.weyl q (S (i, Fin.castAdd p' c)))ᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose, Rqc.conjTranspose_weyl_mul_self]
  · obtain ⟨w, hw⟩ : ∃ w : Matrix (Fin q) (Fin q) ℂ, w = Rqc.weyl q (S (i, Fin.natAdd p (τ c))) := ⟨_, rfl⟩
    have h0 : w * wᴴ = 1 := by rw [hw, Rqc.weyl_mul_conjTranspose_self]
    show ((Rqc.weyl q (S (i, Fin.natAdd p (τ c))))ᴴ)ᵀ * (((Rqc.weyl q (S (i, Fin.natAdd p (τ c))))ᴴ)ᵀ)ᴴ = 1
    rw [← hw]
    have h3 : ((wᴴ)ᵀ)ᴴ = wᵀ := by
      ext a b
      exact star_star _
    rw [h3, ← transpose_mul, h0, transpose_one]

theorem thrF_eq_one (τ : Equiv.Perm (Fin p')) {S : Fin n × Fin (p + p') → Fin q × Fin q} {i : Fin n}
    (h : ¬ ∃ c, S (i, c) ≠ 0) (k : Fin n × (Fin p ⊕ Fin p')) (hk : k.1 = i) : thrF τ S k = 1 := by
  have h0 : ∀ c, S (i, c) = 0 := fun c => by
    by_contra h'
    exact h ⟨c, h'⟩
  obtain ⟨j, c | c⟩ := k
  · have hj : j = i := hk
    show (Rqc.weyl q (S (j, Fin.castAdd p' c)))ᴴ = 1
    rw [hj, h0, Rqc.weyl_zero, conjTranspose_one]
  · have hj : j = i := hk
    show ((Rqc.weyl q (S (j, Fin.natAdd p (τ c))))ᴴ)ᵀ = 1
    rw [hj, h0, Rqc.weyl_zero, conjTranspose_one, transpose_one]

theorem exists_trace_thrF_eq_zero (τ : Equiv.Perm (Fin p')) {S : Fin n × Fin (p + p') → Fin q × Fin q} {i : Fin n}
    (h : ∃ c, S (i, c) ≠ 0) : ∃ k : Fin n × (Fin p ⊕ Fin p'), k.1 = i ∧ (thrF τ S k).trace = 0 := by
  obtain ⟨c, hc⟩ := h
  have hw : ∀ l : Fin q × Fin q, l ≠ 0 → ((Rqc.weyl q l)ᴴ).trace = 0 := fun l hl => by
    rw [trace_conjTranspose, Rqc.trace_weyl, ite_eq_right hl, star_zero]
  revert hc
  refine Fin.addCases (fun d => ?_) (fun d => ?_) c
  · intro hc
    exact ⟨(i, Sum.inl d), rfl, hw _ hc⟩
  · intro hc
    refine ⟨(i, Sum.inr (τ.symm d)), rfl, ?_⟩
    show (((Rqc.weyl q (S (i, Fin.natAdd p (τ (τ.symm d)))))ᴴ)ᵀ).trace = 0
    rw [Equiv.apply_symm_apply, trace_transpose]
    exact hw _ hc

end Unitary

end Through

/-! ### Moving a circuit to the operator -/

section Moving

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The partial transposition keeps the partial traces against operators on the copies. -/
theorem traceOut_pT_pair (N : SecOp n q p p' Unit) (W : SecOp n q p p' α) :
    traceOut ((Ops.dropU (pT N) ⊗ₖ (1 : Matrix α α ℂ)) * pT W) =
      traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * W) := by
  ext r s
  rw [Ops.traceOut_kron_mul_apply, Ops.traceOut_kron_mul_apply]
  obtain ⟨K, hK⟩ : ∃ K : PReg n q p p' → PReg n q p p' → ℂ, ∀ a b, K a b = N (a, ()) (b, ()) * W (b, r) (a, s) :=
    ⟨_, fun _ _ => rfl⟩
  have hinv : Function.Involutive fun w : PReg n q p p' × PReg n q p p' =>
      (((w.1.1, w.2.2), (w.2.1, w.1.2)) : PReg n q p p' × PReg n q p p') := fun _ => rfl
  have e1 : ∀ x x' : PReg n q (p + p') 0, Ops.dropU (pT N) x x' * pT W (x', r) (x, s) =
      K ((splitP n q p p' x).1, (splitP n q p p' x').2) ((splitP n q p p' x').1, (splitP n q p p' x).2) :=
    fun x x' => (hK _ _).symm
  have e2 : ∀ a b : PReg n q p p', K a b = Ops.dropU N a b * W (b, r) (a, s) := fun a b => hK a b
  calc ∑ x, ∑ x', Ops.dropU (pT N) x x' * pT W (x', r) (x, s)
      = ∑ x, ∑ x', K ((splitP n q p p' x).1, (splitP n q p p' x').2) ((splitP n q p p' x').1, (splitP n q p p' x).2) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => e1 x x'
    _ = ∑ a : PReg n q p p', ∑ x', K (a.1, (splitP n q p p' x').2) ((splitP n q p p' x').1, a.2) :=
        Equiv.sum_comp (splitP n q p p') fun a : PReg n q p p' =>
          ∑ x', K (a.1, (splitP n q p p' x').2) ((splitP n q p p' x').1, a.2)
    _ = ∑ a : PReg n q p p', ∑ b : PReg n q p p', K (a.1, b.2) (b.1, a.2) :=
        Finset.sum_congr rfl fun a _ => Equiv.sum_comp (splitP n q p p') fun b : PReg n q p p' => K (a.1, b.2) (b.1, a.2)
    _ = ∑ a, ∑ b, K a b := (sum_sum_involutive _ hinv K).symm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e2 a b

/-- A circuit is moved from the input to the operator on the copies. -/
theorem traceOut_mul_chanList (l : List (Edge n)) (N : SecOp n q p p' Unit) (W : SecOp n q p p' α) :
    traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * chanList p p' α l W) =
      traceOut ((Ops.dropU (chanList p p' Unit l.reverse N) ⊗ₖ (1 : Matrix α α ℂ)) * W) := by
  rw [← traceOut_pT_pair N, ← traceOut_pT_pair (chanList p p' Unit l.reverse N), pT_chanList, pT_chanList]
  ext r s
  rw [Ops.traceOut_dropU_mul, Ops.traceOut_dropU_mul, Ops.refBlock_chanList, Ops.trace_chanList_reverse_mul]

theorem chanList_one (l : List (Edge n)) : chanList (q := q) p p' α l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, (isCondExp_gateCE p p' α e).map_one, ih]

theorem chanList_conjTranspose (l : List (Edge n)) (X : SecOp n q p p' α) :
    chanList p p' α l Xᴴ = (chanList p p' α l X)ᴴ := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih => rw [chanList_cons, chanList_cons, (isCondExp_gateCE p p' α e).map_conjTranspose, ih]

theorem chanList_mul_fixed {R : SecOp n q p p' α} (hR : ∀ e, gateCE p p' α e R = R) (l : List (Edge n))
    (X : SecOp n q p p' α) : chanList p p' α l (X * R) = chanList p p' α l X * R := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    have h := (isCondExp_gateCE p p' α e).mul_right X R
    rw [hR e] at h
    rw [chanList_cons, chanList_cons, h, ih]

/-- The gates fix the permutations of the copies that are through. -/
theorem gateCE_thrOp [NeZero q] {π : Equiv.Perm (Fin (p + p'))} {σ : Equiv.Perm (Fin p)} {τ : Equiv.Perm (Fin p')}
    (h1 : ∀ c, π (Fin.castAdd p' c) = Fin.castAdd p' (σ c)) (h2 : ∀ c, π (Fin.natAdd p c) = Fin.natAdd p (τ c))
    (e : Edge n) : gateCE p p' Unit e (thrOp n q σ τ) = thrOp n q σ τ := by
  have h3 : mixT (thrF τ (0 : Fin n × Fin (p + p') → Fin q × Fin q)) = 1 := by
    rw [← mixT_one]
    exact congrArg mixT (funext fun k => thrF_eq_one τ (fun h => h.elim fun _ hc => hc rfl) k rfl)
  have h4 : pT (thrOp n q σ τ) = permR n q Unit π := by
    have h := pT_mixT_mul_thrOp h1 h2 (0 : Fin n × Fin (p + p') → Fin q × Fin q)
    rwa [h3, Matrix.one_mul, strOp_zero, conjTranspose_one, Matrix.one_mul] at h
  have h5 : gateCE (p + p') 0 Unit e (permR n q Unit π) = permR n q Unit π := by
    have h := gateCE_permR_mul e π (1 : SecOp n q (p + p') 0 Unit)
    rwa [(isCondExp_gateCE (p + p') 0 Unit e).map_one, Matrix.mul_one] at h
  have h6 : pT (gateCE p p' Unit e (thrOp n q σ τ) - thrOp n q σ τ) = 0 := by
    rw [map_sub, pT_gateCE, h4, h5, sub_self]
  have h7 : hsN (0 : SecOp n q (p + p') 0 Unit) = 0 := by
    unfold hsN
    rw [Matrix.mul_zero, trace_zero, Complex.zero_re]
  have h8 : hsN (gateCE p p' Unit e (thrOp n q σ τ) - thrOp n q σ τ) = 0 := by
    rw [← hsN_pT, h6, h7]
  exact sub_eq_zero.1 (eq_zero_of_hsN h8)

/-- **The components for a permutation that is through**: it is enough to bound the partial traces against products of testers,
times one unitary `R` that is fixed by the gates. -/
theorem exists_through (hq : 1 ≤ q) {π : Equiv.Perm (Fin (p + p'))} (hπ : IsThrough p p' π) :
    ∃ R : SecOp n q p p' Unit, R * Rᴴ = 1 ∧ (∀ e, gateCE p p' Unit e R = R) ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Fin n)) (W W₀ : SecOp n q p p' α) (u : ℝ), 0 ≤ u →
        (∀ E : Fin n → SecOp n q p p' Unit, (∀ i ∈ B, SiteTester n q p p' i (E i)) →
          siteProd B E * (siteProd B E)ᴴ = 1 →
            hsN (traceOut ((Ops.dropU (siteProd B E * R) ⊗ₖ (1 : Matrix α α ℂ)) * W)) ≤ u ^ 2 * hsN (traceOut W₀)) →
          compNorm π B (pT W) ≤ (q : ℝ) ^ ((p + p') * B.card) * u * refNorm (pT W₀) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨σ, τ, h1, h2⟩ := exists_perms hπ
  refine ⟨thrOp n q σ τ, thrOp_mul_conjTranspose_self σ τ, gateCE_thrOp h1 h2, ?_⟩
  intro α _ _ B W W₀ u hu h
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hN : 0 ≤ u ^ 2 * hsN (traceOut W₀) := mul_nonneg (sq_nonneg u) (hsN_nonneg _)
  have h0 : ∀ S : Fin n × Fin (p + p') → Fin q × Fin q, HasSupp B S →
      hsN (traceOut ((Ops.dropU ((strOp S)ᴴ * permR n q Unit π) ⊗ₖ (1 : Matrix α α ℂ)) * pT W)) ≤
        u ^ 2 * hsN (traceOut W₀) := by
    intro S hS
    have hF : ∀ k : Fin n × (Fin p ⊕ Fin p'), k.1 ∉ B → thrF τ S k = 1 := fun k hk =>
      thrF_eq_one τ (fun h' => hk ((hS k.1).2 h')) k rfl
    have e1 := siteProd_mixT (B := B) (thrF τ S) hF
    have e2 : ∀ i ∈ B, SiteTester n q p p' i (mixT (siteF (thrF τ S) i)) := by
      intro i hi
      obtain ⟨k, hk, hk0⟩ := exists_trace_thrF_eq_zero τ ((hS i).1 hi)
      exact siteTester_mixT (thrF_mul_conjTranspose_self τ S) hk hk0
    have e3 : siteProd B (fun i => mixT (siteF (thrF τ S) i)) *
        (siteProd B fun i => mixT (siteF (thrF τ S) i))ᴴ = 1 := by
      rw [e1]
      exact mixT_mul_conjTranspose_self (thrF_mul_conjTranspose_self τ S)
    have h4 := h (fun i => mixT (siteF (thrF τ S) i)) e2 e3
    rw [e1, ← traceOut_pT_pair, pT_mixT_mul_thrOp h1 h2 S] at h4
    exact h4
  have h3 := hsN_siteComp_permR_le (α := α) hq π B (pT W) h0 hN
  have h4 : hsN (siteComp B (permR n q α π * pT W)) = compNorm π B (pT W) ^ 2 := (hsNorm_sq _).symm
  have hQ : (0 : ℝ) < (q : ℝ) ^ (n * (p + p')) := pow_pos hq0 _
  rw [h4, hsN_traceOut_eq_refNorm hq W₀, mul_comm (p + p') n] at h3
  have h5 : compNorm π B (pT W) ^ 2 ≤ ((q : ℝ) ^ ((p + p') * B.card) * u * refNorm (pT W₀)) ^ 2 := by
    refine le_of_mul_le_mul_left (h3.trans (le_of_eq ?_)) hQ
    ring
  have h6 : 0 ≤ (q : ℝ) ^ ((p + p') * B.card) * u * refNorm (pT W₀) :=
    mul_nonneg (mul_nonneg (pow_nonneg hq0.le _) hu) (hsNorm_nonneg _)
  exact (abs_le_of_sq_le_sq' h5 h6).2

end Moving

/-! ### Contractions against a positive semidefinite matrix -/

section Contractions

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem posSemidef_kron_quad {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (K : Matrix ((ι × κ) × ι) κ ℂ) :
    (Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ M) * K).PosSemidef := by
  obtain ⟨m, hm⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hM
  rw [hm, ← conj_kron_sq]
  exact posSemidef_conjTranspose_mul_self _

/-- The reduced operator of `(M ⊗ 1) Y` is monotone in `M`. -/
theorem hsN_traceOut_mono {M N : Matrix ι ι ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) (h : (N - M).PosSemidef)
    {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef) :
    hsN (traceOut ((M ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ≤ hsN (traceOut ((N ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) := by
  obtain ⟨K, hK⟩ := exists_traceOut_factor hY
  have h1 := posSemidef_kron_quad hM K
  have h2 := posSemidef_kron_quad hN K
  have h3 := posSemidef_kron_quad h K
  have e1 : (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (N - M) =
      (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ N - (1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ M := by
    ext a b
    show (1 : Matrix (ι × κ) (ι × κ) ℂ) a.1 b.1 * (N a.2 b.2 - M a.2 b.2) =
      (1 : Matrix (ι × κ) (ι × κ) ℂ) a.1 b.1 * N a.2 b.2 - (1 : Matrix (ι × κ) (ι × κ) ℂ) a.1 b.1 * M a.2 b.2
    exact mul_sub _ _ _
  have e2 : Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ (N - M)) * K =
      (1 : ℝ) • (Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ N) * K) -
        Kᴴ * ((1 : Matrix (ι × κ) (ι × κ) ℂ) ⊗ₖ M) * K := by
    rw [e1, Matrix.mul_sub, Matrix.sub_mul, one_smul]
  rw [e2] at h3
  have h4 := hsN_le_of_posSemidef_sub h1 h2 zero_le_one h3
  rw [← hK M, ← hK N, Ops.hsN_transpose, Ops.hsN_transpose, one_pow, one_mul] at h4
  exact h4

/-- A contraction does not increase the reduced operator. -/
theorem hsN_traceOut_contr_le {O : Matrix ι ι ℂ} (hO : (1 - O * Oᴴ).PosSemidef) {Y : Matrix (ι × κ) (ι × κ) ℂ}
    (hY : Y.PosSemidef) : hsN (traceOut ((O ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ≤ hsN (traceOut Y) := by
  have h1 := hsN_traceOut_mul_sq_le_left O hY
  have h2 := hsN_traceOut_mono (posSemidef_self_mul_conjTranspose O) PosSemidef.one hO hY
  have e : ((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * Y = Y := by rw [one_kronecker_one, Matrix.one_mul]
  rw [e] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (hsN_nonneg _))
  rw [← sq] at h3
  exact (abs_le_of_sq_le_sq' h3 (hsN_nonneg _)).2

/-- If the square of `O` is at most a projection `P` of small weight, the reduced operator of `(O ⊗ 1) Y` is small. -/
theorem hsN_traceOut_small {O P : Matrix ι ι ℂ} (hP : P.PosSemidef) {Y : Matrix (ι × κ) (ι × κ) ℂ} (hY : Y.PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) (h : hsN (traceOut ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ≤ ε ^ 2 * hsN (traceOut Y))
    (hO : (P - O * Oᴴ).PosSemidef ∨ (P - Oᴴ * O).PosSemidef) :
    hsN (traceOut ((O ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ≤ ε * hsN (traceOut Y) := by
  have h0 := hsN_nonneg (traceOut Y)
  have h1 : hsN (traceOut ((O ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ^ 2 ≤
      hsN (traceOut ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) * hsN (traceOut Y) := by
    rcases hO with hO | hO
    · exact (hsN_traceOut_mul_sq_le_left O hY).trans (mul_le_mul_of_nonneg_right
        (hsN_traceOut_mono (posSemidef_self_mul_conjTranspose O) hP hO hY) h0)
    · exact (hsN_traceOut_mul_sq_le_right O hY).trans (mul_le_mul_of_nonneg_right
        (hsN_traceOut_mono (posSemidef_conjTranspose_mul_self O) hP hO hY) h0)
  have h2 : hsN (traceOut ((O ⊗ₖ (1 : Matrix κ κ ℂ)) * Y)) ^ 2 ≤ (ε * hsN (traceOut Y)) ^ 2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_right h h0).trans (le_of_eq ?_))
    ring
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hε h0)).2

omit [DecidableEq ι] in
theorem kronOne_mul_kronOne (A B : Matrix ι ι ℂ) :
    (A ⊗ₖ (1 : Matrix κ κ ℂ)) * (B ⊗ₖ (1 : Matrix κ κ ℂ)) = (A * B) ⊗ₖ (1 : Matrix κ κ ℂ) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq ι] in
/-- An operator on the copies can be moved around the partial trace. -/
theorem traceOut_mul_kronOne (A : Matrix ι ι ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    traceOut (X * (A ⊗ₖ (1 : Matrix κ κ ℂ))) = traceOut ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * X) := by
  ext r s
  rw [Ops.traceOut_eq_trace, Ops.traceOut_eq_trace, Ops.refBlock_mul_kronOne, Ops.refBlock_kronOne_mul, trace_mul_comm]

theorem traceOut_add {m k : Type} [Fintype m] (X Z : Matrix (m × k) (m × k) ℂ) : traceOut (X + Z) = traceOut X + traceOut Z := by
  ext r s
  exact Finset.sum_add_distrib

theorem hsN_add_le {k : Type} [Fintype k] (X Z : Matrix k k ℂ) : hsN (X + Z) ≤ 2 * hsN X + 2 * hsN Z := by
  have h1 := hsNorm_add_le X Z
  have h2 : hsNorm (X + Z) ^ 2 ≤ (hsNorm X + hsNorm Z) ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg _) h1 2
  have h3 : (hsNorm X + hsNorm Z) ^ 2 = 2 * hsNorm X ^ 2 + 2 * hsNorm Z ^ 2 - (hsNorm X - hsNorm Z) ^ 2 := by ring
  have h4 := sq_nonneg (hsNorm X - hsNorm Z)
  rw [h3, hsNorm_sq, hsNorm_sq, hsNorm_sq] at h2
  linarith only [h2, h4]

/-- **The part that a projection cuts off**, seen by a contraction: the reduced operator is small. -/
theorem hsN_traceOut_cut_le {a P : Matrix ι ι ℂ} (h1 : (1 - a * aᴴ).PosSemidef) (h2 : (1 - aᴴ * a).PosSemidef)
    (hPh : Pᴴ = P) (hPi : P * P = P) {W : Matrix (ι × κ) (ι × κ) ℂ} (hW : W.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε)
    (h : hsN (traceOut ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * W)) ≤ ε ^ 2 * hsN (traceOut W)) :
    hsN (traceOut ((a ⊗ₖ (1 : Matrix κ κ ℂ)) *
      (W - ((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ)) * W * ((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ))))) ≤ 4 * ε * hsN (traceOut W) := by
  have hP : P.PosSemidef := by
    have h3 := posSemidef_conjTranspose_mul_self P
    rwa [hPh, hPi] at h3
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPi, sub_self, sub_zero]
  obtain ⟨p, hp⟩ : ∃ p : Matrix (ι × κ) (ι × κ) ℂ, p = P ⊗ₖ (1 : Matrix κ κ ℂ) := ⟨_, rfl⟩
  have hq : (1 - P) ⊗ₖ (1 : Matrix κ κ ℂ) = 1 - p := by
    have e : (1 : Matrix (ι × κ) (ι × κ) ℂ) = (1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ) := one_kronecker_one.symm
    rw [hp, e]
    ext x y
    show (1 - P) x.1 y.1 * (1 : Matrix κ κ ℂ) x.2 y.2 =
      (1 : Matrix ι ι ℂ) x.1 y.1 * (1 : Matrix κ κ ℂ) x.2 y.2 - P x.1 y.1 * (1 : Matrix κ κ ℂ) x.2 y.2
    rw [Matrix.sub_apply, sub_mul]
  have e1 : W - ((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ)) * W * ((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ)) =
      p * W + ((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ)) * W * p := by
    rw [hq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  -- the two terms
  have e2 : traceOut ((a ⊗ₖ (1 : Matrix κ κ ℂ)) * (p * W)) = traceOut (((a * P) ⊗ₖ (1 : Matrix κ κ ℂ)) * W) := by
    rw [hp, ← Matrix.mul_assoc, kronOne_mul_kronOne]
  have e3 : traceOut ((a ⊗ₖ (1 : Matrix κ κ ℂ)) * (((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ)) * W * p)) =
      traceOut (((P * (a * (1 - P))) ⊗ₖ (1 : Matrix κ κ ℂ)) * W) := by
    rw [hp, ← Matrix.mul_assoc, traceOut_mul_kronOne, ← Matrix.mul_assoc (a ⊗ₖ (1 : Matrix κ κ ℂ)), kronOne_mul_kronOne,
      ← Matrix.mul_assoc, kronOne_mul_kronOne]
  have o1 : (P - (a * P)ᴴ * (a * P)).PosSemidef := by
    have e : P - (a * P)ᴴ * (a * P) = Pᴴ * (1 - aᴴ * a) * P := by
      rw [conjTranspose_mul, hPh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPi]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact h2.conjTranspose_mul_mul_same P
  have o2 : (P - (P * (a * (1 - P))) * (P * (a * (1 - P)))ᴴ).PosSemidef := by
    have c1 : (P * (a * (1 - P))) * (P * (a * (1 - P)))ᴴ = P * (a * ((1 - P) * (aᴴ * P))) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPh]
      calc P * (a * (1 - P)) * ((1 - P) * aᴴ * P) = P * (a * ((1 - P) * (1 - P) * (aᴴ * P))) := by
            simp only [Matrix.mul_assoc]
        _ = P * (a * ((1 - P) * (aᴴ * P))) := by rw [hQ]
    have c2 : (P * (a * P)) * (P * (a * P))ᴴ = P * (a * (P * (aᴴ * P))) := by
      rw [conjTranspose_mul, conjTranspose_mul, hPh]
      calc P * (a * P) * (P * aᴴ * P) = P * (a * (P * P * (aᴴ * P))) := by simp only [Matrix.mul_assoc]
        _ = P * (a * (P * (aᴴ * P))) := by rw [hPi]
    have c3 : Pᴴ * (1 - a * aᴴ) * P = P - P * (a * (aᴴ * P)) := by
      rw [hPh, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPi]
      simp only [Matrix.mul_assoc]
    have e : P - (P * (a * (1 - P))) * (P * (a * (1 - P)))ᴴ =
        Pᴴ * (1 - a * aᴴ) * P + (P * (a * P)) * (P * (a * P))ᴴ := by
      rw [c1, c2, c3, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    rw [e]
    exact (h1.conjTranspose_mul_mul_same P).add (posSemidef_self_mul_conjTranspose _)
  have b1 := hsN_traceOut_small hP hW hε h (Or.inr o1)
  have b2 := hsN_traceOut_small hP hW hε h (Or.inl o2)
  rw [e1, Matrix.mul_add, traceOut_add, e2, e3]
  have b3 := hsN_add_le (traceOut (((a * P) ⊗ₖ (1 : Matrix κ κ ℂ)) * W))
    (traceOut (((P * (a * (1 - P))) ⊗ₖ (1 : Matrix κ κ ℂ)) * W))
  linarith only [b1, b2, b3]

end Contractions

/-! ### Averages of operators -/

section Averages

theorem real_smul_eq {m k : Type*} (w : ℝ) (X : Matrix m k ℂ) : w • X = ((w : ℝ) : ℂ) • X := by
  ext a b
  show w • X a b = ((w : ℝ) : ℂ) • X a b
  rw [Complex.real_smul, smul_eq_mul]

theorem hsN_avg_le {J κ : Type} [Fintype J] [Fintype κ] {w : ℝ} (hw : 0 ≤ w) (hw1 : ∑ _i : J, w = 1)
    (X : J → Matrix κ κ ℂ) : hsN (∑ i, w • X i) ≤ ∑ i, w * hsN (X i) := by
  have h := hsN_sum_smul_le (w := fun _ : J => w) (fun _ => hw) hw1 X
  have e : ∑ i, w • X i = ∑ i, ((w : ℝ) : ℂ) • X i := Finset.sum_congr rfl fun i _ => real_smul_eq w (X i)
  rw [e]
  exact h

theorem re_trace_sq_mul {m : Type} [Fintype m] (A z : Matrix m m ℂ) : (A * Aᴴ * (zᴴ * z)).trace.re = hsN (z * A) := by
  have h : (A * Aᴴ * (zᴴ * z)).trace = ((z * A)ᴴ * (z * A)).trace := by
    calc (A * Aᴴ * (zᴴ * z)).trace = (A * (Aᴴ * (zᴴ * z))).trace := by rw [Matrix.mul_assoc]
      _ = (Aᴴ * (zᴴ * z) * A).trace := trace_mul_comm _ _
      _ = ((z * A)ᴴ * (z * A)).trace := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
  exact congrArg Complex.re h

/-- The square of an average is at most the average of the squares. -/
theorem re_trace_avg_sq_le {J m : Type} [Fintype J] [Fintype m] [DecidableEq m] {w : ℝ} (hw : 0 ≤ w)
    (hw1 : ∑ _i : J, w = 1) (A : J → Matrix m m ℂ) {y : Matrix m m ℂ} (hy : y.PosSemidef) :
    ((∑ i, w • A i) * (∑ i, w • A i)ᴴ * y).trace.re ≤ ∑ i, w * (A i * (A i)ᴴ * y).trace.re := by
  obtain ⟨z, hz⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hy
  have h := hsN_avg_le hw hw1 fun i => z * A i
  have e : z * ∑ i, w • A i = ∑ i, w • (z * A i) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
  have h1 : ∀ i, w * (A i * (A i)ᴴ * (zᴴ * z)).trace.re = w * hsN (z * A i) := fun i => by rw [re_trace_sq_mul]
  rw [hz, re_trace_sq_mul, e, Finset.sum_congr rfl fun i _ => h1 i]
  exact h

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem traceOut_dropU_sum {J : Type} [Fintype J] (w : ℝ) (A : J → SecOp n q p p' Unit) (Y : SecOp n q p p' α) :
    traceOut ((Ops.dropU (∑ i, w • A i) ⊗ₖ (1 : Matrix α α ℂ)) * Y) =
      ∑ i, w • traceOut ((Ops.dropU (A i) ⊗ₖ (1 : Matrix α α ℂ)) * Y) := by
  ext a b
  rw [Ops.traceOut_dropU_mul, Matrix.sum_apply, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, Matrix.smul_apply, Ops.traceOut_dropU_mul]

theorem traceOut_mul_sum {J ι κ : Type} [Fintype J] [Fintype ι] [Fintype κ] (w : ℝ) (N : Matrix (ι × κ) (ι × κ) ℂ)
    (X : J → Matrix (ι × κ) (ι × κ) ℂ) : traceOut (N * ∑ i, w • X i) = ∑ i, w • traceOut (N * X i) := by
  have h : N * ∑ i, w • X i = ∑ i, w • (N * X i) := by
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Matrix.mul_smul _ _ _
  rw [h]
  ext a b
  have h1 : ∀ x, (∑ i, w • (N * X i)) (x, a) (x, b) = ∑ i, w • ((N * X i) (x, a) (x, b)) := fun x => by
    simp only [Matrix.sum_apply, Matrix.smul_apply]
  calc traceOut (∑ i, w • (N * X i)) a b = ∑ x, ∑ i, w • ((N * X i) (x, a) (x, b)) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ i, ∑ x, w • ((N * X i) (x, a) (x, b)) := Finset.sum_comm
    _ = ∑ i, (w • traceOut (N * X i)) a b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.smul_apply]
        show _ = w • ∑ x, (N * X i) (x, a) (x, b)
        rw [Finset.smul_sum]
    _ = (∑ i, w • traceOut (N * X i)) a b := by rw [Matrix.sum_apply]

/-- The partial trace of the averaged output, with the average moved to the operator. -/
theorem traceOut_mul_matchOut (s : ℕ) (N : SecOp n q p p' Unit) (Y : SecOp n q p p' α) :
    traceOut ((Ops.dropU N ⊗ₖ (1 : Matrix α α ℂ)) * matchOut p p' α n s Y) =
      ∑ σ : Fin s → Equiv.Perm (Fin n), (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ)⁻¹ •
        traceOut ((Ops.dropU (chanList p p' Unit (matchSched σ).reverse N) ⊗ₖ (1 : Matrix α α ℂ)) * Y) := by
  rw [matchOut_apply, traceOut_mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [traceOut_mul_chanList]

end Averages

/-! ### A state of the copies for every vector of the reference -/

section Quad

variable {n q p p' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The part of `Y` at the vector `v` of the reference. -/
def quadOp (Y : SecOp n q p p' α) (v : α → ℂ) : Matrix (PReg n q p p') (PReg n q p p') ℂ :=
  Matrix.of fun x y => ∑ a, ∑ b, star (v a) * Y (x, a) (y, b) * v b

theorem posSemidef_quadOp {Y : SecOp n q p p' α} (hY : Y.PosSemidef) (v : α → ℂ) : (quadOp Y v).PosSemidef := by
  obtain ⟨z, hz⟩ := Rqc.exists_eq_conjTranspose_mul_self_of_posSemidef hY
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (PReg n q p p' × α) (PReg n q p p') ℂ, ∀ c y, Z c y = ∑ b, z c (y, b) * v b :=
    ⟨Matrix.of fun c y => ∑ b, z c (y, b) * v b, fun _ _ => rfl⟩
  have h : quadOp Y v = Zᴴ * Z := by
    ext x y
    have h1 : ∀ a b, star (v a) * Y (x, a) (y, b) * v b = ∑ c, star (z c (x, a) * v a) * (z c (y, b) * v b) := by
      intro a b
      rw [hz, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [conjTranspose_apply, star_mul']
      ring
    have h2 : ∀ c, Zᴴ x c * Z c y = ∑ a, ∑ b, star (z c (x, a) * v a) * (z c (y, b) * v b) := by
      intro c
      rw [conjTranspose_apply, hZ, hZ, star_sum, Finset.sum_mul_sum]
    calc quadOp Y v x y = ∑ a, ∑ b, ∑ c, star (z c (x, a) * v a) * (z c (y, b) * v b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
      _ = ∑ a, ∑ c, ∑ b, star (z c (x, a) * v a) * (z c (y, b) * v b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, star (z c (x, a) * v a) * (z c (y, b) * v b) := Finset.sum_comm
      _ = ∑ c, Zᴴ x c * Z c y := Finset.sum_congr rfl fun c _ => (h2 c).symm
      _ = (Zᴴ * Z) x y := (Matrix.mul_apply).symm
  rw [h]
  exact posSemidef_conjTranspose_mul_self Z

theorem trace_dropU (M : SecOp n q p p' Unit) : (Ops.dropU M).trace = M.trace := by
  show ∑ x, M (x, ()) (x, ()) = ∑ c : PReg n q p p' × Unit, M c c
  rw [Fintype.sum_prod_type (f := fun c : PReg n q p p' × Unit => M c c)]
  exact Finset.sum_congr rfl fun x _ => (Fintype.sum_unique fun u : Unit => M (x, u) (x, u)).symm

theorem dropU_one : Ops.dropU (1 : SecOp n q p p' Unit) = 1 := by
  have h : (1 : SecOp n q p p' Unit) = (1 : Matrix (PReg n q p p') (PReg n q p p') ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ) :=
    one_kronecker_one.symm
  exact (congrArg Ops.dropU h).trans (Ops.dropU_kronOne _)

theorem posSemidef_one_sub_dropU {A : SecOp n q p p' Unit} (h : (1 - A).PosSemidef) :
    (1 - Ops.dropU A).PosSemidef := by
  have h1 : 1 - Ops.dropU A = Ops.dropU (1 - A) :=
    (congrArg (fun M => M - Ops.dropU A) (dropU_one (n := n) (q := q) (p := p) (p' := p')).symm).trans rfl
  rw [h1]
  exact h.submatrix _

theorem posSemidef_quadOp_kron {Y : SecOp n q p p' α} (hY : Y.PosSemidef) (v : α → ℂ) :
    (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)).PosSemidef := (posSemidef_quadOp hY v).kronecker PosSemidef.one

end Quad

theorem typ_quadOp {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α] {x : ℝ} {Y : SecOp n q (r + 1) (r' + 1) α}
    (hT : Typ x Y) (v : α → ℂ) : Typ (α := Unit) x (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  intro V i j hV
  have h := hT V i j hV
  rw [latPair_eq_kron_unit] at h
  rw [latPair_eq_kron_unit]
  obtain ⟨L, hL⟩ : ∃ L : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ,
      L = Matrix.of fun x x' : PReg n q (r + 1) (r' + 1) => latPair Unit V i j (x, ()) (x', ()) := ⟨_, rfl⟩
  rw [← hL] at h ⊢
  have h1 : L * quadOp Y v = 0 := by
    ext x y
    have h2 : ∀ a b, ∑ x', L x x' * Y (x', a) (y, b) = 0 := fun a b => by
      rw [← Ops.kronOne_mul_apply L Y x a (y, b), h, Matrix.zero_apply]
    calc (L * quadOp Y v) x y = ∑ x', ∑ a, ∑ b, star (v a) * (L x x' * Y (x', a) (y, b)) * v b := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x' _ => ?_
          show L x x' * ∑ a, ∑ b, star (v a) * Y (x', a) (y, b) * v b = _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = ∑ a, ∑ x', ∑ b, star (v a) * (L x x' * Y (x', a) (y, b)) * v b := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ x', star (v a) * (L x x' * Y (x', a) (y, b)) * v b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, ∑ b, star (v a) * (∑ x', L x x' * Y (x', a) (y, b)) * v b := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = 0 := by
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          rw [h2 a b, mul_zero, zero_mul]
  rw [kronOne_mul_kronOne, h1, zero_kronecker]

/-! ### The three bounds on partial traces -/

section Bounds

variable {n q r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- An evolved unitary, times a unitary that is fixed by the gates, is a contraction on both sides. -/
theorem contr_evolved {p p' : ℕ} {D R : SecOp n q p p' Unit} (hD : D * Dᴴ = 1) (hR : R * Rᴴ = 1)
    (hRe : ∀ e, gateCE p p' Unit e R = R) (l : List (Edge n)) :
    (1 - Ops.dropU (chanList p p' Unit l (D * R)) * (Ops.dropU (chanList p p' Unit l (D * R)))ᴴ).PosSemidef ∧
      (1 - (Ops.dropU (chanList p p' Unit l (D * R)))ᴴ * Ops.dropU (chanList p p' Unit l (D * R))).PosSemidef := by
  have hD' : Dᴴ * D = 1 := mul_eq_one_comm.1 hD
  have hR' : Rᴴ * R = 1 := mul_eq_one_comm.1 hR
  have k1 := posSemidef_chanList_mul_conjTranspose_sub l D
  have k2 := posSemidef_chanList_mul_conjTranspose_sub l Dᴴ
  rw [hD, chanList_one] at k1
  rw [conjTranspose_conjTranspose, hD', chanList_one, chanList_conjTranspose, conjTranspose_conjTranspose] at k2
  obtain ⟨C, hC⟩ : ∃ C : SecOp n q p p' Unit, C = chanList p p' Unit l D := ⟨_, rfl⟩
  rw [← hC] at k1 k2
  rw [chanList_mul_fixed hRe l D, ← hC]
  have a1 : (C * R) * (C * R)ᴴ = C * Cᴴ := by
    rw [conjTranspose_mul]
    calc C * R * (Rᴴ * Cᴴ) = C * (R * Rᴴ) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = C * Cᴴ := by rw [hR, Matrix.mul_one]
  have a2 : 1 - (C * R)ᴴ * (C * R) = Rᴴ * (1 - Cᴴ * C) * R := by
    rw [conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hR']
    simp only [Matrix.mul_assoc]
  constructor
  · rw [Ops.dropU_conjTranspose, ← Ops.dropU_mul]
    refine posSemidef_one_sub_dropU ?_
    rw [a1]
    exact k1
  · rw [Ops.dropU_conjTranspose, ← Ops.dropU_mul]
    refine posSemidef_one_sub_dropU ?_
    rw [a2]
    exact k2.conjTranspose_mul_mul_same R

/-- **The output of the layers against testers.** -/
theorem hsN_traceOut_matchOut_le {x c : ℝ} (hc : 0 ≤ c) {s : ℕ} {B : Finset (Fin n)} (h : TesterBound q r r' x s B c)
    {R : SecOp n q (r + 1) (r' + 1) Unit} (hR : R * Rᴴ = 1) (hRe : ∀ e, gateCE (r + 1) (r' + 1) Unit e R = R)
    {E : Fin n → SecOp n q (r + 1) (r' + 1) Unit} (hE : ∀ i ∈ B, SiteTester n q (r + 1) (r' + 1) i (E i))
    {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) (hT : Typ x Y) :
    hsN (traceOut ((Ops.dropU (siteProd B E * R) ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n s Y)) ≤
      c * hsN (traceOut Y) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ)⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  have hw1 : ∑ _σ : Fin s → Equiv.Perm (Fin n), w = 1 := by
    rw [hw]
    exact sum_matchWeight s
  obtain ⟨A, hA⟩ : ∃ A : (Fin s → Equiv.Perm (Fin n)) → SecOp n q (r + 1) (r' + 1) Unit, ∀ σ, A σ =
      chanList (r + 1) (r' + 1) Unit (matchSched σ).reverse (siteProd B E * R) := ⟨_, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : SecOp n q (r + 1) (r' + 1) Unit, M = ∑ σ, w • A σ := ⟨_, rfl⟩
  have e1 : traceOut ((Ops.dropU (siteProd B E * R) ⊗ₖ (1 : Matrix α α ℂ)) * matchOut (r + 1) (r' + 1) α n s Y) =
      traceOut ((Ops.dropU M ⊗ₖ (1 : Matrix α α ℂ)) * Y) := by
    rw [traceOut_mul_matchOut, hM, traceOut_dropU_sum, ← hw]
    exact Finset.sum_congr rfl fun σ _ => by rw [hA]
  -- the squares
  have e2 : ∀ (σ : Fin s → Equiv.Perm (Fin n)) (y : SecOp n q (r + 1) (r' + 1) Unit), (A σ * (A σ)ᴴ * y).trace.re =
      (evolvedProd (List.ofFn (Ops.revEquiv n s σ)) B E * (evolvedProd (List.ofFn (Ops.revEquiv n s σ)) B E)ᴴ *
        y).trace.re := by
    intro σ y
    have e : evolvedProd (List.ofFn (Ops.revEquiv n s σ)) B E =
        chanList (r + 1) (r' + 1) Unit (matchSched σ).reverse (siteProd B E) := by
      unfold evolvedProd
      rw [Ops.layersOf_revEquiv]
    have e' : A σ * (A σ)ᴴ = evolvedProd (List.ofFn (Ops.revEquiv n s σ)) B E *
        (evolvedProd (List.ofFn (Ops.revEquiv n s σ)) B E)ᴴ := by
      rw [e, hA, chanList_mul_fixed hRe, conjTranspose_mul]
      obtain ⟨C, hC⟩ : ∃ C : SecOp n q (r + 1) (r' + 1) Unit,
        C = chanList (r + 1) (r' + 1) Unit (matchSched σ).reverse (siteProd B E) := ⟨_, rfl⟩
      rw [← hC]
      calc C * R * (Rᴴ * Cᴴ) = C * (R * Rᴴ) * Cᴴ := by simp only [Matrix.mul_assoc]
        _ = C * Cᴴ := by rw [hR, Matrix.mul_one]
    rw [e']
  have e3 : ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ x y →
      (M * Mᴴ * y).trace.re ≤ c * y.trace.re := by
    intro y hy hyT
    refine le_trans ?_ (h E hE y hy hyT)
    rw [hM]
    refine (re_trace_avg_sq_le hw0 hw1 A hy).trans (le_of_eq ?_)
    unfold MatchWeak.listAvg
    rw [← hw, ← Finset.mul_sum]
    refine congrArg (fun z : ℝ => w * z) ?_
    exact Fintype.sum_equiv (Ops.revEquiv n s) _ _ fun σ => e2 σ y
  have h1 : hsN (traceOut (((Ops.dropU M * (Ops.dropU M)ᴴ) ⊗ₖ (1 : Matrix α α ℂ)) * Y)) ≤ c ^ 2 * hsN (traceOut Y) := by
    refine hsN_traceOut_le_of_forall (posSemidef_self_mul_conjTranspose _) hY hc fun v => ?_
    have h2 := e3 (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)) (posSemidef_quadOp_kron hY v) (typ_quadOp hT v)
    rw [← trace_dropU, ← trace_dropU (quadOp Y v ⊗ₖ (1 : Matrix Unit Unit ℂ)), Ops.dropU_mul, Ops.dropU_mul,
      Ops.dropU_kronOne, ← Ops.dropU_conjTranspose] at h2
    exact h2
  have h0 := hsN_nonneg (traceOut Y)
  have h2 : hsN (traceOut ((Ops.dropU M ⊗ₖ (1 : Matrix α α ℂ)) * Y)) ^ 2 ≤ (c * hsN (traceOut Y)) ^ 2 := by
    refine (hsN_traceOut_mul_sq_le_left (Ops.dropU M) hY).trans ((mul_le_mul_of_nonneg_right h1 h0).trans (le_of_eq ?_))
    ring
  rw [e1]
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hc h0)).2

/-- **The truncation error against testers.** -/
theorem hsN_traceOut_truncErr_le {x ε : ℝ} (hε : 0 ≤ ε)
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hP : IsTrunc x P)
    {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef)
    (h : hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * W)) ≤ ε ^ 2 * hsN (traceOut W))
    {D R : SecOp n q (r + 1) (r' + 1) Unit} (hD : D * Dᴴ = 1) (hR : R * Rᴴ = 1)
    (hRe : ∀ e, gateCE (r + 1) (r' + 1) Unit e R = R) (s : ℕ) :
    hsN (traceOut ((Ops.dropU (D * R) ⊗ₖ (1 : Matrix α α ℂ)) *
      matchOut (r + 1) (r' + 1) α n s (W - truncOut P W))) ≤ 4 * ε * hsN (traceOut W) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (Fintype.card (Fin s → Equiv.Perm (Fin n)) : ℝ)⁻¹ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact inv_nonneg.2 (Nat.cast_nonneg _)
  have hw1 : ∑ _σ : Fin s → Equiv.Perm (Fin n), w = 1 := by
    rw [hw]
    exact sum_matchWeight s
  rw [traceOut_mul_matchOut, ← hw]
  refine (hsN_avg_le hw0 hw1 _).trans ?_
  have h1 : ∀ σ : Fin s → Equiv.Perm (Fin n), w * hsN (traceOut ((Ops.dropU
      (chanList (r + 1) (r' + 1) Unit (matchSched σ).reverse (D * R)) ⊗ₖ (1 : Matrix α α ℂ)) * (W - truncOut P W))) ≤
        w * (4 * ε * hsN (traceOut W)) := by
    intro σ
    obtain ⟨a1, a2⟩ := contr_evolved hD hR hRe (matchSched σ).reverse
    exact mul_le_mul_of_nonneg_left (hsN_traceOut_cut_le a1 a2 hP.herm hP.idem hW hε h) hw0
  refine (Finset.sum_le_sum fun σ _ => h1 σ).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, hw1, one_mul]

end Bounds

end TestersAux

open TestersAux

/-- **The component on the empty set.** -/
theorem compNorm_through_empty_le (hq : 1 ≤ q) {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))} (hπ : IsThrough (r + 1) (r' + 1) π)
    {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) : compNorm π ∅ (pT Y) ≤ refNorm (pT Y) := by
  obtain ⟨R, hR, hRe, h⟩ := exists_through (n := n) hq hπ
  have h1 : ∀ E : Fin n → SecOp n q (r + 1) (r' + 1) Unit,
      (∀ i ∈ (∅ : Finset (Fin n)), SiteTester n q (r + 1) (r' + 1) i (E i)) →
        siteProd ∅ E * (siteProd ∅ E)ᴴ = 1 →
          hsN (traceOut ((Ops.dropU (siteProd ∅ E * R) ⊗ₖ (1 : Matrix α α ℂ)) * Y)) ≤ 1 ^ 2 * hsN (traceOut Y) := by
    intro E _ hU
    have h2 := (contr_evolved hU hR hRe []).1
    rw [chanList_nil] at h2
    rw [one_pow, one_mul]
    exact hsN_traceOut_contr_le h2 hY
  have h3 := h α ∅ Y Y 1 zero_le_one h1
  rwa [Finset.card_empty, mul_zero, pow_zero, one_mul, one_mul] at h3

/-- **The components of the output** of `s` layers, for permutations that are through. -/
theorem compNorm_through_matchOut_le (hq : 1 ≤ q) {x c : ℝ} (hc : 0 ≤ c) {s : ℕ} {B : Finset (Fin n)}
    (h : TesterBound q r r' x s B c) {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))} (hπ : IsThrough (r + 1) (r' + 1) π)
    {Y : SecOp n q (r + 1) (r' + 1) α} (hY : Y.PosSemidef) (hT : Typ x Y) :
    compNorm π B (pT (matchOut (r + 1) (r' + 1) α n s Y)) ≤
      (q : ℝ) ^ ((r + 1 + (r' + 1)) * B.card) * √c * refNorm (pT Y) := by
  obtain ⟨R, hR, hRe, h1⟩ := exists_through (n := n) hq hπ
  refine h1 α B _ Y (√c) (Real.sqrt_nonneg c) fun E hE _ => ?_
  rw [Real.sq_sqrt hc]
  exact hsN_traceOut_matchOut_le hc h hR hRe hE hY hT

/-- **The components of the truncation error**, after any number `s` of further layers. -/
theorem compNorm_through_truncErr_le (hq : 1 ≤ q) {x ε : ℝ} (hε : 0 ≤ ε)
    {P : Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ} (hP : IsTrunc x P)
    {W : SecOp n q (r + 1) (r' + 1) α} (hW : W.PosSemidef)
    (h : hsN (traceOut ((P ⊗ₖ (1 : Matrix α α ℂ)) * W)) ≤ ε ^ 2 * hsN (traceOut W))
    {π : Equiv.Perm (Fin (r + 1 + (r' + 1)))} (hπ : IsThrough (r + 1) (r' + 1) π) (s : ℕ) (B : Finset (Fin n)) :
    compNorm π B (pT (matchOut (r + 1) (r' + 1) α n s (W - truncOut P W))) ≤
      2 * (q : ℝ) ^ ((r + 1 + (r' + 1)) * B.card) * √ε * refNorm (pT W) := by
  obtain ⟨R, hR, hRe, h1⟩ := exists_through (n := n) hq hπ
  have h2 := h1 α B (matchOut (r + 1) (r' + 1) α n s (W - truncOut P W)) W (2 * √ε)
    (mul_nonneg zero_le_two (Real.sqrt_nonneg ε)) fun E _ hU => by
      have e : (2 * √ε) ^ 2 = 4 * ε := by
        rw [mul_pow, Real.sq_sqrt hε]
        norm_num
      rw [e]
      exact hsN_traceOut_truncErr_le hε hP hW h hU hR hRe s
  refine h2.trans (le_of_eq ?_)
  ring

end StrongKDesign.MatchAdd

end
