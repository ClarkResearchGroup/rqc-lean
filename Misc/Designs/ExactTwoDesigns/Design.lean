import Designs.CutBounds.ManyCuts
import Misc.Designs.ExactTwoDesigns.GateLaw
import Misc.Designs.ExactTwoDesigns.Kernel
import Misc.Designs.ExactTwoDesigns.Moments

/-!
# Exact strong 2-designs from `n` layers of brickwork

Proof of `ExactBrickwork`: `n` layers of brickwork with the independent gates `exactGates n W` have the same twirl of
two copies as Haar measure.

* `mint_pi_ofFn_prod`, `mint_pi_ofFn_reverse_prod`: for independent `g i`, the average of the conjugation with a product
  `A 0 (g 0) ⋯ A (m - 1) (g (m - 1))` is the product of the averages of the conjugations with the factors.
* `groupTwirl_chainLaw`: so the twirl of a brickwork circuit with independent gates is the product of the twirls of its
  gates. Layer `0` is the rightmost factor.
* `Acts T K`: the map `T` on operators acts on the operators `wallOp S` by the kernel `K`. A product of maps acts by the
  product of the kernels in the opposite order (`Acts.mul`).
* `eq_haarCE_of_exactKer`: a map that absorbs all one-site twirls and acts by `exactKer` is the Haar twirl. Both maps
  give functions of `S` that are fixed by all `cutAvg` and agree at `∅` and at the set of all sites.
* `groupTwirl_exactGates`, `exactBrickwork`: the circuit, and the theorem.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Products of lists -/

section Lists

variable {M N : Type*} [Monoid M] [Monoid N]

private theorem ofFn_prod_succ {m : ℕ} (f : Fin (m + 1) → M) :
    (List.ofFn f).prod = f 0 * (List.ofFn fun i : Fin m => f i.succ).prod := by
  rw [List.ofFn_succ, List.prod_cons]

private theorem ofFn_reverse_prod_succ {m : ℕ} (f : Fin (m + 1) → M) :
    (List.ofFn f).reverse.prod = (List.ofFn fun i : Fin m => f i.succ).reverse.prod * f 0 := by
  rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

private theorem map_ofFn_prod (φ : M →* N) {m : ℕ} (g : Fin m → M) :
    φ (List.ofFn g).prod = (List.ofFn fun i => φ (g i)).prod := by
  have h : (List.ofFn g).map φ = List.ofFn (φ ∘ g) := by rw [List.map_ofFn]
  exact (map_list_prod φ _).trans (congrArg List.prod h)

private theorem map_ofFn_reverse_prod (φ : M →* N) {m : ℕ} (g : Fin m → M) :
    φ (List.ofFn g).reverse.prod = (List.ofFn fun i => φ (g i)).reverse.prod := by
  have h : (List.ofFn g).reverse.map φ = (List.ofFn (φ ∘ g)).reverse := by rw [List.map_reverse, List.map_ofFn]
  exact (map_list_prod φ _).trans (congrArg List.prod h)

private theorem prod_reverse_of_commute (l : List M) (h : ∀ a ∈ l, ∀ b ∈ l, Commute a b) :
    l.reverse.prod = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : Commute a l.prod :=
      Commute.list_prod_right _ _ fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
      ih fun b hb c hc => h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)]
    exact h1.symm.eq

/-- If each factor of a product absorbs `R` or commutes with `R`, so does the product. If one of them absorbs `R`, the
product absorbs `R`. -/
private theorem prod_absorb {R : M} (l : List M)
    (h : ∀ T ∈ l, T * R = T ∨ T * R = R * T) :
    (l.prod * R = l.prod ∨ l.prod * R = R * l.prod) ∧ ((∃ T ∈ l, T * R = T) → l.prod * R = l.prod) := by
  induction l with
  | nil =>
    refine ⟨Or.inr ?_, ?_⟩
    · rw [List.prod_nil, one_mul, mul_one]
    · rintro ⟨T, hT, -⟩
      exact absurd hT (by simp)
  | cons T l ih =>
    obtain ⟨h1, h2⟩ := ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT')
    rw [List.prod_cons]
    have k1 : l.prod * R = l.prod → T * l.prod * R = T * l.prod := fun hl => by rw [mul_assoc, hl]
    have k2 : l.prod * R = R * l.prod → T * R = T → T * l.prod * R = T * l.prod := fun hl hT => by
      rw [mul_assoc, hl, ← mul_assoc, hT]
    have k3 : l.prod * R = R * l.prod → T * R = R * T → T * l.prod * R = R * (T * l.prod) := fun hl hT => by
      rw [mul_assoc, hl, ← mul_assoc, hT, mul_assoc]
    constructor
    · rcases h1 with hl | hl
      · exact Or.inl (k1 hl)
      · rcases h T List.mem_cons_self with hT | hT
        · exact Or.inl (k2 hl hT)
        · exact Or.inr (k3 hl hT)
    · rintro ⟨T', hT', hR⟩
      rcases List.mem_cons.1 hT' with h3 | h3
      · rw [h3] at hR
        rcases h1 with hl | hl
        · exact k1 hl
        · exact k2 hl hR
      · exact k1 (h2 ⟨T', h3, hR⟩)

end Lists

/-! ## Averages over independent factors -/

section Independent

variable {α : Type*} [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [TopologicalSpace α] [CompactSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α] in
/-- Fubini for a product of measures that depend on the coordinate: split off the first one. -/
private theorem integral_pi_succ {m : ℕ} (μ : Fin (m + 1) → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (Fin (m + 1) → α) → ℂ) :
    ∫ g, f g ∂(Measure.pi μ) =
      ∫ p : α × (Fin m → α), f (Fin.cons p.1 p.2) ∂((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
  let F : α × (Fin m → α) → ℂ := fun p => f (Fin.cons p.1 p.2)
  have hs : (Measure.pi fun j : Fin m => μ ((0 : Fin (m + 1)).succAbove j)) =
      Measure.pi fun j : Fin m => μ j.succ := by
    simp only [Fin.succAbove_zero]
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi fun j : Fin m => μ j.succ)) := by
    rw [← hs]
    exact measurePreserving_piFinSuccAbove μ 0
  have hF : ∀ g, f g = F (e g) := by
    intro g
    have h1 : (e g).1 = g 0 := rfl
    have h2 : (e g).2 = Fin.tail g := by
      funext j
      show g ((0 : Fin (m + 1)).succAbove j) = g j.succ
      rw [Fin.succAbove_zero]
    show f g = f (Fin.cons (e g).1 (e g).2)
    rw [h1, h2, Fin.cons_self_tail]
  calc ∫ g, f g ∂(Measure.pi μ) = ∫ g, F (e g) ∂(Measure.pi μ) := by simp_rw [hF]
    _ = ∫ p, F p ∂((μ 0).prod (Measure.pi fun j : Fin m => μ j.succ)) := hmp.integral_comp e.measurableEmbedding F

omit [CompactSpace α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] in
private theorem continuous_ofFn_prod {m : ℕ} {A : Fin m → α → Matrix ι ι ℂ} (hA : ∀ i, Continuous (A i)) :
    Continuous fun v : Fin m → α => (List.ofFn fun i => A i (v i)).prod := by
  have h1 : (fun v : Fin m → α => (List.ofFn fun i => A i (v i)).prod) =
      fun v => ((List.finRange m).map fun i => A i (v i)).prod := funext fun v => by rw [List.ofFn_eq_map]
  rw [h1]
  exact continuous_list_prod _ fun i _ => (hA i).comp (continuous_apply i)

omit [CompactSpace α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] in
private theorem continuous_ofFn_reverse_prod {m : ℕ} {A : Fin m → α → Matrix ι ι ℂ} (hA : ∀ i, Continuous (A i)) :
    Continuous fun v : Fin m → α => (List.ofFn fun i => A i (v i)).reverse.prod := by
  have h1 : (fun v : Fin m → α => (List.ofFn fun i => A i (v i)).reverse.prod) =
      fun v => ((List.finRange m).reverse.map fun i => A i (v i)).prod := funext fun v => by
    rw [List.ofFn_eq_map, List.map_reverse]
  rw [h1]
  exact continuous_list_prod _ fun i _ => (hA i).comp (continuous_apply i)

/-- For independent `g i` with laws `μ i` the average of the conjugation with `A 0 (g 0) * A 1 (g 1) * ⋯` is the product
of the averages `E i` of the conjugations with the factors. -/
theorem mint_pi_ofFn_prod (m : ℕ) : ∀ (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Fin m → α → Matrix ι ι ℂ) (_ : ∀ i, Continuous (A i)) (E : Fin m → Module.End ℂ (Matrix ι ι ℂ))
    (_ : ∀ i X, E i X = Rqc.mint (μ i) fun u => A i u * X * (A i u)ᴴ) (X : Matrix ι ι ℂ),
    Rqc.mint (Measure.pi μ) (fun g => (List.ofFn fun i => A i (g i)).prod * X *
      ((List.ofFn fun i => A i (g i)).prod)ᴴ) = (List.ofFn E).prod X := by
  induction m with
  | zero =>
    intro μ _ A _ E _ X
    have e1 : ∀ g : Fin 0 → α, (List.ofFn fun i => A i (g i)).prod = 1 := fun g => by
      rw [List.ofFn_zero, List.prod_nil]
    have e2 : (List.ofFn E).prod = 1 := by rw [List.ofFn_zero, List.prod_nil]
    have e3 : (List.ofFn E).prod X = X := (LinearMap.congr_fun e2 X).trans rfl
    rw [e3]
    simp only [e1]
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    exact Rqc.mint_const (Measure.pi μ) X
  | succ m ih =>
    intro μ _ A hA E hE X
    let P : (Fin m → α) → Matrix ι ι ℂ := fun v => (List.ofFn fun i => A i.succ (v i)).prod
    have hP : Continuous P := continuous_ofFn_prod fun i => hA i.succ
    have hcons : ∀ (u : α) (v : Fin m → α),
        (List.ofFn fun i => A i ((Fin.cons u v : Fin (m + 1) → α) i)).prod = A 0 u * P v :=
      fun u v => ofFn_prod_succ fun i => A i ((Fin.cons u v : Fin (m + 1) → α) i)
    have hc : Continuous fun v => P v * X * (P v)ᴴ :=
      (hP.matrix_mul continuous_const).matrix_mul hP.matrix_conjTranspose
    have hY : (List.ofFn fun i : Fin m => E i.succ).prod X =
        Rqc.mint (Measure.pi fun i : Fin m => μ i.succ) fun v => P v * X * (P v)ᴴ :=
      (ih (fun i => μ i.succ) (fun i => A i.succ) (fun i => hA i.succ) (fun i => E i.succ) (fun i => hE i.succ) X).symm
    have hR : (List.ofFn E).prod X = E 0 ((List.ofFn fun i : Fin m => E i.succ).prod X) :=
      LinearMap.congr_fun (ofFn_prod_succ E) X
    have h1 : ∀ u, A 0 u * Rqc.mint (Measure.pi fun i : Fin m => μ i.succ) (fun v => P v * X * (P v)ᴴ) * (A 0 u)ᴴ =
        Rqc.mint (Measure.pi fun i : Fin m => μ i.succ) fun v => A 0 u * (P v * X * (P v)ᴴ) * (A 0 u)ᴴ := fun u => by
      rw [Rqc.mint_mul_left _ hc, Rqc.mint_mul_right _ (continuous_const.matrix_mul hc)]
    rw [hR, hE, hY]
    ext i j
    have hG : Continuous fun p : α × (Fin m → α) =>
        (A 0 p.1 * (P p.2 * X * (P p.2)ᴴ) * (A 0 p.1)ᴴ) i j :=
      ((((hA 0).comp continuous_fst).matrix_mul (hc.comp continuous_snd)).matrix_mul
        ((hA 0).comp continuous_fst).matrix_conjTranspose).matrix_elem i j
    calc Rqc.mint (Measure.pi μ) (fun g => (List.ofFn fun i => A i (g i)).prod * X *
          ((List.ofFn fun i => A i (g i)).prod)ᴴ) i j
        = ∫ g, ((List.ofFn fun i => A i (g i)).prod * X * ((List.ofFn fun i => A i (g i)).prod)ᴴ) i j
            ∂(Measure.pi μ) := rfl
      _ = ∫ p : α × (Fin m → α), (A 0 p.1 * (P p.2 * X * (P p.2)ᴴ) * (A 0 p.1)ᴴ) i j
            ∂((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) := by
          rw [integral_pi_succ μ]
          refine integral_congr_ae (.of_forall fun p => ?_)
          show ((List.ofFn fun i => A i ((Fin.cons p.1 p.2 : Fin (m + 1) → α) i)).prod * X *
            ((List.ofFn fun i => A i ((Fin.cons p.1 p.2 : Fin (m + 1) → α) i)).prod)ᴴ) i j =
              (A 0 p.1 * (P p.2 * X * (P p.2)ᴴ) * (A 0 p.1)ᴴ) i j
          rw [hcons, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ∫ u, ∫ v, (A 0 u * (P v * X * (P v)ᴴ) * (A 0 u)ᴴ) i j ∂(Measure.pi fun i : Fin m => μ i.succ) ∂(μ 0) :=
          integral_prod _ (Rqc.integrable_of_continuous _ hG)
      _ = Rqc.mint (μ 0) (fun u => A 0 u * Rqc.mint (Measure.pi fun i : Fin m => μ i.succ)
            (fun v => P v * X * (P v)ᴴ) * (A 0 u)ᴴ) i j := by
          refine integral_congr_ae (.of_forall fun u => ?_)
          exact (congrFun (congrFun (h1 u) i) j).symm

/-- The form of `mint_pi_ofFn_prod` for the product `⋯ * A 1 (g 1) * A 0 (g 0)`. -/
theorem mint_pi_ofFn_reverse_prod (m : ℕ) : ∀ (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Fin m → α → Matrix ι ι ℂ) (_ : ∀ i, Continuous (A i)) (E : Fin m → Module.End ℂ (Matrix ι ι ℂ))
    (_ : ∀ i X, E i X = Rqc.mint (μ i) fun u => A i u * X * (A i u)ᴴ) (X : Matrix ι ι ℂ),
    Rqc.mint (Measure.pi μ) (fun g => (List.ofFn fun i => A i (g i)).reverse.prod * X *
      ((List.ofFn fun i => A i (g i)).reverse.prod)ᴴ) = (List.ofFn E).reverse.prod X := by
  induction m with
  | zero =>
    intro μ _ A _ E _ X
    have e1 : ∀ g : Fin 0 → α, (List.ofFn fun i => A i (g i)).reverse.prod = 1 := fun g => by
      rw [List.ofFn_zero, List.reverse_nil, List.prod_nil]
    have e2 : (List.ofFn E).reverse.prod = 1 := by rw [List.ofFn_zero, List.reverse_nil, List.prod_nil]
    have e3 : (List.ofFn E).reverse.prod X = X := (LinearMap.congr_fun e2 X).trans rfl
    rw [e3]
    simp only [e1]
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    exact Rqc.mint_const (Measure.pi μ) X
  | succ m ih =>
    intro μ _ A hA E hE X
    let P : (Fin m → α) → Matrix ι ι ℂ := fun v => (List.ofFn fun i => A i.succ (v i)).reverse.prod
    have hP : Continuous P := continuous_ofFn_reverse_prod fun i => hA i.succ
    have hcons : ∀ (u : α) (v : Fin m → α),
        (List.ofFn fun i => A i ((Fin.cons u v : Fin (m + 1) → α) i)).reverse.prod = P v * A 0 u :=
      fun u v => ofFn_reverse_prod_succ fun i => A i ((Fin.cons u v : Fin (m + 1) → α) i)
    have hc : Continuous fun u => A 0 u * X * (A 0 u)ᴴ :=
      ((hA 0).matrix_mul continuous_const).matrix_mul (hA 0).matrix_conjTranspose
    have hR : (List.ofFn E).reverse.prod X = (List.ofFn fun i : Fin m => E i.succ).reverse.prod (E 0 X) :=
      LinearMap.congr_fun (ofFn_reverse_prod_succ E) X
    have hY : (List.ofFn fun i : Fin m => E i.succ).reverse.prod (E 0 X) =
        Rqc.mint (Measure.pi fun i : Fin m => μ i.succ) fun v => P v * E 0 X * (P v)ᴴ :=
      (ih (fun i => μ i.succ) (fun i => A i.succ) (fun i => hA i.succ) (fun i => E i.succ) (fun i => hE i.succ)
        (E 0 X)).symm
    have h1 : ∀ v, P v * E 0 X * (P v)ᴴ =
        Rqc.mint (μ 0) fun u => P v * (A 0 u * X * (A 0 u)ᴴ) * (P v)ᴴ := fun v => by
      rw [hE, Rqc.mint_mul_left _ hc, Rqc.mint_mul_right _ (continuous_const.matrix_mul hc)]
    rw [hR, hY]
    ext i j
    have hG : Continuous fun p : α × (Fin m → α) =>
        (P p.2 * (A 0 p.1 * X * (A 0 p.1)ᴴ) * (P p.2)ᴴ) i j :=
      (((hP.comp continuous_snd).matrix_mul (hc.comp continuous_fst)).matrix_mul
        (hP.comp continuous_snd).matrix_conjTranspose).matrix_elem i j
    calc Rqc.mint (Measure.pi μ) (fun g => (List.ofFn fun i => A i (g i)).reverse.prod * X *
          ((List.ofFn fun i => A i (g i)).reverse.prod)ᴴ) i j
        = ∫ g, ((List.ofFn fun i => A i (g i)).reverse.prod * X * ((List.ofFn fun i => A i (g i)).reverse.prod)ᴴ) i j
            ∂(Measure.pi μ) := rfl
      _ = ∫ p : α × (Fin m → α), (P p.2 * (A 0 p.1 * X * (A 0 p.1)ᴴ) * (P p.2)ᴴ) i j
            ∂((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) := by
          rw [integral_pi_succ μ]
          refine integral_congr_ae (.of_forall fun p => ?_)
          show ((List.ofFn fun i => A i ((Fin.cons p.1 p.2 : Fin (m + 1) → α) i)).reverse.prod * X *
            ((List.ofFn fun i => A i ((Fin.cons p.1 p.2 : Fin (m + 1) → α) i)).reverse.prod)ᴴ) i j =
              (P p.2 * (A 0 p.1 * X * (A 0 p.1)ᴴ) * (P p.2)ᴴ) i j
          rw [hcons, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ∫ v, ∫ u, (P v * (A 0 u * X * (A 0 u)ᴴ) * (P v)ᴴ) i j ∂(μ 0) ∂(Measure.pi fun i : Fin m => μ i.succ) :=
          integral_prod_symm _ (Rqc.integrable_of_continuous _ hG)
      _ = Rqc.mint (Measure.pi fun i : Fin m => μ i.succ) (fun v => P v * E 0 X * (P v)ᴴ) i j := by
          refine integral_congr_ae (.of_forall fun v => ?_)
          exact (congrFun (congrFun (h1 v) i) j).symm

end Independent

/-! ## The twirl of a brickwork circuit with independent gates -/

variable {n q : ℕ}

/-- Two copies of a unitary, as a monoid homomorphism into matrices. -/
private def twoHom (n q : ℕ) : UG (Reg n q) →* TwoMat n q where
  toFun U := (parRepA 2 0 Unit U : Matrix (Two n q) (Two n q) ℂ)
  map_one' := congrArg Subtype.val (map_one (parRepA (n := n) (q := q) 2 0 Unit))
  map_mul' U V := congrArg Subtype.val (map_mul (parRepA (n := n) (q := q) 2 0 Unit) U V)

/-- The inclusion of the unitary group into matrices, as a monoid homomorphism. -/
private def coeHom (n q : ℕ) : UG (Reg n q) →* Matrix (Reg n q) (Reg n q) ℂ where
  toFun U := (U : Matrix (Reg n q) (Reg n q) ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The gate `u` on the bond `i` if this bond belongs to the layer `r`, otherwise the identity. -/
private def gateU (r : ℕ) (i : Fin (n - 1)) (u : UG (Fin q × Fin q)) : UG (Reg n q) :=
  if i.1 % 2 = r then gateRep (pathEdge n i) u else 1

private theorem gateU_pos {r : ℕ} {i : Fin (n - 1)} (hi : i.1 % 2 = r) (u : UG (Fin q × Fin q)) :
    gateU r i u = gateRep (pathEdge n i) u := ite_eq_left hi

private theorem gateU_neg {r : ℕ} {i : Fin (n - 1)} (hi : ¬ i.1 % 2 = r) (u : UG (Fin q × Fin q)) :
    gateU r i u = 1 := ite_eq_right hi

private def layerU (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) : UG (Reg n q) :=
  (List.ofFn fun i => gateU r i (h i)).prod

private def chainU {T : ℕ} (s : ℕ) (g : GateArray n q T) : UG (Reg n q) :=
  (List.ofFn fun t : Fin T => layerU ((s + t.1) % 2) (g t)).reverse.prod

private theorem coe_layerU (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)) :
    coeHom n q (layerU r h) = chainGates r h := by
  refine (map_ofFn_prod (coeHom n q) fun i => gateU r i (h i)).trans ?_
  have h1 : ∀ i : Fin (n - 1), coeHom n q (gateU r i (h i)) = if i.1 % 2 = r then
      embedGate (pathEdge n i) (h i : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) else 1 := by
    intro i
    by_cases hi : i.1 % 2 = r
    · rw [ite_eq_left hi]
      exact congrArg (coeHom n q) (gateU_pos hi (h i))
    · rw [gateU_neg hi, ite_eq_right hi, map_one]
  exact congrArg (fun f : Fin (n - 1) → Matrix (Reg n q) (Reg n q) ℂ => (List.ofFn f).prod) (funext h1)

private theorem coe_chainU {T : ℕ} (s : ℕ) (g : GateArray n q T) : coeHom n q (chainU s g) = chainCircuit s g := by
  refine (map_ofFn_reverse_prod (coeHom n q) fun t : Fin T => layerU ((s + t.1) % 2) (g t)).trans ?_
  exact congrArg (fun f : Fin T → Matrix (Reg n q) (Reg n q) ℂ => (List.ofFn f).reverse.prod)
    (funext fun t => coe_layerU ((s + t.1) % 2) (g t))

private theorem continuous_twoHom_gateU (r : ℕ) (i : Fin (n - 1)) :
    Continuous fun u : UG (Fin q × Fin q) => twoHom n q (gateU r i u) := by
  by_cases hi : i.1 % 2 = r
  · have h1 : (fun u : UG (Fin q × Fin q) => twoHom n q (gateU r i u)) = fun u =>
        ((parRepA 2 0 Unit).comp (gateRep (pathEdge n i)) u : Matrix (Two n q) (Two n q) ℂ) :=
      funext fun u => congrArg (twoHom n q) (gateU_pos hi u)
    rw [h1]
    exact Rqc.continuous_rep _
  · have h1 : (fun u : UG (Fin q × Fin q) => twoHom n q (gateU r i u)) = fun _ => 1 := funext fun u => by
      rw [gateU_neg hi, map_one]
    rw [h1]
    exact continuous_const

/-- The twirl of one gate of a layer, or the identity map for an unused gate. -/
private theorem gate_twirl_apply (ν : Measure (UG (Fin q × Fin q))) [IsProbabilityMeasure ν] (r : ℕ)
    (i : Fin (n - 1)) (X : TwoMat n q) :
    (if i.1 % 2 = r then lawTw ν (pathEdge n i) else 1 : Module.End ℂ (TwoMat n q)) X =
      Rqc.mint ν fun u => twoHom n q (gateU r i u) * X * (twoHom n q (gateU r i u))ᴴ := by
  by_cases hi : i.1 % 2 = r
  · have h1 : ∀ u : UG (Fin q × Fin q), twoHom n q (gateU r i u) =
        ((parRepA 2 0 Unit).comp (gateRep (pathEdge n i)) u : Matrix (Two n q) (Two n q) ℂ) := fun u =>
      congrArg (twoHom n q) (gateU_pos hi u)
    rw [ite_eq_left hi]
    simp only [h1]
    rfl
  · have h1 : ∀ u : UG (Fin q × Fin q), twoHom n q (gateU r i u) = 1 := fun u => by rw [gateU_neg hi, map_one]
    rw [ite_eq_right hi]
    simp only [h1]
    rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    exact (Rqc.mint_const ν X).symm

/-- **Independent gates**: the twirl of the circuit is the product of the twirls of its gates, layer `0` first. -/
theorem groupTwirl_chainLaw {T : ℕ} (s : ℕ) (μ : Fin T → Fin (n - 1) → Measure (UG (Fin q × Fin q)))
    [∀ t i, IsProbabilityMeasure (μ t i)]
    [IsProbabilityMeasure (chainLaw s (Measure.pi fun t => Measure.pi (μ t)))] :
    (Rqc.groupTwirl (chainLaw s (Measure.pi fun t => Measure.pi (μ t))) (parRepA 2 0 Unit) :
        Module.End ℂ (TwoMat n q)) =
      (List.ofFn fun t : Fin T => (List.ofFn fun i : Fin (n - 1) =>
        if i.1 % 2 = (s + t.1) % 2 then lawTw (μ t i) (pathEdge n i) else 1).prod).reverse.prod := by
  refine LinearMap.ext fun X => ?_
  have hlayer : ∀ (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)), twoHom n q (layerU r h) =
      (List.ofFn fun i => twoHom n q (gateU r i (h i))).prod := fun r h => map_ofFn_prod (twoHom n q) _
  have hchain : ∀ g : GateArray n q T, twoHom n q (chainU s g) =
      (List.ofFn fun t : Fin T => twoHom n q (layerU ((s + t.1) % 2) (g t))).reverse.prod := fun g =>
    map_ofFn_reverse_prod (twoHom n q) _
  -- the integral over the law of the circuit is an integral over the gates
  have h1 : Rqc.groupTwirl (chainLaw s (Measure.pi fun t => Measure.pi (μ t))) (parRepA 2 0 Unit) X =
      Rqc.mint (Measure.pi fun t => Measure.pi (μ t)) fun g : GateArray n q T =>
        twoHom n q (chainU s g) * X * (twoHom n q (chainU s g))ᴴ := by
    have hU : (fun g : GateArray n q T => (⟨chainCircuit s g, chainCircuit_mem_unitary s g⟩ : UG (Reg n q))) =
        chainU s := funext fun g => Subtype.ext (coe_chainU s g).symm
    have hcU : Continuous (chainU (n := n) (q := q) (T := T) s) := by
      rw [← hU]
      exact continuous_chainCircuit_ug s
    have hlaw : chainLaw s (Measure.pi fun t => Measure.pi (μ t)) =
        (Measure.pi fun t => Measure.pi (μ t)).map (chainU s) := by
      rw [chainLaw_eq_map]
      exact congrArg (fun f : GateArray n q T → UG (Reg n q) => Measure.map f (Measure.pi fun t => Measure.pi (μ t))) hU
    ext i j
    have hF : Continuous fun U : UG (Reg n q) => (twoHom n q U * X * (twoHom n q U)ᴴ) i j :=
      (Rqc.continuous_conj_rep (parRepA 2 0 Unit) X).matrix_elem i j
    show ∫ U : UG (Reg n q), (twoHom n q U * X * (twoHom n q U)ᴴ) i j
      ∂(chainLaw s (Measure.pi fun t => Measure.pi (μ t))) = _
    rw [hlaw]
    exact integral_map hcU.measurable.aemeasurable hF.aestronglyMeasurable
  have hcl : ∀ r : ℕ, Continuous fun h : Fin (n - 1) → UG (Fin q × Fin q) => twoHom n q (layerU r h) := by
    intro r
    simp only [hlayer]
    exact continuous_ofFn_prod (A := fun i u => twoHom n q (gateU r i u)) fun i => continuous_twoHom_gateU r i
  have hE : ∀ (t : Fin T) (Y : TwoMat n q), (List.ofFn fun i : Fin (n - 1) =>
      if i.1 % 2 = (s + t.1) % 2 then lawTw (μ t i) (pathEdge n i) else 1).prod Y =
        Rqc.mint (Measure.pi (μ t)) fun h => twoHom n q (layerU ((s + t.1) % 2) h) * Y *
          (twoHom n q (layerU ((s + t.1) % 2) h))ᴴ := by
    intro t Y
    simp only [hlayer]
    exact Eq.symm (mint_pi_ofFn_prod (n - 1) (μ t) (fun i u => twoHom n q (gateU ((s + t.1) % 2) i u))
      (fun i => continuous_twoHom_gateU _ i) _ (fun i Z => gate_twirl_apply (μ t i) ((s + t.1) % 2) i Z) Y)
  rw [h1]
  simp only [hchain]
  exact mint_pi_ofFn_reverse_prod T (fun t => Measure.pi (μ t)) (fun t h => twoHom n q (layerU ((s + t.1) % 2) h))
    (fun t => hcl _) _ hE X

/-! ## Maps that agree with Haar on the operators `wallOp S` -/

private theorem cutAvg_apply_pos (e : Edge n) (h : Finset (Fin n) → ℂ) {S : Finset (Fin n)} (hc : IsConflict S e) :
    cutAvg q e h S =
      ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) • (h (S ∪ {e.1.1, e.1.2}) + h (S \ {e.1.1, e.1.2})) := ite_eq_left hc

private theorem cutAvg_apply_neg (e : Edge n) (h : Finset (Fin n) → ℂ) {S : Finset (Fin n)} (hc : ¬ IsConflict S e) :
    cutAvg q e h S = h S := ite_eq_right hc

/-- The values `l (E (wallOp S))` of the Haar twirl `E` are fixed by the kernel of a Haar gate. -/
private theorem cutAvg_haarCE (hq : 2 ≤ q) (e : Edge n) (l : TwoMat n q →ₗ[ℂ] ℂ) :
    cutAvg q e (fun S => l (haarCE 2 0 Unit (wallOp S))) = fun S => l (haarCE 2 0 Unit (wallOp S)) := by
  funext S
  by_cases hc : IsConflict S e
  · have h1 := haarCE_gateCE 2 0 Unit e (wallOp (q := q) S)
    rw [gateCE_wallOp_cross hq hc, map_smul, map_add] at h1
    have h2 : (((q : ℝ) / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) = (q : ℂ) / ((q : ℂ) ^ 2 + 1) := by simp
    have h3 : l (haarCE 2 0 Unit (wallOp S)) = (q : ℂ) / ((q : ℂ) ^ 2 + 1) *
        (l (haarCE 2 0 Unit (wallOp (S ∪ {e.1.1, e.1.2}))) + l (haarCE 2 0 Unit (wallOp (S \ {e.1.1, e.1.2})))) := by
      rw [← h1, map_smul, map_add, smul_eq_mul]
    refine (cutAvg_apply_pos e _ hc).trans ?_
    show ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) • (l (haarCE 2 0 Unit (wallOp (S ∪ {e.1.1, e.1.2}))) +
      l (haarCE 2 0 Unit (wallOp (S \ {e.1.1, e.1.2})))) = l (haarCE 2 0 Unit (wallOp S))
    rw [h3, Complex.real_smul, h2]
  · exact cutAvg_apply_neg e _ hc

/-- A map that absorbs all one-site twirls and acts on the operators `wallOp S` by `exactKer` is the Haar twirl. -/
theorem eq_haarCE_of_exactKer (hq : 2 ≤ q) (hn : 2 ≤ n) (s : ℕ) {F : Module.End ℂ (TwoMat n q)}
    (h1 : ∀ k X, F (regionCE 2 0 Unit {k} X) = F X)
    (h2 : ∀ (S : Finset (Fin n)) (l : TwoMat n q →ₗ[ℂ] ℂ),
      l (F (wallOp S)) = exactKer n q s (fun S' => l (wallOp S')) S) : F = haarCE 2 0 Unit := by
  refine ext_of_wallOp hq h1 (fun k X => haarCE_regionCE 2 0 Unit {k} X) fun S => ?_
  ext a b
  let l : TwoMat n q →ₗ[ℂ] ℂ :=
    { toFun := fun M => M a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have huniv : haarCE 2 0 Unit (wallOp (q := q) (Finset.univ : Finset (Fin n))) = wallOp Finset.univ := by
    rw [wallOp_univ]
    refine Rqc.groupTwirl_of_inRepCommutant _ fun U => ?_
    rw [Matrix.mul_one, Matrix.one_mul]
  have h3 : exactKer n q s (fun S' => l (wallOp S')) = fun S' => l (haarCE 2 0 Unit (wallOp S')) := by
    refine eq_of_cutAvg_fixed hq (fun i => ?_) (fun i => cutAvg_haarCE hq (pathEdge n i) l) ?_ ?_
    · exact LinearMap.congr_fun (cutAvg_exactKer hq hn s i) fun S' => l (wallOp S')
    · exact (exactKer_empty s _).trans (congrArg l haarCE_wallOp_empty).symm
    · exact (exactKer_univ s _).trans (congrArg l huniv).symm
  exact (h2 S l).trans (congrFun h3 S)

/-! ## The circuit acts by `exactKer` -/

/-- `T` acts on the operators `wallOp S` by the kernel `K`, in the weak form with a linear form `l`. -/
private def Acts (T : Module.End ℂ (TwoMat n q)) (K : Module.End ℝ (Finset (Fin n) → ℂ)) : Prop :=
  ∀ (S : Finset (Fin n)) (l : TwoMat n q →ₗ[ℂ] ℂ), l (T (wallOp S)) = K (fun S' => l (wallOp S')) S

private theorem Acts.one : Acts (1 : Module.End ℂ (TwoMat n q)) 1 := fun _ _ => rfl

private theorem Acts.mul {T T' : Module.End ℂ (TwoMat n q)} {K K' : Module.End ℝ (Finset (Fin n) → ℂ)}
    (h : Acts T K) (h' : Acts T' K') : Acts (T * T') (K' * K) := by
  intro S l
  have h1 := h' S (LinearMap.comp l T)
  have h2 : (fun S' : Finset (Fin n) => (LinearMap.comp l T) (wallOp S')) = K fun S' => l (wallOp S') :=
    funext fun S' => h S' l
  exact h1.trans (congrFun (congrArg K' h2) S)

private theorem Acts.ofFn (m : ℕ) : ∀ (T : Fin m → Module.End ℂ (TwoMat n q))
    (K : Fin m → Module.End ℝ (Finset (Fin n) → ℂ)) (_ : ∀ i, Acts (T i) (K i)),
    Acts (List.ofFn T).prod (List.ofFn K).reverse.prod ∧ Acts (List.ofFn T).reverse.prod (List.ofFn K).prod := by
  induction m with
  | zero =>
    intro T K _
    rw [List.ofFn_zero, List.ofFn_zero]
    exact ⟨Acts.one, Acts.one⟩
  | succ m ih =>
    intro T K h
    obtain ⟨h1, h2⟩ := ih (fun i => T i.succ) (fun i => K i.succ) fun i => h i.succ
    rw [ofFn_prod_succ T, ofFn_reverse_prod_succ T, ofFn_prod_succ K, ofFn_reverse_prod_succ K]
    exact ⟨Acts.mul (h 0) h1, Acts.mul h2 (h 0)⟩

private theorem commute_gateKer {b b' : ℝ} {e e' : Edge n}
    (h : cutAvg q e * cutAvg q e' = cutAvg q e' * cutAvg q e) : Commute (gateKer q b e) (gateKer q b' e') := by
  have h1 : Commute (cutAvg q e) (cutAvg q e') := h
  have h2 : Commute (cutAvg q e) (gateKer q b' e') := by
    unfold gateKer
    exact ((Commute.one_right _).smul_right _).add_right (h1.smul_right _)
  have h3 : Commute ((((q : ℝ) ^ 2 + 1) * b) • cutAvg q e) (gateKer q b' e') := h2.smul_left _
  have h4 : Commute ((1 - ((q : ℝ) ^ 2 + 1) * b) • (1 : Module.End ℝ (Finset (Fin n) → ℂ))) (gateKer q b' e') :=
    (Commute.one_left _).smul_left _
  exact h4.add_left h3

/-- The kernels of one layer commute, so their product may be taken in the opposite order. -/
private theorem reverse_prod_eq_layerKer (t r : ℕ) :
    (List.ofFn fun i : Fin (n - 1) => if i.1 % 2 = r then
      gateKer q (swapWeight q (crossGap n t i.1)) (pathEdge n i) else 1).reverse.prod = layerKer n q t r := by
  refine prod_reverse_of_commute _ fun a ha b hb => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  by_cases hi : i.1 % 2 = r
  · by_cases hj : j.1 % 2 = r
    · simp only [ite_eq_left hi, ite_eq_left hj]
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · have h1 : i.1 + 2 ≤ j.1 := by omega
        exact commute_gateKer (cutAvg_comm h1)
      · have h1 : i = j := Fin.ext h
        subst h1
        exact Commute.refl _
      · have h1 : j.1 + 2 ≤ i.1 := by omega
        exact (commute_gateKer (cutAvg_comm h1)).symm
    · simp only [ite_eq_right hj]
      exact Commute.one_right _
  · simp only [ite_eq_right hi]
    exact Commute.one_left _

/-! ## The theorem -/

/-- **The circuit with the gates `exactGates n W` has the two-copy twirl of Haar measure.** -/
theorem groupTwirl_exactGates (hq : 2 ≤ q) (hn : 2 ≤ n) (s : ℕ) {W : UG (Fin q × Fin q)} (hW : IsPerfectTensor W)
    [IsProbabilityMeasure (chainLaw s (exactGates n W))] :
    Rqc.groupTwirl (chainLaw s (exactGates n W)) (parRepA 2 0 Unit) = haarCE 2 0 Unit := by
  let w : Fin n → Fin (n - 1) → ℝ := fun t i => swapWeight q (crossGap n t.1 i.1)
  have w0 : ∀ t i, 0 ≤ w t i := fun t i => (swapWeight_bounds hq _).1
  have w1 : ∀ t i, (q : ℝ) ^ 2 * w t i ≤ 1 := fun t i => (swapWeight_bounds hq _).2
  have hμ : ∀ t i, IsProbabilityMeasure (dressedGate W (w t i)) := fun t i =>
    isProbabilityMeasure_dressedGate hq W (w0 t i) (w1 t i)
  let G : Fin n → Fin (n - 1) → Module.End ℂ (TwoMat n q) := fun t i =>
    if i.1 % 2 = (s + t.1) % 2 then lawTw (dressedGate W (w t i)) (pathEdge n i) else 1
  let L : Fin n → Module.End ℂ (TwoMat n q) := fun t => (List.ofFn (G t)).prod
  have hP : IsProbabilityMeasure
      (chainLaw s (Measure.pi fun t : Fin n => Measure.pi fun i : Fin (n - 1) => dressedGate W (w t i))) :=
    inferInstanceAs (IsProbabilityMeasure (chainLaw s (exactGates n W)))
  have hF : (Rqc.groupTwirl (chainLaw s (exactGates n W)) (parRepA 2 0 Unit) : Module.End ℂ (TwoMat n q)) =
      (List.ofFn L).reverse.prod := groupTwirl_chainLaw s fun t i => dressedGate W (w t i)
  refine hF.trans (eq_haarCE_of_exactKer hq hn s (fun k X => ?_) ?_)
  · -- absorption of the twirl at the site `k`
    let R : Module.End ℂ (TwoMat n q) := regionCE 2 0 Unit {k}
    have a1 : ∀ t i, (k = (pathEdge n i).1.1 ∨ k = (pathEdge n i).1.2) → i.1 % 2 = (s + t.1) % 2 →
        G t i * R = G t i := by
      intro t i hk hi
      have h1 : G t i = lawTw (dressedGate W (w t i)) (pathEdge n i) := ite_eq_left hi
      rw [h1]
      exact LinearMap.ext fun Y => lawTw_dressedGate_regionCE hq W (w0 t i) (w1 t i) (pathEdge n i) hk Y
    have a2 : ∀ t i, G t i * R = G t i ∨ G t i * R = R * G t i := by
      intro t i
      by_cases hi : i.1 % 2 = (s + t.1) % 2
      · by_cases hk : k = (pathEdge n i).1.1 ∨ k = (pathEdge n i).1.2
        · exact Or.inl (a1 t i hk hi)
        · refine Or.inr ?_
          have h1 : G t i = lawTw (dressedGate W (w t i)) (pathEdge n i) := ite_eq_left hi
          rw [h1]
          exact LinearMap.ext fun Y => lawTw_regionCE_comm (dressedGate W (w t i)) (pathEdge n i) (not_or.1 hk) Y
      · refine Or.inr ?_
        have h1 : G t i = 1 := ite_eq_right hi
        rw [h1, one_mul, mul_one]
    have b1 : ∀ t, (L t * R = L t ∨ L t * R = R * L t) ∧ ((∃ T ∈ List.ofFn (G t), T * R = T) → L t * R = L t) := by
      intro t
      refine prod_absorb (List.ofFn (G t)) fun T hT => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hT
      exact a2 t i
    -- a bond at the site `k` is in layer `0` or in layer `1`
    have hk := k.isLt
    let i₀ : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    let t₀ : Fin n := ⟨(s + (k.1 - 1)) % 2, by omega⟩
    have c1 : i₀.1 % 2 = (s + t₀.1) % 2 := by
      show (k.1 - 1) % 2 = (s + (s + (k.1 - 1)) % 2) % 2
      omega
    have c2 : k = (pathEdge n i₀).1.1 ∨ k = (pathEdge n i₀).1.2 := by
      rcases Nat.eq_zero_or_pos k.1 with h0 | h0
      · refine Or.inl (Fin.ext ?_)
        show k.1 = k.1 - 1
        omega
      · refine Or.inr (Fin.ext ?_)
        show k.1 = k.1 - 1 + 1
        omega
    have c3 : L t₀ * R = L t₀ := (b1 t₀).2 ⟨G t₀ i₀, List.mem_ofFn.2 ⟨i₀, rfl⟩, a1 t₀ i₀ c2 c1⟩
    have c4 : (List.ofFn L).reverse.prod * R = (List.ofFn L).reverse.prod := by
      refine (prod_absorb (List.ofFn L).reverse fun T hT => ?_).2
        ⟨L t₀, List.mem_reverse.2 (List.mem_ofFn.2 ⟨t₀, rfl⟩), c3⟩
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hT)
      exact (b1 t).1
    exact LinearMap.congr_fun c4 X
  · -- the action on the operators `wallOp S`
    have d1 : ∀ t i, Acts (G t i) (if i.1 % 2 = (s + t.1) % 2 then
        gateKer q (swapWeight q (crossGap n t.1 i.1)) (pathEdge n i) else 1) := by
      intro t i
      by_cases hi : i.1 % 2 = (s + t.1) % 2
      · have h1 : G t i = lawTw (dressedGate W (w t i)) (pathEdge n i) := ite_eq_left hi
        rw [h1, ite_eq_left hi]
        exact fun S l => lawTw_dressedGate_wallOp hq hW (w0 t i) (w1 t i) (pathEdge n i) S l
      · have h1 : G t i = 1 := ite_eq_right hi
        rw [h1, ite_eq_right hi]
        exact Acts.one
    have d2 : ∀ t : Fin n, Acts (L t) (layerKer n q t.1 ((s + t.1) % 2)) := by
      intro t
      rw [← reverse_prod_eq_layerKer]
      exact (Acts.ofFn (n - 1) (G t) _ (d1 t)).1
    exact (Acts.ofFn n L _ d2).2

/-- **`n` layers of brickwork are an exact strong 2-design**, for the gates `exactGates n W` with a perfect tensor
`W`. -/
theorem exactBrickwork : ExactBrickwork := by
  intro n q s W hn hq hW
  have h1 : ∀ (t : Fin n) (i : Fin (n - 1)),
      IsProbabilityMeasure (dressedGate W (swapWeight q (crossGap n t.1 i.1))) :=
    fun t i => isProbabilityMeasure_dressedGate hq W (swapWeight_bounds hq _).1 (swapWeight_bounds hq _).2
  have h2 : IsProbabilityMeasure (exactGates n W) := by
    unfold exactGates
    infer_instance
  have h3 : IsProbabilityMeasure (chainLaw s (exactGates n W)) := isProbabilityMeasure_chainLaw s (exactGates n W)
  exact isStrongDesign_of_groupTwirl_eq (groupTwirl_exactGates hq hn s hW)

end StrongKDesign

end
