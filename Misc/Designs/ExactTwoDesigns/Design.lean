import Designs.CutBounds.ManyCuts
import Misc.Designs.ExactTwoDesigns.GateLaw
import Misc.Designs.ExactTwoDesigns.Kernel
import Misc.Designs.ExactTwoDesigns.Moments

/-!
# Exact strong 2-designs from `n` layers of brickwork

Proof of `ExactBrickwork`: `n` layers of brickwork with the independent gates `exactGates n W` have the same twirl of
two copies as Haar measure.

* `mint_pi_ofFn_reverse_prod`: for independent `g i`, the average of the conjugation with a product
  `A (m - 1) (g (m - 1)) ⋯ A 0 (g 0)` is the product of the averages of the conjugations with the factors.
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

/-- If each factor of a product absorbs `R` or commutes with `R`, so does the product. If one of them absorbs `R`, the
product absorbs `R`. -/
private theorem ofFn_absorb {M : Type*} [Monoid M] {R : M} {m : ℕ} (f : Fin m → M)
    (h : ∀ i, f i * R = f i ∨ f i * R = R * f i) :
    ((List.ofFn f).reverse.prod * R = (List.ofFn f).reverse.prod ∨
        (List.ofFn f).reverse.prod * R = R * (List.ofFn f).reverse.prod) ∧
      ((∃ i, f i * R = f i) → (List.ofFn f).reverse.prod * R = (List.ofFn f).reverse.prod) := by
  induction m with
  | zero => exact ⟨Or.inr (by simp), fun ⟨i, _⟩ => i.elim0⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) fun i => h i.succ
    rw [ofFn_reverse_prod_succ]
    generalize (List.ofFn fun i : Fin m => f i.succ).reverse.prod = P at h1 h2 ⊢
    have k0 : f 0 * R = f 0 → P * f 0 * R = P * f 0 := fun h0 => by rw [mul_assoc, h0]
    have k1 : f 0 * R = R * f 0 → P * R = P → P * f 0 * R = P * f 0 := fun h0 hP => by
      rw [mul_assoc, h0, ← mul_assoc, hP]
    rcases h 0 with h0 | h0
    · exact ⟨Or.inl (k0 h0), fun _ => k0 h0⟩
    · refine ⟨h1.imp (k1 h0) fun hP => by rw [mul_assoc, h0, ← mul_assoc, hP, mul_assoc], fun ⟨i, hi⟩ => ?_⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact k0 hi
      · exact k1 h0 (h2 ⟨j, hi⟩)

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
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  simp only [Fin.succAbove_zero] at h
  rw [← h.integral_comp' f]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

/-- For independent `g i` with laws `μ i` the average of the conjugation with `⋯ * A 1 (g 1) * A 0 (g 0)` is the product
of the averages `E i` of the conjugations with the factors. -/
theorem mint_pi_ofFn_reverse_prod (m : ℕ) : ∀ (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Fin m → α → Matrix ι ι ℂ) (_ : ∀ i, Continuous (A i)) (E : Fin m → Module.End ℂ (Matrix ι ι ℂ))
    (_ : ∀ i X, E i X = Rqc.mint (μ i) fun u => A i u * X * (A i u)ᴴ) (X : Matrix ι ι ℂ),
    Rqc.mint (Measure.pi μ) (fun g => (List.ofFn fun i => A i (g i)).reverse.prod * X *
      ((List.ofFn fun i => A i (g i)).reverse.prod)ᴴ) = (List.ofFn E).reverse.prod X := by
  induction m with
  | zero =>
    intro μ _ A _ E _ X
    simp [Rqc.mint_const]
  | succ m ih =>
    intro μ _ A hA E hE X
    let P : (Fin m → α) → Matrix ι ι ℂ := fun v => (List.ofFn fun i => A i.succ (v i)).reverse.prod
    have hP : Continuous P := continuous_ofFn_reverse_prod fun i => (hA i.succ).comp (continuous_apply i)
    have hcons : ∀ (u : α) (v : Fin m → α),
        (List.ofFn fun i => A i ((Fin.cons u v : Fin (m + 1) → α) i)).reverse.prod = P v * A 0 u :=
      fun u v => ofFn_reverse_prod_succ fun i => A i ((Fin.cons u v : Fin (m + 1) → α) i)
    have hc : Continuous fun u => A 0 u * X * (A 0 u)ᴴ :=
      ((hA 0).matrix_mul continuous_const).matrix_mul (hA 0).matrix_conjTranspose
    have h1 : ∀ v, P v * E 0 X * (P v)ᴴ =
        Rqc.mint (μ 0) fun u => P v * (A 0 u * X * (A 0 u)ᴴ) * (P v)ᴴ := fun v => by
      rw [hE, Rqc.mint_mul_left _ hc, Rqc.mint_mul_right _ (continuous_const.matrix_mul hc)]
    rw [ofFn_reverse_prod_succ, Module.End.mul_apply, ← ih (fun i => μ i.succ) (fun i => A i.succ)
      (fun i => hA i.succ) (fun i => E i.succ) (fun i => hE i.succ) (E 0 X)]
    ext i j
    have hG : Continuous fun p : α × (Fin m → α) =>
        (P p.2 * (A 0 p.1 * X * (A 0 p.1)ᴴ) * (P p.2)ᴴ) i j :=
      (((hP.comp continuous_snd).matrix_mul (hc.comp continuous_fst)).matrix_mul
        (hP.comp continuous_snd).matrix_conjTranspose).matrix_elem i j
    calc ∫ g, ((List.ofFn fun i => A i (g i)).reverse.prod * X * ((List.ofFn fun i => A i (g i)).reverse.prod)ᴴ) i j
            ∂(Measure.pi μ)
        = ∫ p : α × (Fin m → α), (P p.2 * (A 0 p.1 * X * (A 0 p.1)ᴴ) * (P p.2)ᴴ) i j
            ∂((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) := by
          rw [integral_pi_succ μ]
          simp only [hcons, conjTranspose_mul, Matrix.mul_assoc]
      _ = ∫ v, ∫ u, (P v * (A 0 u * X * (A 0 u)ᴴ) * (P v)ᴴ) i j ∂(μ 0) ∂(Measure.pi fun i : Fin m => μ i.succ) :=
          integral_prod_symm _ (Rqc.integrable_of_continuous _ hG)
      _ = ∫ v, (P v * E 0 X * (P v)ᴴ) i j ∂(Measure.pi fun i : Fin m => μ i.succ) :=
          integral_congr_ae (.of_forall fun v => (congrFun (congrFun (h1 v) i) j).symm)

end Independent

/-! ## The twirl of a brickwork circuit with independent gates -/

variable {n q : ℕ}

/-- Two copies of a matrix, as a monoid homomorphism. -/
private def twoHom (n q : ℕ) : Matrix (Reg n q) (Reg n q) ℂ →* TwoMat n q where
  toFun M := (M ⊗ₖ M).submatrix (pairE n q).symm (pairE n q).symm
  map_one' := by rw [one_kronecker_one, submatrix_one_equiv]
  map_mul' M M' := by rw [mul_kronecker_mul, submatrix_mul_equiv]

private theorem twoHom_coe (U : UG (Reg n q)) :
    twoHom n q (U : Matrix (Reg n q) (Reg n q) ℂ) = (parRepA 2 0 Unit U : TwoMat n q) :=
  Matrix.ext fun x y => (parRepA_two_apply U x y).symm

private theorem continuous_twoHom : Continuous (twoHom n q) :=
  continuous_matrix fun _ _ => (continuous_id.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)

/-- The twirl of one gate of a layer, or the identity map for an unused gate. -/
private theorem gate_twirl_apply (ν : Measure (UG (Fin q × Fin q))) [IsProbabilityMeasure ν] (r : ℕ)
    (i : Fin (n - 1)) (X : TwoMat n q) :
    (if i.1 % 2 = r then lawTw ν (pathEdge n i) else 1 : Module.End ℂ (TwoMat n q)) X =
      Rqc.mint ν fun u => twoHom n q (layerGate r i u) * X * (twoHom n q (layerGate r i u))ᴴ := by
  unfold layerGate
  split_ifs
  · have h1 : ∀ u : UG (Fin q × Fin q), twoHom n q (embedGate (pathEdge n i) u) =
        (parRepA 2 0 Unit (gateRep (pathEdge n i) u) : TwoMat n q) := fun u => twoHom_coe (gateRep (pathEdge n i) u)
    simp only [h1]
    rfl
  · simp only [map_one, conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
    exact (Rqc.mint_const ν X).symm

/-- **Independent gates**: the twirl of the circuit is the product of the twirls of its gates, layer `0` first. -/
theorem groupTwirl_chainLaw {T : ℕ} (s : ℕ) (μ : Fin T → Fin (n - 1) → Measure (UG (Fin q × Fin q)))
    [∀ t i, IsProbabilityMeasure (μ t i)]
    [IsProbabilityMeasure (chainLaw s (Measure.pi fun t => Measure.pi (μ t)))] :
    (Rqc.groupTwirl (chainLaw s (Measure.pi fun t => Measure.pi (μ t))) (parRepA 2 0 Unit) :
        Module.End ℂ (TwoMat n q)) =
      (List.ofFn fun t : Fin T => (List.ofFn fun i : Fin (n - 1) =>
        if i.1 % 2 = (s + t.1) % 2 then lawTw (μ t i) (pathEdge n i) else 1).reverse.prod).reverse.prod := by
  refine LinearMap.ext fun X => ?_
  -- the integral over the law of the circuit is an integral over the gates
  have h1 : Rqc.groupTwirl (chainLaw s (Measure.pi fun t => Measure.pi (μ t))) (parRepA 2 0 Unit) X =
      Rqc.mint (Measure.pi fun t => Measure.pi (μ t)) fun g : GateArray n q T =>
        twoHom n q (chainCircuit s g) * X * (twoHom n q (chainCircuit s g))ᴴ := by
    ext i j
    have hF : Continuous fun U : UG (Reg n q) => (twoHom n q U * X * (twoHom n q U)ᴴ) i j := by
      simp only [twoHom_coe]
      exact (Rqc.continuous_conj_rep (parRepA 2 0 Unit) X).matrix_elem i j
    show ∫ U : UG (Reg n q), ((parRepA 2 0 Unit U : TwoMat n q) * X * (parRepA 2 0 Unit U : TwoMat n q)ᴴ) i j
      ∂(chainLaw s (Measure.pi fun t => Measure.pi (μ t))) = _
    simp only [← twoHom_coe]
    rw [chainLaw_eq_map]
    exact integral_map (continuous_chainCircuit_ug s).measurable.aemeasurable hF.aestronglyMeasurable
  have hlayer : ∀ (r : ℕ) (h : Fin (n - 1) → UG (Fin q × Fin q)), twoHom n q (chainGates r h) =
      (List.ofFn fun i => twoHom n q (layerGate r i (h i))).reverse.prod := fun r h => by
    rw [chainGates_eq_reverse, map_ofFn_reverse_prod]
  have hE : ∀ (t : Fin T) (Y : TwoMat n q), (List.ofFn fun i : Fin (n - 1) =>
      if i.1 % 2 = (s + t.1) % 2 then lawTw (μ t i) (pathEdge n i) else 1).reverse.prod Y =
        Rqc.mint (Measure.pi (μ t)) fun h => twoHom n q (chainGates ((s + t.1) % 2) h) * Y *
          (twoHom n q (chainGates ((s + t.1) % 2) h))ᴴ := by
    intro t Y
    simp only [hlayer]
    exact Eq.symm (mint_pi_ofFn_reverse_prod (n - 1) (μ t) (fun i u => twoHom n q (layerGate ((s + t.1) % 2) i u))
      (fun i => continuous_twoHom.comp (continuous_layerGate _ i)) _
      (fun i Z => gate_twirl_apply (μ t i) ((s + t.1) % 2) i Z) Y)
  rw [h1]
  simp only [chainCircuit, map_ofFn_reverse_prod]
  exact mint_pi_ofFn_reverse_prod T (fun t => Measure.pi (μ t))
    (fun t h => twoHom n q (chainGates ((s + t.1) % 2) h))
    (fun t => continuous_twoHom.comp (continuous_chainGates _)) _ hE X

/-! ## Maps that agree with Haar on the operators `wallOp S` -/

/-- The values `l (E (wallOp S))` of the Haar twirl `E` are fixed by the kernel of a Haar gate. -/
private theorem cutAvg_haarCE (hq : 2 ≤ q) (e : Edge n) (l : TwoMat n q →ₗ[ℂ] ℂ) :
    cutAvg q e (fun S => l (haarCE 2 0 Unit (wallOp S))) = fun S => l (haarCE 2 0 Unit (wallOp S)) := by
  funext S
  by_cases hc : IsConflict S e
  · have h1 := haarCE_gateCE 2 0 Unit e (wallOp (q := q) S)
    rw [gateCE_wallOp_cross hq hc, map_smul, map_add] at h1
    rw [cutAvg_of_conflict _ hc, ← h1, map_smul, map_add, Complex.real_smul, smul_eq_mul]
    push_cast
    rfl
  · exact cutAvg_of_not_conflict _ hc

/-- A map that absorbs all one-site twirls and acts on the operators `wallOp S` by `exactKer` is the Haar twirl. -/
theorem eq_haarCE_of_exactKer (hq : 2 ≤ q) (hn : 2 ≤ n) (s : ℕ) {F : Module.End ℂ (TwoMat n q)}
    (h1 : ∀ k X, F (regionCE 2 0 Unit {k} X) = F X)
    (h2 : ∀ (S : Finset (Fin n)) (l : TwoMat n q →ₗ[ℂ] ℂ),
      l (F (wallOp S)) = exactKer n q s (fun S' => l (wallOp S')) S) : F = haarCE 2 0 Unit := by
  refine ext_of_wallOp hq h1 (fun k X => haarCE_regionCE 2 0 Unit {k} X) fun S => ?_
  ext a b
  let l : TwoMat n q →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ a b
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

private theorem Acts.mul {T T' : Module.End ℂ (TwoMat n q)} {K K' : Module.End ℝ (Finset (Fin n) → ℂ)}
    (h : Acts T K) (h' : Acts T' K') : Acts (T * T') (K' * K) := fun S l =>
  (h' S (l ∘ₗ T)).trans (congrFun (congrArg K' (funext fun S' => h S' l)) S)

private theorem Acts.ofFn {m : ℕ} {T : Fin m → Module.End ℂ (TwoMat n q)}
    {K : Fin m → Module.End ℝ (Finset (Fin n) → ℂ)} (h : ∀ i, Acts (T i) (K i)) :
    Acts (List.ofFn T).reverse.prod (List.ofFn K).prod := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    rw [ofFn_reverse_prod_succ T, List.ofFn_succ, List.prod_cons]
    exact Acts.mul (ih fun i => h i.succ) (h 0)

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
  let L : Fin n → Module.End ℂ (TwoMat n q) := fun t => (List.ofFn (G t)).reverse.prod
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
      simp only [G, ite_eq_left hi]
      exact LinearMap.ext fun Y => lawTw_dressedGate_regionCE hq W (w0 t i) (w1 t i) (pathEdge n i) hk Y
    have a2 : ∀ t i, G t i * R = G t i ∨ G t i * R = R * G t i := by
      intro t i
      by_cases hi : i.1 % 2 = (s + t.1) % 2
      · by_cases hk : k = (pathEdge n i).1.1 ∨ k = (pathEdge n i).1.2
        · exact Or.inl (a1 t i hk hi)
        · refine Or.inr ?_
          simp only [G, ite_eq_left hi]
          exact LinearMap.ext fun Y => lawTw_regionCE_comm (dressedGate W (w t i)) (pathEdge n i) (not_or.1 hk) Y
      · refine Or.inr ?_
        simp only [G, ite_eq_right hi, one_mul, mul_one]
    -- a bond at the site `k` is in layer `0` or in layer `1`
    have hk := k.isLt
    let i₀ : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
    let t₀ : Fin n := ⟨(s + (k.1 - 1)) % 2, by omega⟩
    have c1 : i₀.1 % 2 = (s + t₀.1) % 2 := by
      show (k.1 - 1) % 2 = (s + (s + (k.1 - 1)) % 2) % 2
      omega
    have c2 : k = (pathEdge n i₀).1.1 ∨ k = (pathEdge n i₀).1.2 := by
      simp only [Fin.ext_iff]
      show k.1 = k.1 - 1 ∨ k.1 = k.1 - 1 + 1
      omega
    have c3 : L t₀ * R = L t₀ := (ofFn_absorb (G t₀) (a2 t₀)).2 ⟨i₀, a1 t₀ i₀ c2 c1⟩
    exact LinearMap.congr_fun ((ofFn_absorb L fun t => (ofFn_absorb (G t) (a2 t)).1).2 ⟨t₀, c3⟩) X
  · -- the action on the operators `wallOp S`
    have d1 : ∀ t i, Acts (G t i) (if i.1 % 2 = (s + t.1) % 2 then
        gateKer q (swapWeight q (crossGap n t.1 i.1)) (pathEdge n i) else 1) := by
      intro t i
      simp only [G]
      split_ifs
      · exact fun S l => lawTw_dressedGate_wallOp hq hW (w0 t i) (w1 t i) (pathEdge n i) S l
      · exact fun _ _ => rfl
    exact Acts.ofFn fun t => Acts.ofFn (d1 t)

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
