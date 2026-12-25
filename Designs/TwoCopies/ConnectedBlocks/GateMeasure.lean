import Designs.TwoCopies.ConnectedBlocks.MomentChain

/-!
# The product measure on gates: Fubini
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace BlockEquilibration

open ExactEntropyStatement

variable {n q : ℕ}

private instance {d : ℕ} : IsProbabilityMeasure (haar : Measure (U d)) :=
  ⟨Measure.haarMeasure_self⟩

private instance {d : ℕ} : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

private instance {d : ℕ} : SecondCountableTopology (U d) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private theorem circuit_cons (e : Gate n) (S : List (Gate n)) (u : Fin (S.length + 1) → U (q * q)) :
    circuit (q := q) (e :: S) u = twoSiteGate e (u 0) * circuit S (Fin.tail u) := by
  show (List.ofFn (n := S.length + 1) fun i => twoSiteGate ((e :: S).get i) (u i)).prod = _
  rw [List.ofFn_succ, List.prod_cons]
  rfl

private theorem continuous_twoSiteGate (e : Gate n) :
    Continuous fun u : U (q * q) => twoSiteGate (q := q) e u := by
  refine continuous_matrix fun x y => ?_
  unfold twoSiteGate
  split_ifs
  · exact continuous_subtype_val.matrix_elem _ _
  · exact continuous_const

private theorem continuous_circuit :
    ∀ S : List (Gate n), Continuous fun u : Fin S.length → U (q * q) => circuit (q := q) S u
  | [] => by
    have : (fun u : Fin 0 → U (q * q) => circuit (q := q) ([] : List (Gate n)) u) = fun _ => 1 := by
      funext u; simp [circuit]
    exact this ▸ continuous_const
  | e :: S => by
    have h : Continuous fun u : Fin (S.length + 1) → U (q * q) =>
        twoSiteGate (q := q) e (u 0) * circuit (q := q) S (Fin.tail u) :=
      ((continuous_twoSiteGate e).comp (continuous_apply 0)).matrix_mul
        ((continuous_circuit S).comp (continuous_pi fun i => continuous_apply _))
    exact h.congr fun u => (circuit_cons e S u).symm

private theorem continuous_conj {X : Type*} [TopologicalSpace X]
    {F : X → Matrix (Basis n q) (Basis n q) ℂ} (hF : Continuous F) (Z : Op n q) (f g : W n q) :
    Continuous fun x => (dbl (F x) * Z * (dbl (F x))ᴴ) f g := by
  have hd : Continuous fun x => dbl (F x) :=
    continuous_matrix fun a b => (hF.matrix_elem _ _).mul (hF.matrix_elem _ _)
  exact ((hd.matrix_mul continuous_const).matrix_mul hd.matrix_conjTranspose).matrix_elem f g

private theorem integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {F : X → ℂ}
    (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral passes through fixed matrix factors. -/
private theorem integral_sandwich {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : Op n q) (Y : X → Op n q) (hY : ∀ a b, Integrable (fun x => Y x a b) μ) (f g : W n q) :
    ∫ x, (A * Y x * B) f g ∂μ = (A * (Matrix.of fun a b => ∫ x, Y x a b ∂μ) * B) f g := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.of_apply]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    ((hY a b).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => ((hY a b).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_mul_const, integral_const_mul]

/-- Independent gates: the expected conjugation by the circuit is `schedMoment S`. -/
theorem circuit_moment_eq (S : List (Gate n)) (Z : Op n q) (f g : W n q) :
    ∫ u, (dbl (circuit (q := q) S u) * Z * (dbl (circuit (q := q) S u))ᴴ) f g
      ∂(Measure.pi fun _ : Fin S.length => (haar : Measure (U (q * q)))) = schedMoment S Z f g := by
  induction S generalizing f g with
  | nil =>
    have : ∀ u : Fin 0 → U (q * q), circuit (q := q) ([] : List (Gate n)) u = 1 := fun u => by
      simp [circuit]
    show ∫ u : Fin 0 → U (q * q), _ ∂(Measure.pi fun _ => (haar : Measure (U (q * q)))) = Z f g
    simp [this, dbl_one]
  | cons e S ih =>
    let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (S.length + 1) => U (q * q)) 0
    have hmp : MeasurePreserving e' (Measure.pi fun _ => (haar : Measure (U (q * q))))
        ((haar : Measure (U (q * q))).prod (Measure.pi fun _ => haar)) :=
      measurePreserving_piFinSuccAbove (fun _ => haar) 0
    let Y : (Fin S.length → U (q * q)) → Op n q := fun V =>
      dbl (circuit S V) * Z * (dbl (circuit S V))ᴴ
    let F : U (q * q) × (Fin S.length → U (q * q)) → ℂ := fun p =>
      (dbl (twoSiteGate e p.1) * Y p.2 * (dbl (twoSiteGate e p.1))ᴴ) f g
    have hG : Continuous fun p : U (q * q) × (Fin S.length → U (q * q)) =>
        twoSiteGate (q := q) e p.1 * circuit (q := q) S p.2 :=
      ((continuous_twoSiteGate e).comp continuous_fst).matrix_mul
        ((continuous_circuit S).comp continuous_snd)
    have hFc : Continuous F := by
      refine (continuous_conj hG Z f g).congr fun p => ?_
      simp only [F, Y, dbl_mul, conjTranspose_mul, Matrix.mul_assoc]
    have hF : ∀ u : Fin (S.length + 1) → U (q * q),
        (dbl (circuit (q := q) (e :: S) u) * Z * (dbl (circuit (q := q) (e :: S) u))ᴴ) f g =
          F (e' u) := by
      intro u
      rw [circuit_cons]
      simp [F, Y, e', MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, dbl_mul,
        conjTranspose_mul, Matrix.mul_assoc]
    have hY : ∀ a b, Integrable (fun V => Y V a b)
        (Measure.pi fun _ : Fin S.length => (haar : Measure (U (q * q)))) := fun a b =>
      integrable_of_cont _ (continuous_conj (continuous_circuit S) Z a b)
    calc _ = ∫ u : Fin (S.length + 1) → U (q * q), F (e' u)
          ∂(Measure.pi fun _ => (haar : Measure (U (q * q)))) := integral_congr_ae (.of_forall hF)
      _ = ∫ p, F p ∂((haar : Measure (U (q * q))).prod (Measure.pi fun _ => haar)) :=
          hmp.integral_comp e'.measurableEmbedding F
      _ = ∫ u : U (q * q), ∫ V, F (u, V) ∂(Measure.pi fun _ => haar) ∂haar :=
          integral_prod F (integrable_of_cont _ hFc)
      _ = ∫ u : U (q * q), (dbl (twoSiteGate e u) * schedMoment S Z *
            (dbl (twoSiteGate e u))ᴴ) f g ∂haar := by
          refine integral_congr_ae (.of_forall fun u => ?_)
          simp only [F]
          rw [integral_sandwich _ _ _ Y hY]
          have hm : (Matrix.of fun a b => ∫ V, Y V a b ∂(Measure.pi fun _ => haar)) =
              schedMoment S Z := by
            ext a b
            exact ih a b
          rw [hm]
      _ = schedMoment (e :: S) Z f g := rfl

theorem circuit_moment_integrable (S : List (Gate n)) (Z : Op n q) (f g : W n q) :
    Integrable (fun u => (dbl (circuit (q := q) S u) * Z * (dbl (circuit (q := q) S u))ᴴ) f g)
      (Measure.pi fun _ : Fin S.length => (haar : Measure (U (q * q)))) :=
  integrable_of_cont _ (continuous_conj (continuous_circuit S) Z f g)

end BlockEquilibration
