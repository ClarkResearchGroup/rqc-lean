import Designs.Strong.Relative.DegreeDecay.Regions
import RqcLean.Haar.Weingarten.GateAverage

/-!
# The two layers of an interval on eigenvectors of its Casimir operator

The interval `[s, s + m)` of a chain of `n` sites of dimension `q` starts at an even site. The Casimir operators of the
shorter intervals `[s, s + i)`, divided by their dimensions, and the averages over the edges of the interval satisfy the
assumptions of `WeightedChain` (`RqcLean/Matrix/Projections/WeightedChain.lean`). The inequality for one gate comes from
`LieAction.integral_conj_le_site`, and for qubits from `LieAction.exists_integral_conj_le`: the average over an
edge absorbs the gates on that edge, so a weight between two copies of the average may be replaced by its mean over the
gate.

## Main definitions

* `intervalV P s i`: the Casimir operator of the interval `[s, s + i)` for a representation `P` of the unitary group of
  the chain, divided by the dimension `q^i`;
* `gateProj q n j s i`: the average over the edge `(s + i - 1, s + i)`, as an operator on a Hilbert space.

## Main results

* `proj_mul_shiftRpow_mul_proj_le`: the inequality for one gate, for a projection that absorbs the gate;
* **`weightedChain_intervalV`**: the assumptions of `WeightedChain` for a general representation;
* `intervalDecay_of_gateAverageBound`: on an eigenvector with eigenvalue `q^m v` of the Casimir operator of an interval
  of `m` sites, the two brickwork layers inside the interval have quadratic form at most `C q^(a m) (1 + v)^(-b)` with
  constants `C ≥ 1` and `0 < a < b ≤ 1`, if the constant for one gate is larger than `q^(-(p' - p))`;
* **`exists_intervalDecay_of_siteMoments`**: this holds for every `q` for which the scalar functions `ξ` of a random
  gate have `E ξ^(-1/512) ≤ λ^(-1/512)` with `λ > q^(-3)` and a bounded moment `E ξ^(-1/4)`;
* **`exists_intervalDecay`**: it holds for qubits. This is Proposition 30 of Li (arXiv 2612.28380).
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op edgeTwirlL)

/-! ## One gate, for a general representation -/

section Gate

/-- The bound for the average over one gate on two sites of dimension `q`, with given constants `κ` and `L` and
exponents `p` and `p'`. `LieAction.integral_conj_le_site` gives it with `p = 0` and `p' = 1`, and
`LieAction.exists_integral_conj_le` for qubits with `p = 1/9` and `p' = 8/9`. -/
def GateAverageBound (q : ℕ) (κ L p p' : ℝ) : Prop :=
  ∀ {α H : Type} [Fintype α] [DecidableEq α] [Nonempty α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] (P : LieAction (α × (Fin q × Fin q)) H),
    ∫ g, (P.R (embSndU (Equiv.refl (α × (Fin q × Fin q))) g) : H →L[ℂ] H) *
        shiftRpow L (P.V (Equiv.prodAssoc α (Fin q) (Fin q)).symm) (-(1 / 512)) *
        star (P.R (embSndU (Equiv.refl (α × (Fin q × Fin q))) g) : H →L[ℂ] H) ∂haarι (Fin q × Fin q) ≤
      κ ^ (-(1 / 512) : ℝ) •
        (shiftRpow L (P.V (Equiv.refl (α × (Fin q × Fin q)))) (-(p * (1 / 512))) *
          shiftRpow L ((((Fintype.card (α × (Fin q × Fin q)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) (-(p' * (1 / 512))))

variable {q : ℕ} {κ L p p' : ℝ} {α H : Type} [Fintype α] [DecidableEq α] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- **One gate.** Let the orthogonal projection `E` absorb all gates on the last two sites. Then the weight
`(L + V_i)^(-t)` between two copies of `E` is bounded by its average over the gate. -/
theorem proj_mul_shiftRpow_mul_proj_le [Nonempty α] (hb : GateAverageBound q κ L p p')
    (P : LieAction (α × (Fin q × Fin q)) H) {E : H →L[ℂ] H} (hE : IsStarProjection E)
    (hR : ∀ g, (P.R (embSndU (Equiv.refl (α × (Fin q × Fin q))) g) : H →L[ℂ] H) * E = E) :
    E * shiftRpow L (P.V (Equiv.prodAssoc α (Fin q) (Fin q)).symm) (-(1 / 512)) * E ≤
      κ ^ (-(1 / 512) : ℝ) • (E * shiftRpow L (P.V (Equiv.refl (α × (Fin q × Fin q)))) (-(p * (1 / 512))) *
        shiftRpow L ((((Fintype.card (α × (Fin q × Fin q)) : ℝ)⁻¹ : ℝ) : ℂ) • P.cas) (-(p' * (1 / 512))) * E) := by
  have h0 := hb P
  set S : H →L[ℂ] H := shiftRpow L (P.V (Equiv.prodAssoc α (Fin q) (Fin q)).symm) (-(1 / 512)) with hS
  let F : Matrix.unitaryGroup (Fin q × Fin q) ℂ → H →L[ℂ] H := fun g =>
    (P.R (embSndU (Equiv.refl (α × (Fin q × Fin q))) g) : H →L[ℂ] H)
  have hl : ∀ g, star (F g) * E = E := fun g => by
    have h1 : star (F g) * F g = 1 := Unitary.coe_star_mul_self _
    calc star (F g) * E = star (F g) * (F g * E) := by rw [show F g * E = E from hR g]
      _ = E := by rw [← mul_assoc, h1, one_mul]
  have hr : ∀ g, E * F g = E := fun g => by
    have h1 := congrArg star (hl g)
    rwa [star_mul, star_star, hE.isSelfAdjoint.star_eq] at h1
  have h1 : ∀ g, E * (F g * S * star (F g)) * E = E * S * E := fun g => by
    calc E * (F g * S * star (F g)) * E = E * F g * S * (star (F g) * E) := by simp only [mul_assoc]
      _ = E * S * E := by rw [hr, hl]
  have hcF : Continuous F := by
    refine P.continuous_R.comp (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _)
    exact continuous_const.mul (continuous_subtype_val.matrix_elem _ _)
  have hi : Integrable (fun g => F g * S * star (F g)) (haarι (Fin q × Fin q)) :=
    integrable_of_continuous _ ((hcF.mul continuous_const).mul hcF.star)
  have h2 : E * (∫ g, F g * S * star (F g) ∂haarι (Fin q × Fin q)) * E = E * S * E := by
    rw [← integral_const_mul_of_integrable hi, ← integral_mul_const_of_integrable (hi.const_mul E)]
    simp only [h1]
    rw [integral_const, probReal_univ, one_smul]
  have h3 := hE.isSelfAdjoint.conjugate_le_conjugate h0
  refine (h2.symm.le.trans h3).trans_eq ?_
  rw [mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

/-- If there are no sites before the gate, the Casimir operator of every region vanishes on the vectors that are fixed
by the gate. -/
theorem V_mul_eq_zero_of_unique [Unique α] {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ]
    [DecidableEq σ] (P : LieAction (α × (Fin q × Fin q)) H) {E : H →L[ℂ] H}
    (hR : ∀ g, (P.R (embSndU (Equiv.refl (α × (Fin q × Fin q))) g) : H →L[ℂ] H) * E = E)
    (f : (α × (Fin q × Fin q)) ≃ κ × σ) : P.V f * E = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change P.V f (E x) = 0
  refine P.V_apply_eq_zero_of_cas f ?_
  let e : (α × (Fin q × Fin q)) ≃ (Fin q × Fin q) × α :=
    (Equiv.refl (α × (Fin q × Fin q))).trans (Equiv.prodComm α (Fin q × Fin q))
  rw [← P.casOn_eq_cas_of_unique e]
  refine P.casOn_apply_eq_zero_of_fixed e fun u => ?_
  have h1 : embFstU e u = embSndU (Equiv.refl (α × (Fin q × Fin q))) u := Subtype.ext (embFst_prodComm _ _)
  rw [h1]
  exact DFunLike.congr_fun (hR u) x

end Gate

/-! ## The intervals that start at a fixed site -/

section Intervals

variable {n q : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

/-- The Casimir operator of the interval `[s, s + i)`, divided by the dimension `q^i`. -/
def intervalV (P : LieAction (Reg n q) H) (s i : ℕ) : H →L[ℂ] H := P.V (splitReg (chainInterval n s (s + i)) q)

/-- A matrix on an interval is a matrix on every longer interval with the same left end. -/
theorem exists_embFst_chainInterval_eq {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (M : Matrix (SiteReg (chainInterval n a b) q) (SiteReg (chainInterval n a b) q) ℂ) :
    ∃ M' : Matrix (SiteReg (chainInterval n a c) q) (SiteReg (chainInterval n a c) q) ℂ,
      embFst (splitReg (chainInterval n a c) q) M' = embFst (splitReg (chainInterval n a b) q) M := by
  rw [← chainInterval_union hab hbc]
  exact ⟨_, (embFst_splitReg_union (disjoint_chainInterval le_rfl) M 1).trans (by rw [embFst_one, Matrix.mul_one])⟩

theorem commute_intervalV_of_le (P : LieAction (Reg n q) H) (s : ℕ) {i k : ℕ} (h : i ≤ k) :
    Commute (intervalV P s i) (intervalV P s k) := by
  have h1 : Commute (P.casOn (splitReg (chainInterval n s (s + k)) q))
      (P.casOn (splitReg (chainInterval n s (s + i)) q)) :=
    P.commute_casOn_of_forall _ fun M => by
      obtain ⟨M', hM⟩ := exists_embFst_chainInterval_eq (Nat.le_add_right s i) (Nat.add_le_add_left h s) M
      rw [← hM]
      exact (P.commute_rho_embFst_casOn _ M').symm
  exact h1.lieAction_V.symm.lieAction_V

theorem commute_intervalV (P : LieAction (Reg n q) H) (s i k : ℕ) :
    Commute (intervalV P s i) (intervalV P s k) := by
  rcases le_total i k with h | h
  · exact commute_intervalV_of_le P s h
  · exact (commute_intervalV_of_le P s h).symm

theorem intervalV_zero (P : LieAction (Reg n q) H) (s : ℕ) : intervalV P s 0 = 0 := by
  have : IsEmpty (chainInterval n s (s + 0)) := ⟨fun k => by
    have h := mem_chainInterval.1 k.2
    omega⟩
  exact P.V_eq_zero_of_unique _

/-- **The operators near one edge.** A splitting of the chain into the interval `[s, s + k)`, the two sites of the edge
`(s + k, s + k + 1)` and the other sites, that identifies the operators of the intervals of `k`, `k + 1` and `k + 2`
sites and the gates on the edge. -/
theorem exists_splitting_intervalV (P : LieAction (Reg n q) H) {s k : ℕ} (h : s + k + 1 < n) :
    ∃ e : Reg n q ≃ (SiteReg (chainInterval n s (s + k)) q × (Fin q × Fin q)) ×
        CompReg (chainInterval n s (s + k + 2)) q,
      (P.restrict e).V (Equiv.refl _) = intervalV P s k ∧
      (P.restrict e).V (Equiv.prodAssoc _ (Fin q) (Fin q)).symm = intervalV P s (k + 1) ∧
      P.V e = intervalV P s (k + 2) ∧
      ∀ u, embFst e (embSnd (Equiv.refl _) u) = PathGap.gateAt ⟨s + k, by omega⟩ u := by
  obtain ⟨e, f, f', h1, h2, h3, h4⟩ := exists_gateSplitting (n := n) (q := q) (s := s) (i := k + 1) (by omega) h
  refine ⟨e, ?_, ?_, ?_, h4⟩
  · rw [LieAction.V_restrict]
    exact P.V_congr (Equiv.refl _) h1
  · rw [LieAction.V_restrict]
    exact P.V_congr f h2
  · exact P.V_congr f' h3

/-- **The weighted chain of an interval.** Let `E i`, `1 ≤ i < m`, be orthogonal projections such that `E i` absorbs the
gates on the edge `(s + i - 1, s + i)`, commutes with the Casimir operators of the intervals `[s, s + k)`, `k ≠ i`, and
with `E k` if `i` and `k` have the same parity. Then these operators satisfy the assumptions of `WeightedChain`. -/
theorem weightedChain_intervalV [NeZero q] {κ L p p' : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L) (hp : 0 ≤ p) (hpp : p + p' = 1)
    (hb : GateAverageBound q κ L p p')
    (P : LieAction (Reg n q) H) {s m : ℕ} (hm : 2 ≤ m) (hsm : s + m ≤ n) {E : ℕ → H →L[ℂ] H}
    (hE : ∀ i, 1 ≤ i → i < m → IsStarProjection (E i))
    (hR : ∀ (k : ℕ) (hk : k + 1 < m) (u : Matrix.unitaryGroup (Fin q × Fin q) ℂ) (g : Matrix.unitaryGroup (Reg n q) ℂ),
      (g : Matrix (Reg n q) (Reg n q) ℂ) =
          PathGap.gateAt ⟨s + k, by omega⟩ (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) →
        (P.R g : H →L[ℂ] H) * E (k + 1) = E (k + 1))
    (hEV : ∀ i, 1 ≤ i → i < m → ∀ k ≤ m, k ≠ i → Commute (E i) (intervalV P s k))
    (hEE : ∀ i, 1 ≤ i → i < m → ∀ k, 1 ≤ k → k < m → i % 2 = k % 2 → Commute (E i) (E k)) :
    WeightedChain (intervalV P s) E m L κ ((q : ℝ) ^ 2) (1 / 512) p p' where
  two_le := hm
  L_pos := zero_lt_one.trans_le hL
  κ_pos := hκ
  one_le_b := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  t_nonneg := by norm_num
  p_nonneg := hp
  p_add := hpp
  nonneg i _ := P.V_nonneg _
  comm i _ k _ := commute_intervalV P s i k
  zero := intervalV_zero P s
  proj := hE
  comm_gate := hEV
  comm_parity := hEE
  first := by
    obtain ⟨e, -, h2, -, h4⟩ := exists_splitting_intervalV P (s := s) (k := 0) (by omega)
    have : IsEmpty (chainInterval n s (s + 0)) := ⟨fun k => by
      have h := mem_chainInterval.1 k.2
      omega⟩
    rw [← h2]
    exact V_mul_eq_zero_of_unique (P.restrict e)
      (fun g => hR 0 (by omega) g (embFstU e (embSndU (Equiv.refl _) g)) (h4 _)) _
  last := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨e, -, h2, h3, -⟩ := exists_splitting_intervalV P (s := s) (k := k) (by omega)
    change intervalV P s (k + 1) ≤ _
    rw [← h2, ← h3, LieAction.V_restrict]
    refine (P.V_nestEquiv_le e _).trans_eq ?_
    rw [Fintype.card_fin]
    rfl
  one_gate i hi him := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    obtain ⟨e, h1, h2, h3, h4⟩ := exists_splitting_intervalV P (s := s) (k := k) (by omega)
    change E (k + 1) * shiftRpow L (intervalV P s (k + 1)) (-(1 / 512)) * E (k + 1) ≤
      κ ^ (-(1 / 512) : ℝ) • (E (k + 1) * shiftRpow L (intervalV P s k) (-(p * (1 / 512))) *
        shiftRpow L (intervalV P s (k + 2)) (-(p' * (1 / 512))) * E (k + 1))
    rw [← h1, ← h2, ← h3]
    exact proj_mul_shiftRpow_mul_proj_le hb (P.restrict e) (hE _ hi him)
      fun g => hR k him g (embFstU e (embSndU (Equiv.refl _) g)) (h4 _)

end Intervals

/-! ## The averages over the edges of a brickwork circuit -/

section Brickwork

variable {q n j s m : ℕ}

/-- The average over the edge `(s + i - 1, s + i)` of a chain on `j` copies, as an operator on the Hilbert space
of operators on `j` copies; the identity if there is no such edge. -/
def gateProj (q n j s i : ℕ) : EuclideanSpace ℂ ((Fin j → Reg n q) × (Fin j → Reg n q)) →L[ℂ]
    EuclideanSpace ℂ ((Fin j → Reg n q) × (Fin j → Reg n q)) :=
  if h : s + i - 1 < n - 1 then hsCLM (edgeTwirlL q j ⟨s + i - 1, h⟩) else 1

theorem gateProj_eq {i : ℕ} (e : Fin (n - 1)) (h : s + i - 1 = e.1) :
    gateProj q n j s i = hsCLM (edgeTwirlL q j e) := by
  obtain ⟨e, he⟩ := e
  change s + i - 1 = e at h
  subst h
  exact dite_eq_left he

/-- The average over an edge absorbs the gates on that edge. -/
theorem copiesAction_R_mul_hsCLM_edgeTwirlL (e : Fin (n - 1)) (u : Matrix.unitaryGroup (Fin q × Fin q) ℂ)
    (g : Matrix.unitaryGroup (Reg n q) ℂ) (hg : (g : Matrix (Reg n q) (Reg n q) ℂ) =
      PathGap.gateAt e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) :
    ((copiesAction (Reg n q) j).R g : EuclideanSpace ℂ ((Fin j → Reg n q) × (Fin j → Reg n q)) →L[ℂ] _) *
      hsCLM (edgeTwirlL q j e) = hsCLM (edgeTwirlL q j e) :=
  clm_ext_vecE fun X => by
    rw [mul_apply_eq_comp, hsCLM_vecE, copiesAction_R_vecE, hg]
    exact congrArg vecE ((inRepCommutant_groupTwirl (haarι (Fin q × Fin q))
      ((tpowRepι j (Reg n q)).comp (PathGap.gateRep e)) X).conj_eq u)

/-- The Casimir operator of an interval commutes with the average over an edge inside it or disjoint from it. -/
theorem commute_hsCLM_edgeTwirlL_intervalV {k : ℕ} {e : Fin (n - 1)}
    (he : (s ≤ e.1 ∧ e.1 + 1 < s + k) ∨ e.1 + 1 < s ∨ s + k ≤ e.1) :
    Commute (hsCLM (edgeTwirlL q j e)) (intervalV (copiesAction (Reg n q) j) s k) := by
  have h1 : (copiesAction (Reg n q) j).casOn (splitReg (chainInterval n s (s + k)) q) =
      hsCLM (regionCas (splitReg (chainInterval n s (s + k)) q)) :=
    clm_ext_vecE fun X => by rw [copiesAction_casOn_vecE_eq_regionCas, hsCLM_vecE]
  refine Commute.lieAction_V ?_
  rw [h1]
  exact commute_hsCLM fun X => (regionCas_edgeTwirlL_comm he X).symm

/-- The Casimir operators of the intervals `[s, s + i)` and the averages over the edges satisfy the assumptions of
`WeightedChain`. -/
theorem weightedChain_gateProj [NeZero q] {κ L p p' : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L) (hp : 0 ≤ p) (hpp : p + p' = 1)
    (hb : GateAverageBound q κ L p p') (j : ℕ) (hm : 2 ≤ m)
    (hsm : s + m ≤ n) : WeightedChain (intervalV (copiesAction (Reg n q) j) s) (gateProj q n j s) m L κ
      ((q : ℝ) ^ 2) (1 / 512) p p' := by
  have hg : ∀ i, 1 ≤ i → i < m → ∃ e : Fin (n - 1), e.1 = s + i - 1 ∧ gateProj q n j s i = hsCLM (edgeTwirlL q j e) :=
    fun i h1 h2 => ⟨⟨s + i - 1, by omega⟩, rfl, gateProj_eq _ rfl⟩
  refine weightedChain_intervalV hκ hL hp hpp hb _ hm hsm (fun i h1 h2 => ?_) (fun k hk u g hu => ?_)
    (fun i h1 h2 k _ hki => ?_) (fun i h1 h2 k h3 h4 hik => ?_)
  · obtain ⟨e, -, he⟩ := hg i h1 h2
    rw [he]
    exact (PathGap.isHSProjection_edgeTwirlL q j e).isStarProjection_hsCLM
  · rw [gateProj_eq ⟨s + k, by omega⟩ rfl]
    exact copiesAction_R_mul_hsCLM_edgeTwirlL _ u g hu
  · obtain ⟨e, he', he⟩ := hg i h1 h2
    rw [he]
    exact commute_hsCLM_edgeTwirlL_intervalV (by omega)
  · obtain ⟨e, he', he⟩ := hg i h1 h2
    obtain ⟨e₂, he₂', he₂⟩ := hg k h3 h4
    rw [he, he₂]
    exact commute_hsCLM fun X => PathGap.edgeTwirlL_comm_of_parity q j (by omega) X

/-- The gates of a layer inside the interval, numbered from the left end of the interval. -/
def gateNumbers (n s m r : ℕ) : List ℕ := (intervalGates n s (s + m) r).map fun e => e.1 - s + 1

theorem mem_gateNumbers (hs : Even s) (hsm : s + m ≤ n) {r i : ℕ} :
    i ∈ gateNumbers n s m r ↔ 1 ≤ i ∧ i < m ∧ (i + 1) % 2 = r := by
  have hs' := Nat.even_iff.1 hs
  rw [gateNumbers, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_intervalGates.1 he
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨s + i - 1, by omega⟩, mem_intervalGates.2 ?_, ?_⟩
    · change (s + i - 1) % 2 = r ∧ s ≤ s + i - 1 ∧ s + i - 1 + 1 < s + m
      omega
    · change s + i - 1 - s + 1 = i
      omega

theorem prod_map_gateProj (r : ℕ) :
    ((gateNumbers n s m r).map (gateProj q n j s)).prod = hsCLM (intervalLayer q j n s (s + m) r) := by
  rw [intervalLayer, hsCLM_listComp, gateNumbers, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  obtain ⟨-, h1, -⟩ := mem_intervalGates.1 he
  have h2 : s + (e.1 - s + 1) - 1 = e.1 := by omega
  exact gateProj_eq e h2

end Brickwork

/-- **From one gate to an interval** (Li, Proposition 30). If the constant `κ < 1` for one gate is larger than
`q^(-(p' - p))`, then the bound `IntervalDecay q C a b` holds with `a = log_q (1/κ) / 512` and `b = (p' - p) / 512`. -/
theorem intervalDecay_of_gateAverageBound {q : ℕ} (hq : 2 ≤ q) {κ L p p' : ℝ} (hp : 0 ≤ p) (hpp : p + p' = 1)
    (hκ : (q : ℝ) ^ (-(p' - p)) < κ) (hκ1 : κ < 1) (hL : 1 ≤ L) (hb : GateAverageBound q κ L p p') :
    ∃ C a b : ℝ, 1 ≤ C ∧ 0 < a ∧ a < b ∧ b ≤ 1 ∧ IntervalDecay q C a b := by
  have : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hκ0 : 0 < κ := (Real.rpow_pos_of_pos hq0 _).trans hκ
  have h1 : 0 < Real.logb q κ⁻¹ := Real.logb_pos hq1 ((one_lt_inv₀ hκ0).2 hκ1)
  have h2 : Real.logb q κ⁻¹ < p' - p := by
    have h3 := (Real.lt_logb_iff_rpow_lt hq1 hκ0).2 hκ
    rw [Real.logb_inv]
    linarith only [h3]
  have hp' : 0 < p' - p := h1.trans h2
  refine ⟨((q : ℝ) ^ 2) ^ (p * (1 / 512) : ℝ) * L ^ ((p' - p) * (1 / 512) : ℝ), 1 / 512 * Real.logb q κ⁻¹,
    (p' - p) * (1 / 512), ?_, by positivity, by linarith only [h2], by linarith only [hp, hpp], ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one_le_pow₀ hq1.le) (by positivity))
      (Real.one_le_rpow hL (by positivity))
  intro n j s m hs hm hsm v hv X hX
  have hW := weightedChain_gateProj hκ0 hL hp hpp hb j hm hsm
  have hcard : (Fintype.card (SiteReg (chainInterval n s (s + m)) q) : ℝ) = (q : ℝ) ^ m := by
    rw [card_SiteReg, card_chainInterval hsm, Nat.add_sub_cancel_left, Nat.cast_pow]
  have hx : intervalV (copiesAction (Reg n q) j) s m (vecE X) = (v : ℂ) • vecE X := by
    rw [intervalV, copiesAction_V_vecE_eq_smul_iff, hcard]
    exact hX
  have h := hW.norm_sq_layers_le_rpow_dim hL hκ1.le (by linarith only [hp']) hq (lo := gateNumbers n s m 0)
    (le := gateNumbers n s m 1) (fun i => (mem_gateNumbers hs hsm).trans (by omega))
    (fun i => (mem_gateNumbers hs hsm).trans (by omega)) hv hx
  rw [prod_map_gateProj, prod_map_gateProj, hsCLM_vecE, hsCLM_vecE, norm_sq_vecE, norm_sq_vecE,
    ← hsRe_intervalSandwich_eq] at h
  exact h

/-- **The two layers of an interval for every `q` with a good negative moment.** Let `e` be an orthonormal basis of the
traceless matrices of one site, and let the functions `ξ_ω(g) = ∑ a, (tr (ω g (e_a ⊗ 1) g†))² / q` of a random gate have
`E ξ^(-1/512) ≤ lam^(-1/512)` with `lam > q^(-3)`, and bounded moments `E ξ^(-1/4)`. -/
theorem exists_intervalDecay_of_siteMoments {q : ℕ} (hq : 2 ≤ q) {W : Type} [Fintype W] [DecidableEq W]
    {e : W → Matrix (Fin q) (Fin q) ℂ} (he : IsTracelessBasis e) {lam M₄ : ℝ}
    (hmom : SiteMoments (fun a => siteEmb (Fin q) (e a)) lam M₄) (hlam : ((q : ℝ) ^ 3)⁻¹ < lam) :
    ∃ C a b : ℝ, 1 ≤ C ∧ 0 < a ∧ a < b ∧ b ≤ 1 ∧ IntervalDecay q C a b := by
  have : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  set mu : ℝ := min lam ((q : ℝ) ^ 2)⁻¹ with hmu
  have hmu3 : ((q : ℝ) ^ 3)⁻¹ < mu :=
    lt_min hlam ((inv_lt_inv₀ (by positivity) (by positivity)).2 (pow_lt_pow_right₀ hq1 (by norm_num)))
  have hmu0 : 0 < mu := lt_trans (by positivity) hmu3
  have hmom' : SiteMoments (fun a => siteEmb (Fin q) (e a)) mu M₄ := fun ω h1 h2 h3 => by
    refine ⟨(hmom ω h1 h2 h3).1.trans ?_, (hmom ω h1 h2 h3).2⟩
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_left _ _)) (by norm_num)
  have h1 : mu * (q : ℝ) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right lam ((q : ℝ) ^ 2)⁻¹) (sq_nonneg (q : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have h2 : (q : ℝ)⁻¹ < mu * (q : ℝ) ^ 2 := by
    have h := mul_lt_mul_of_pos_right hmu3 (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)
    have e1 : ((q : ℝ) ^ 3)⁻¹ * (q : ℝ) ^ 2 = (q : ℝ)⁻¹ := by field_simp
    rwa [e1] at h
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between h2
  have hκ0 : 0 < κ := (inv_pos.2 hq0).trans hκ1
  have h3 : mu * (Fintype.card (Fin q) : ℝ) ^ 2 ≤ 1 := by rwa [Fintype.card_fin]
  have h4 : κ < mu * (Fintype.card (Fin q) : ℝ) ^ 2 := by rwa [Fintype.card_fin]
  obtain ⟨L, hL⟩ : ∃ L, L = Rqc.gateRootConst (siteGateConst (Fin q) (Fin q) (Fintype.card W) M₄ hmu0 h3) κ
    (Fintype.card (Fin q × Fin q) * Fintype.card (Fin q × Fin q) - 1) 8 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := hL.symm ▸ Rqc.one_le_gateRootConst _ _ _ _
  have hb : GateAverageBound q κ L 0 1 := fun {α H} _ _ _ _ _ _ _ P =>
    P.integral_conj_le_site he hmom' hmu0 h3 hκ0 h4 hL.ge
  refine intervalDecay_of_gateAverageBound hq (p := 0) (p' := 1) le_rfl (zero_add 1) ?_ (hκ2.trans_le h1) hL1 hb
  rwa [sub_zero, Real.rpow_neg_one]

/-- **The two layers of an interval of qubits** (Li, Proposition 30). -/
theorem exists_intervalDecay : ∃ C a b : ℝ, 1 ≤ C ∧ 0 < a ∧ a < b ∧ b ≤ 1 ∧ IntervalDecay 2 C a b := by
  obtain ⟨κ, L, hκ, hκ1, hL, hb⟩ := LieAction.exists_integral_conj_le
  refine intervalDecay_of_gateAverageBound le_rfl (p := 1 / 9) (p' := 8 / 9) (by norm_num) (by norm_num) ?_ hκ1 hL hb
  rw [Nat.cast_ofNat, show (-(8 / 9 - 1 / 9) : ℝ) = -(7 / 9) by norm_num]
  exact hκ

end StrongKDesign

end
