import StrongKDesign.SweepSharp.ColourSites

/-!
# Simultaneous Bell bounds by colouring the sites

PDF Lemma 5.1. `ρ` is a harmonic state of the sector `(r + 1, r' + 1)` (killed by every global pair projector), with any
finite reference, and each two-copy marginal is close to the marginal of a harmonic Haar state
(`PairMarg`). Then there is a harmonic state `σ` close to `ρ` whose local pair weights are small on *all* regions and
for *all* pairs at once. Only the marginals of `ρ` are used; nothing about the architecture that produced it.

Proof: give each site `x` an independent uniform colour `c x ∈ Fin d`, `d ≥ max (r + 1) (r' + 1)`, and give the pair
`(i, j)` the sites with `c x = i + j mod d`. The single-site Bell tests of the chosen (pair, site) combinations commute.
Reject the bit strings of a pair that are more than twice as likely under `ρ` as under Haar, and the all-Bell string.
The resulting projection kills every global pair projector; average over colourings.

## Main results

* `PairMarg`, `EffClose`, `colourAlpha`;
* **`simultaneous_bell`**: `σ` harmonic, `|tr M ρ - tr M σ| ≤ √(4 (r+1)(r'+1) z)` for every effect `M`, and
  `tr(Ω_{ij,A} σ) ≤ max 4 z⁻¹ · α^{|A|}` with `α = 1 - (1 - q⁻²)/d`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.SweepColour

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' d : ℕ}

/-! ## Statements of the hypotheses -/

/-- The marginal on two copies of a harmonic Haar-invariant state: `(1 - Ω) / (D² - 1)`, `D = q^n`. -/
def tauPair (n q : ℕ) : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ :=
  ((Fintype.card (Reg n q) : ℂ) ^ 2 - 1)⁻¹ •
    (1 - (Fintype.card (Reg n q) : ℂ)⁻¹ • Rqc.eprOp (Reg n q))

/-- Every pair `(forward i, conjugate j)` of `ρ` has marginal within half trace norm `z` of `tauPair`. -/
def PairMarg {α : Type} [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ) (z : ℝ) : Prop :=
  ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)) (M : Matrix (Reg n q × Reg n q) (Reg n q × Reg n q) ℂ), M.PosSemidef →
    (1 - M).PosSemidef → (pairLift α i j M * ρ).trace.re ≤ (M * tauPair n q).trace.re + z

/-- Every effect has probabilities in `ρ` and `σ` that differ by at most `β` (half trace norm). -/
def EffClose {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ σ : Matrix κ κ ℂ) (β : ℝ) : Prop :=
  ∀ M : Matrix κ κ ℂ, M.PosSemidef → (1 - M).PosSemidef → |(M * ρ).trace.re - (M * σ).trace.re| ≤ β

/-- `α = 1 - (1 - q⁻²) / d`. -/
def colourAlpha (q d : ℕ) : ℝ := 1 - (1 - ((q : ℝ) ^ 2)⁻¹) / d

theorem colourAlpha_le_one (hq : 1 ≤ q) : colourAlpha q d ≤ 1 := by
  have h1 : ((q : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq))
  have : 0 ≤ (1 - ((q : ℝ) ^ 2)⁻¹) / d := div_nonneg (by linarith) (Nat.cast_nonneg d)
  unfold colourAlpha
  linarith

theorem inv_sq_le_colourAlpha (hq : 1 ≤ q) (hd : 1 ≤ d) : ((q : ℝ) ^ 2)⁻¹ ≤ colourAlpha q d := by
  have h1 : ((q : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq))
  have : (1 - ((q : ℝ) ^ 2)⁻¹) / d ≤ 1 - ((q : ℝ) ^ 2)⁻¹ := div_le_self (by linarith) (by exact_mod_cast hd)
  unfold colourAlpha
  linarith

theorem colourAlpha_pos (hq : 1 ≤ q) (hd : 1 ≤ d) : 0 < colourAlpha q d :=
  lt_of_lt_of_le (inv_pos.2 (pow_pos (by exact_mod_cast hq) 2)) (inv_sq_le_colourAlpha hq hd)

/-! ## The two-copy Haar marginal -/

theorem two_le_card_reg (hq : 2 ≤ q) (hn : 1 ≤ n) : 2 ≤ Fintype.card (Reg n q) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc 2 ≤ q := hq
    _ ≤ q ^ n := Nat.le_self_pow (by omega) q

theorem re_trace_regionEpr_tauPair_le (hq : 2 ≤ q) (hn : 1 ≤ n) (F : Finset (Fin n)) :
    (regionEpr (q := q) F * tauPair n q).trace.re ≤ (((q : ℝ) ^ 2)⁻¹) ^ F.card := by
  have hq1 : 1 ≤ q := by omega
  have hD := two_le_card_reg hq hn
  have hcard : Fintype.card (Reg n q) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hF : F.card ≤ n := by simpa using Finset.card_le_univ F
  rw [tauPair, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, trace_smul, trace_sub, trace_regionEpr hq1,
    trace_regionEpr_mul_eprOp hq1, hcard]
  set a : ℝ := ((q : ℝ) ^ (n - F.card)) ^ 2 with ha
  set b : ℝ := ((q : ℝ) ^ n) ^ 2 with hb
  have e : ((((q ^ n : ℕ) : ℂ) ^ 2 - 1)⁻¹ • ((((q : ℂ) ^ (n - F.card)) ^ 2) - 1)) =
      (((b - 1)⁻¹ * (a - 1) : ℝ) : ℂ) := by
    rw [ha, hb, smul_eq_mul]
    push_cast
    rfl
  rw [e, Complex.ofReal_re]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqn : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast (hcard ▸ hD)
  have hb1 : 1 < b := by rw [hb]; nlinarith only [hqn]
  have hab : a = b * (((q : ℝ) ^ 2)⁻¹) ^ F.card := by
    have h1 : (q : ℝ) ^ n = (q : ℝ) ^ (n - F.card) * (q : ℝ) ^ F.card := by
      rw [← pow_add, Nat.sub_add_cancel hF]
    rw [ha, hb, h1, inv_pow, ← pow_mul (q : ℝ) 2, mul_comm 2, pow_mul (q : ℝ) F.card, mul_pow]
    field_simp
  have hu1 : (((q : ℝ) ^ 2)⁻¹) ^ F.card ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hq1)))
  rw [inv_mul_le_iff₀ (by linarith), hab]
  nlinarith only [hu1]

theorem posSemidef_tauPair (hq : 2 ≤ q) (hn : 1 ≤ n) : (tauPair n q).PosSemidef := by
  have hD := two_le_card_reg hq hn
  have hΩ : IsProj (regionEpr (q := q) (Finset.univ : Finset (Fin n))) :=
    ⟨conjTranspose_regionEpr _, regionEpr_mul_self (by omega) _⟩
  rw [tauPair, ← regionEpr_univ]
  refine hΩ.one_sub.posSemidef.smul ?_
  have h2 : (2 : ℝ) ≤ Fintype.card (Reg n q) := by exact_mod_cast hD
  have h4 : (0 : ℝ) ≤ ((Fintype.card (Reg n q) : ℝ) ^ 2 - 1)⁻¹ := inv_nonneg.2 (by nlinarith only [h2])
  have h5 := Complex.zero_le_real.2 h4
  push_cast at h5
  exact h5

/-! ## The acceptance projection of one colouring -/

section Colouring

variable {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- The sites of the pair `(i, j)`: those of colour `i + j mod d`. -/
def colourSet (c : Fin n → Fin d) (i : Fin (r + 1)) (j : Fin (r' + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun x => (c x).val = (i.val + j.val) % d

theorem pair_ne_of_colour (hr : r + 1 ≤ d) (hr' : r' + 1 ≤ d) {i i' : Fin (r + 1)} {j j' : Fin (r' + 1)}
    (h : (i.val + j.val) % d = (i'.val + j'.val) % d) (hne : (i, j) ≠ (i', j')) : i ≠ i' ∧ j ≠ j' := by
  have key : ∀ a b c : ℕ, b < d → c < d → (a + b) % d = (a + c) % d → b = c := by
    intro a b c hb hc h
    have := Nat.ModEq.add_left_cancel' a h
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] at this
  constructor
  · rintro rfl
    exact hne (Prod.ext rfl (Fin.ext (key i.val j.val j'.val (by omega) (by omega) h)))
  · rintro rfl
    rw [Nat.add_comm i.val, Nat.add_comm i'.val] at h
    exact hne (Prod.ext (Fin.ext (key j.val i.val i'.val (by omega) (by omega) h)) rfl)

omit [Fintype α] in
/-- Shrinking the region increases the weight of a pair projector. -/
theorem re_trace_latPair_mono [Fintype α] (hq : 1 ≤ q) (A S : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1))
    {σ : LatW} (hσ : σ.PosSemidef) :
    (latPair α A i j * σ).trace.re ≤ (latPair α (A ∩ S) i j * σ).trace.re := by
  have hd : Disjoint (A ∩ S) (A \ S) := Finset.disjoint_of_subset_left Finset.inter_subset_right Finset.disjoint_sdiff
  have e12 : latPair (q := q) α (A ∩ S) i j * latPair α (A \ S) i j = latPair α A i j := by
    rw [latPair_mul_of_disjoint hq hd, Finset.union_comm, Finset.sdiff_union_inter]
  have e21 : latPair (q := q) α (A \ S) i j * latPair α (A ∩ S) i j = latPair α A i j := by
    rw [latPair_mul_of_disjoint hq hd.symm, Finset.sdiff_union_inter]
  have p1 : IsProj (latPair (q := q) α (A ∩ S) i j) := ⟨conjTranspose_latPair α _ i j, latPair_mul_self α hq _ i j⟩
  have p2 : IsProj (latPair (q := q) α (A \ S) i j) := ⟨conjTranspose_latPair α _ i j, latPair_mul_self α hq _ i j⟩
  have hc : latPair (q := q) α (A ∩ S) i j * (1 - latPair α (A \ S) i j) =
      (1 - latPair α (A \ S) i j) * latPair α (A ∩ S) i j := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, e12, e21]
  have h := Rqc.re_trace_mul_nonneg (p1.mul p2.one_sub hc).posSemidef hσ
  rw [Matrix.mul_sub, Matrix.mul_one, e12, Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  linarith

open scoped IsMulCommutative in
/-- **The acceptance projection of one colouring.** -/
theorem exists_colour_proj (hq : 2 ≤ q) (hn : 1 ≤ n) (hr : r + 1 ≤ d) (hr' : r' + 1 ≤ d) {z : ℝ}
    {ρ : LatW} (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α)) (hm : PairMarg ρ z)
    (c : Fin n → Fin d) :
    ∃ P : LatW, IsProj P ∧ (∀ i j, globalPair α i j * P = 0) ∧
      ((1 - P) * ρ).trace.re ≤ ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
        (2 * z + 2 * (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card) ∧
      ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (latPair α A i j * (P * ρ * P)).trace.re ≤ 2 * (((q : ℝ) ^ 2)⁻¹) ^ (A ∩ colourSet c i j).card := by
  have hq1 : 1 ≤ q := by omega
  -- the reference is nonempty
  have hne : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)), Nonempty (PReg n q r r' × α) := by
    intro i j
    rcases isEmpty_or_nonempty (PReg n q (r + 1) (r' + 1) × α) with h | h
    · have := hρ.2
      simp [Matrix.trace] at this
    · obtain ⟨w⟩ := h
      exact ⟨(pairSplit α i j w).2⟩
  -- the commutative algebra of the chosen single-site tests
  let K := Σ p : Fin (r + 1) × Fin (r' + 1), {x // x ∈ colourSet c p.1 p.2}
  let g : K → LatW := fun k => latPair α {k.2.1} k.1.1 k.1.2
  have hcomm : (Set.range g).Pairwise Commute := by
    rintro _ ⟨⟨⟨i, j⟩, x, hx⟩, rfl⟩ _ ⟨⟨⟨i', j'⟩, x', hx'⟩, rfl⟩ hne
    have h : x ≠ x' ∨ (i ≠ i' ∧ j ≠ j') := by
      by_cases hxx : x = x'
      · subst hxx
        refine Or.inr (pair_ne_of_colour hr hr' ?_ ?_)
        · simp only [colourSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
          exact hx.symm.trans hx'
        · intro h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact hne rfl
      · exact Or.inl hxx
    exact latPair_single_comm (α := α) hq1 h
  have : IsMulCommutative (Algebra.adjoin ℂ (Set.range g)) := Algebra.isMulCommutative_adjoin ℂ hcomm
  let T := Algebra.adjoin ℂ (Set.range g)
  let v : T →ₐ[ℂ] LatW := T.val
  let X : Fin (r + 1) × Fin (r' + 1) → Type := fun k => {x // x ∈ colourSet c k.1 k.2}
  let y : ∀ k : Fin (r + 1) × Fin (r' + 1), X k → T := fun k x =>
    ⟨g ⟨k, x⟩, Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have vy : ∀ k x, v (y k x) = latPair α {x.1} k.1 k.2 := fun _ _ => rfl
  have yidem : ∀ k x, y k x * y k x = y k x := fun k x =>
    Subtype.ext (latPair_mul_self α hq1 {x.1} k.1 k.2)
  have yherm : ∀ k x, (v (y k x))ᴴ = v (y k x) := fun k x => conjTranspose_latPair α {x.1} k.1 k.2
  -- the atoms live on the two copies
  have alift : ∀ (k : Fin (r + 1) × Fin (r' + 1)) (t : X k → Bool),
      ∃ M, pairLift α k.1 k.2 M = v (atom (y k) t) := by
    intro k t
    refine Finset.prod_induction _ (fun a : T => ∃ M, pairLift α k.1 k.2 M = v a) ?_ ?_ ?_
    · rintro a b ⟨M, hM⟩ ⟨N, hN⟩
      exact ⟨M * N, by rw [pairLift_mul, hM, hN, map_mul]⟩
    · exact ⟨1, by rw [pairLift_one, map_one]⟩
    · intro x _
      split_ifs
      · exact ⟨regionEpr {x.1}, (vy k x).symm⟩
      · exact ⟨1 - regionEpr {x.1}, by rw [pairLift_sub, pairLift_one, map_sub, map_one, vy]; rfl⟩
  choose M hM using alift
  have Msum : ∀ (k : Fin (r + 1) × Fin (r' + 1)) (s : Finset (X k → Bool)), IsProj (∑ t ∈ s, M k t) := by
    intro k s
    have := hne k.1 k.2
    refine isProj_of_pairLift α k.1 k.2 ?_
    have e : pairLift α k.1 k.2 (∑ t ∈ s, M k t) = v (∑ t ∈ s, atom (y k) t) := by
      rw [pairLift_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ => hM k t
    rw [e]
    have hp : ∀ t : X k → Bool, IsProj (v (atom (y k) t)) := by
      intro t
      refine Finset.prod_induction _ (fun a : T => IsProj (v a)) (fun a b ha hb => ?_) ?_ fun x _ => ?_
      · rw [map_mul]
        exact ha.mul hb (by rw [← map_mul, ← map_mul, mul_comm a b])
      · rw [map_one]; exact isProj_one
      · have h : IsProj (v (y k x)) := ⟨yherm k x, by rw [← map_mul, yidem]⟩
        split_ifs
        · exact h
        · rw [map_sub, map_one]; exact h.one_sub
    refine ⟨?_, by rw [← map_mul, sum_atom_idem (yidem k)]⟩
    rw [map_sum, conjTranspose_sum]
    exact Finset.sum_congr rfl fun t _ => (hp t).1
  -- region projectors as products of the tests
  have hlat : ∀ (k : Fin (r + 1) × Fin (r' + 1)) (F : Finset (X k)),
      v (∏ x ∈ F, y k x) = latPair α (F.image Subtype.val) k.1 k.2 := by
    intro k F
    induction F using Finset.induction with
    | empty => rw [Finset.prod_empty, map_one, Finset.image_empty, latPair_empty hq1]
    | insert x F hx ih =>
      rw [Finset.prod_insert hx, map_mul, ih, vy, Finset.image_insert, latPair_mul_of_disjoint hq1,
        ← Finset.insert_eq]
      rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨x', hx', e⟩
      exact hx (Subtype.ext e ▸ hx')
  set w : ∀ k : Fin (r + 1) × Fin (r' + 1), (X k → Bool) → ℝ := fun k t => (M k t * tauPair n q).trace.re with hw
  have w0 : ∀ k t, 0 ≤ w k t := by
    intro k t
    have h := Msum k {t}
    rw [Finset.sum_singleton] at h
    exact Rqc.re_trace_mul_nonneg h.posSemidef (posSemidef_tauPair hq hn)
  have wsum : ∀ k (s : Finset (X k → Bool)),
      ((∑ t ∈ s, M k t) * tauPair n q).trace.re = ∑ t ∈ s, w k t := fun k s => by
    rw [Matrix.sum_mul, trace_sum, Complex.re_sum]
  have h1 : ∀ k (s : Finset (X k → Bool)),
      ∑ t ∈ s, (v (atom (y k) t) * ρ).trace.re ≤ ∑ t ∈ s, w k t + z := by
    intro k s
    have h := hm k.1 k.2 (∑ t ∈ s, M k t) (Msum k s).posSemidef (Msum k s).one_sub.posSemidef
    rw [pairLift_sum, wsum, Matrix.sum_mul, trace_sum, Complex.re_sum] at h
    simp_rw [hM] at h
    exact h
  have h2 : ∀ k (F : Finset (X k)),
      ∑ t ∈ Finset.univ.filter (fun t : X k → Bool => ∀ x ∈ F, t x = true), w k t ≤
        (((q : ℝ) ^ 2)⁻¹) ^ F.card := by
    intro k F
    have := hne k.1 k.2
    have e : ∑ t ∈ Finset.univ.filter (fun t : X k → Bool => ∀ x ∈ F, t x = true), M k t =
        regionEpr (F.image Subtype.val) := by
      refine pairLift_injective α k.1 k.2 ?_
      rw [pairLift_sum, Finset.sum_congr rfl (fun t _ => hM k t), ← map_sum, sum_atom_filter (yidem k), hlat]
      rfl
    rw [← wsum, e]
    refine (re_trace_regionEpr_tauPair_le hq hn _).trans (le_of_eq ?_)
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
  obtain ⟨P, PP, hkill, hmass, hcap⟩ := exists_reject_proj v y yidem yherm hρ.1 w w0
    (inv_nonneg.2 (sq_nonneg (q : ℝ))) h1 h2
  refine ⟨v P, PP, fun i j => ?_, ?_, fun A i j => ?_⟩
  · -- every global pair projector is killed
    have hsplit : globalPair (n := n) (q := q) α i j =
        latPair α (Finset.univ \ colourSet c i j) i j * latPair α (colourSet c i j) i j := by
      rw [latPair_mul_of_disjoint hq1 Finset.sdiff_disjoint, Finset.sdiff_union_of_subset (Finset.subset_univ _),
        latPair_univ]
    have himg : (Finset.univ : Finset (X (i, j))).image Subtype.val = colourSet c i j := by
      rw [Finset.univ_eq_attach, Finset.attach_image_val]
    have h := hlat (i, j) Finset.univ
    rw [himg] at h
    rw [hsplit, Matrix.mul_assoc, ← h, ← map_mul, hkill (i, j), map_zero, Matrix.mul_zero]
  · refine hmass.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : Fintype.card (X (i, j)) = (colourSet c i j).card := Fintype.card_coe _
    rw [e]
  · set F : Finset (X (i, j)) := Finset.univ.filter (fun x => x.1 ∈ A) with hF
    have himg : F.image Subtype.val = A ∩ colourSet c i j := by
      ext x
      simp only [hF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨x', h, rfl⟩
        exact ⟨h, x'.2⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨x, h'⟩, h, rfl⟩
    have vG : v (∏ x ∈ F, y (i, j) x) = latPair α (A ∩ colourSet c i j) i j := by rw [hlat, himg]
    have hcard : (A ∩ colourSet c i j).card = F.card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hPPρ : (v P * ρ * v P).PosSemidef := by
      have h := hρ.1.mul_mul_conjTranspose_same (v P)
      rwa [PP.1] at h
    have h := hcap (i, j) F
    rw [vG, ← hcard] at h
    exact (re_trace_latPair_mono hq1 A (colourSet c i j) i j hPPρ).trans h

end Colouring

/-! ## Averaging over the colourings -/

theorem sum_colour_pow (hd : 1 ≤ d) (A : Finset (Fin n)) (m : Fin d) (u : ℝ) :
    ∑ c : Fin n → Fin d, u ^ (A.filter fun x => c x = m).card =
      (d : ℝ) ^ n * (1 - (1 - u) / d) ^ A.card := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have e : ∀ c : Fin n → Fin d, u ^ (A.filter fun x => c x = m).card =
      ∏ x, if x ∈ A then (if c x = m then u else 1) else 1 := by
    intro c
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [e]
  rw [← Fintype.prod_sum (fun (x : Fin n) (t : Fin d) => if x ∈ A then (if t = m then u else (1 : ℝ)) else 1)]
  have h : ∀ x : Fin n, (∑ t : Fin d, if x ∈ A then (if t = m then u else (1 : ℝ)) else 1) =
      (d : ℝ) * (if x ∈ A then (1 - (1 - u) / d) else 1) := by
    intro x
    split_ifs
    · have : ∀ t : Fin d, (if t = m then u else (1 : ℝ)) = 1 + if t = m then u - 1 else 0 := fun t => by
        split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ m)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    · simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const]

theorem sum_colourSet_pow (hd : 1 ≤ d) (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (A ∩ colourSet c i j).card =
      (d : ℝ) ^ n * colourAlpha q d ^ A.card := by
  have e : ∀ c : Fin n → Fin d, A ∩ colourSet c i j =
      A.filter fun x => c x = ⟨(i.val + j.val) % d, Nat.mod_lt _ (by omega)⟩ := by
    intro c
    ext x
    simp [colourSet, Fin.ext_iff]
  simp_rw [e]
  exact sum_colour_pow hd A _ _

/-! ## The lemma -/

section Main

variable {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- A matrix killed by every global pair projector is killed by the paired-sector projection. -/
theorem pairProj_mul_eq_zero {X : LatW} (h : ∀ i j, globalPair (n := n) (q := q) α i j * X = 0) :
    pairProj (n := n) (q := q) r r' α * X = 0 := by
  have hAA : (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ : LatW) =
      ∑ i, ∑ j, globalPair α i j := by
    have h1 : (eprIso (n := n) (q := q) r r' α * (eprIso (n := n) (q := q) r r' α)ᴴ : LatW) =
        (∑ i, ∑ j, (eprIns (n := n) (q := q) i j * (eprIns (n := n) (q := q) i j)ᴴ :
          Matrix (PReg n q (r + 1) (r' + 1)) (PReg n q (r + 1) (r' + 1)) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) :=
      eprIso_mul_conjTranspose r r' α
    rw [h1]
    simp_rw [sum_kronecker_right, globalPair_eq]
  have h0 : (eprIso (n := n) (q := q) r r' α)ᴴ * X = 0 := by
    refine conjTranspose_mul_self_eq_zero.1 ?_
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (eprIso (n := n) (q := q) r r' α), hAA]
    simp [Matrix.sum_mul, h]
  have hp : pairProj (n := n) (q := q) r r' α =
      (eprIso (n := n) (q := q) r r' α * ((eprIso (n := n) (q := q) r r' α)ᴴ *
        Rqc.gramInvSqrt (eprIso (n := n) (q := q) r r' α) *
        Rqc.gramInvSqrt (eprIso (n := n) (q := q) r r' α)))ᴴ := by
    rw [← Rqc.rangeProj_eq_mul]
    exact (conjTranspose_pairProj α).symm
  rw [hp, conjTranspose_mul, Matrix.mul_assoc, h0, Matrix.mul_zero]

/-- **PDF Lemma 5.1, simultaneous Bell bounds.** `ρ` a harmonic state of the sector `(r + 1, r' + 1)` with any finite
reference, `d ≥ r + 1, r' + 1`, and every two-copy marginal within `z` of the harmonic Haar marginal,
`8 (r+1)(r'+1) z ≤ 1`. Then there is a harmonic state `σ`, within half trace norm `√(4 (r+1)(r'+1) z)` of `ρ`, with
`tr(Ω_{ij,A} σ) ≤ max 4 z⁻¹ · α^{|A|}` for all pairs and all regions, `α = 1 - (1 - q⁻²)/d`. -/
theorem simultaneous_bell (hq : 2 ≤ q) (hn : 1 ≤ n) (hr : r + 1 ≤ d) (hr' : r' + 1 ≤ d) {z : ℝ} (hz : 0 < z)
    (hz1 : 8 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * z ≤ 1) {ρ : LatW}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) (hm : PairMarg ρ z) :
    ∃ σ : LatW, σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) ∧
      (1 - pairProj (n := n) (q := q) r r' α) * σ = σ ∧
      EffClose ρ σ (Real.sqrt (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * z)) ∧
      ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
        (latPair α A i j * σ).trace.re ≤ max 4 z⁻¹ * colourAlpha q d ^ A.card := by
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by omega
  have hα0 := colourAlpha_pos hq1 hd1
  have hα1 := colourAlpha_le_one (d := d) hq1
  have hpr : (0 : ℝ) < ((r : ℝ) + 1) * ((r' : ℝ) + 1) := by positivity
  by_cases hcase : z < colourAlpha q d ^ n
  · -- few sites: `ρ` itself
    refine ⟨ρ, hρ, hQ, fun M _ _ => by simp, fun A i j => ?_⟩
    have h1 : (latPair α A i j * ρ).trace.re ≤ 1 := by
      have h := Rqc.re_trace_mul_nonneg (posSemidef_one_sub_latPair α hq1 A i j) hρ.1
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ.2] at h
      linarith
    have hA : A.card ≤ n := by simpa using Finset.card_le_univ A
    have h2 : z ≤ colourAlpha q d ^ A.card := hcase.le.trans (pow_le_pow_of_le_one hα0.le hα1 hA)
    have h3 : 1 ≤ z⁻¹ * colourAlpha q d ^ A.card := by
      rw [le_inv_mul_iff₀ hz, mul_one]; exact h2
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · push Not at hcase
    have : Nonempty (Fin n → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
    choose P hP hkill hmass hcap using fun c : Fin n → Fin d =>
      exists_colour_proj hq hn hr hr' hρ hm c
    set N : ℝ := (Fintype.card (Fin n → Fin d) : ℝ) with hN
    have hNd : N = (d : ℝ) ^ n := by rw [hN, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    have hN0 : 0 < N := by rw [hNd]; exact pow_pos (by exact_mod_cast (by omega : 0 < d)) n
    set s : ℝ := N⁻¹ * ∑ c, (P c * ρ).trace.re with hs
    have havg : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
        N⁻¹ * ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (A ∩ colourSet c i j).card = colourAlpha q d ^ A.card := by
      intro A i j
      rw [sum_colourSet_pow hd1, ← hNd, inv_mul_cancel_left₀ hN0.ne']
    have havgU : ∀ (i : Fin (r + 1)) (j : Fin (r' + 1)),
        N⁻¹ * ∑ c : Fin n → Fin d, (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card = colourAlpha q d ^ n := by
      intro i j
      have h := havg Finset.univ i j
      simpa using h
    have h1s : 1 - s ≤ 4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * z := by
      have e1 : 1 - s = N⁻¹ * ∑ c, ((1 - P c) * ρ).trace.re := by
        have : ∀ c, ((1 - P c) * ρ).trace.re = 1 - (P c * ρ).trace.re := fun c => by
          rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hρ.2]
        simp_rw [this]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hN, mul_sub,
          inv_mul_cancel₀ hN0.ne']
      rw [e1]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hmass c) (inv_nonneg.2 hN0.le)).trans ?_
      have e2 : N⁻¹ * ∑ c : Fin n → Fin d, ∑ i : Fin (r + 1), ∑ j : Fin (r' + 1),
          (2 * z + 2 * (((q : ℝ) ^ 2)⁻¹) ^ (colourSet c i j).card) =
          ∑ _i : Fin (r + 1), ∑ _j : Fin (r' + 1), (2 * z + 2 * colourAlpha q d ^ n) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ← Finset.mul_sum,
          mul_add, inv_mul_cancel_left₀ hN0.ne', ← havgU i j]
        ring
      rw [e2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h := mul_le_mul_of_nonneg_left hcase hpr.le
      linarith
    have hs2 : 1 / 2 ≤ s := by linarith
    have hs0 : 0 < s := by linarith
    set Φ : LatW := N⁻¹ • ∑ c, P c * ρ * P c with hΦ
    set σ : LatW := s⁻¹ • Φ with hσ
    have htrP : ∀ c, (P c * ρ * P c).trace = (P c * ρ).trace := fun c => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (hP c).2]
    have hpsdc : ∀ c, (P c * ρ * P c).PosSemidef := fun c => by
      have h := hρ.1.mul_mul_conjTranspose_same (P c)
      rwa [(hP c).1] at h
    have htrσ : σ.trace.re = 1 := by
      rw [hσ, hΦ, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, trace_sum, Complex.re_sum,
        smul_eq_mul, smul_eq_mul]
      simp_rw [htrP]
      rw [← hs, inv_mul_cancel₀ hs0.ne']
    have hσpsd : σ.PosSemidef :=
      ((Matrix.posSemidef_sum _ fun c _ => hpsdc c).smul (inv_nonneg.2 hN0.le)).smul (inv_nonneg.2 hs0.le)
    have hkillσ : ∀ i j, globalPair α i j * σ = 0 := by
      intro i j
      have : globalPair α i j * ∑ c, P c * ρ * P c = 0 := by
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hkill, Matrix.zero_mul, Matrix.zero_mul]
      rw [hσ, hΦ, Matrix.mul_smul, Matrix.mul_smul, this, smul_zero, smul_zero]
    refine ⟨σ, ⟨hσpsd, htrσ⟩, ?_, ?_, fun A i j => ?_⟩
    · rw [Matrix.sub_mul, Matrix.one_mul, pairProj_mul_eq_zero hkillσ, sub_zero]
    · intro M hM hM1
      have h := gentle_average hP hρ.1 hρ.2 hM hM1 hs0 (by rw [← hN])
      rw [← hN] at h
      exact h.trans (Real.sqrt_le_sqrt h1s)
    · have e : (latPair α A i j * σ).trace.re =
          s⁻¹ * (N⁻¹ * ∑ c, (latPair α A i j * (P c * ρ * P c)).trace.re) := by
        rw [hσ, hΦ, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, Complex.smul_re, Complex.smul_re,
          Matrix.mul_sum, trace_sum, Complex.re_sum, smul_eq_mul, smul_eq_mul]
      have h2 : N⁻¹ * ∑ c, (latPair α A i j * (P c * ρ * P c)).trace.re ≤ 2 * colourAlpha q d ^ A.card := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcap c A i j)
          (inv_nonneg.2 hN0.le)).trans (le_of_eq ?_)
        rw [← Finset.mul_sum, ← havg A i j]
        ring
      have hs' : s⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs0 two_pos]; linarith
      have hA0 : 0 ≤ colourAlpha q d ^ A.card := pow_nonneg hα0.le _
      rw [e]
      calc _ ≤ s⁻¹ * (2 * colourAlpha q d ^ A.card) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hs0.le)
        _ ≤ 2 * (2 * colourAlpha q d ^ A.card) := mul_le_mul_of_nonneg_right hs' (by positivity)
        _ = 4 * colourAlpha q d ^ A.card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hA0

end Main

end StrongKDesign.SweepColour

end
