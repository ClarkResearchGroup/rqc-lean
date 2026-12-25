import Misc.RqcLean.Entropy.FamilyPinch
import Misc.RqcLean.Entropy.Transport
import Misc.Designs.StrongKDesign.Graph.Cells.Defs
import Designs.KCopies.Pairs.IndependentPairs
import Misc.Designs.StrongKDesign.Witness.K1

/-!
# The transport of a cell

For the single-log strong `k`-design theorem on expander graphs. Fix an order `v`, a cell size `m ≥ 2` with
`n % m ≤ n / m` and a sector `(r + 1, r' + 1)`. For the cell `i` (sites `B_i = cellSites v m i`, `m ≤ |B_i| ≤ m + 1`)
write `F_i = latIndepCE B_i`, `Q_i = latQ B_i` ("no pair on the cell"), `z_i = 1 − Q_i` and `T_i = F_i(Q_i)`. The
transport of the cell is `Φ_i(Y) = z_i T_i⁻¹ F_i(Y)` (`Rqc.pairTransport`): it moves the part of a block in which the
cell is pair-free to the part in which the cell is paired. Pattern projectors `P_s = patProj cellQ s`
(`s i = true` iff the cell `i` is pair-free).

## Main definitions

* `cellTransport v m i`: the transport `Φ_i` of the cell `i`.

## Main results

* **`transportData_cell`**: `(F_i, Q_i)` satisfy `Rqc.TransportData` with `x = 2 P_r / q^{2m}` and
  `t = q^{−2(m+1)}` (`P_r = (r + 1)(r' + 1)`), for `2(r + r' + 2) ≤ q^m`. So all the transport estimates of
  `Misc/RqcLean/Entropy/Transport.lean` apply to `Φ_i` (positivity, trace, `qjs` and `drelU` contraction by `x/(1 − x)`).
* **`cellTransport_comm`**: the transports of two different cells commute.
* **`cellTransport_patProj`**: `Φ_i` maps the block `s[i ↦ true]` into the block `s`:
  `P_s Φ_i(P_{s'} X P_{s'}) P_s = Φ_i(P_{s'} X P_{s'})`, `s' = s[i ↦ true]`, `s i = false`
  (general form `cellTransport_patProj_of_mem`).
* **`cellTransport_mul_fixed_leaf`**: for `B_i ⊆ L` and `a` fixed by `F_L`, `Φ_i(P_{s[i ↦ true]} a) = P_s a`.

Auxiliary: `patProj_mul_of_forall`, `mul_patProj_of_forall` (a pattern projector absorbs what each of its factors
absorbs), `isProjFamily_update_zero`, `projSel_mul_patProj_update` (the pattern projector with the factor of block `i`
replaced: `projSel (Q i) t · R = patProj Q (s[i ↦ t])`, `R = patProj (Q[i ↦ 0]) s`), the generic transport identities
`pairTransport_block`, `pairTransport_mul_mul_fixed`, and `exists_cellRest` (the product `R` of the factors of the
other cells: fixed by `F_i`, with `Q_i R = P_{s[i ↦ true]}` and `z_i R = P_s`).
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc Rqc.Weingarten

variable {n q : ℕ}

/-! ## Pattern projectors with one factor replaced -/

section PatternUpdate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pattern projector absorbs, on the left, every matrix that each of its factors absorbs. -/
theorem patProj_mul_of_forall : ∀ {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (s : Fin M → Bool) {A : Matrix ι ι ℂ},
    (∀ b, projSel (Q b) (s b) * A = A) → patProj Q s * A = A := by
  intro M
  induction M with
  | zero =>
    intro Q s A _
    rw [patProj_zero, Matrix.one_mul]
  | succ M ih =>
    intro Q s A hA
    rw [patProj_succ Q s, Matrix.mul_assoc, hA (Fin.last M)]
    exact ih (fun i => Q i.castSucc) (fun i => s i.castSucc) fun b => hA b.castSucc

/-- A pattern projector absorbs, on the right, every matrix that each of its factors absorbs. -/
theorem mul_patProj_of_forall : ∀ {M : ℕ} (Q : Fin M → Matrix ι ι ℂ) (s : Fin M → Bool) {A : Matrix ι ι ℂ},
    (∀ b, A * projSel (Q b) (s b) = A) → A * patProj Q s = A := by
  intro M
  induction M with
  | zero =>
    intro Q s A _
    rw [patProj_zero, Matrix.mul_one]
  | succ M ih =>
    intro Q s A hA
    rw [patProj_succ Q s, ← Matrix.mul_assoc,
      ih (fun i => Q i.castSucc) (fun i => s i.castSucc) fun b => hA b.castSucc]
    exact hA (Fin.last M)

/-- Replacing one member of a family of commuting projections by `0` gives such a family. -/
theorem isProjFamily_update_zero {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) (i : Fin M) :
    IsProjFamily (Function.update Q i 0) where
  herm b := by
    by_cases hb : b = i
    · rw [hb, Function.update_self, conjTranspose_zero]
    · rw [Function.update_of_ne hb, hQ.herm b]
  idem b := by
    by_cases hb : b = i
    · rw [hb, Function.update_self, Matrix.mul_zero]
    · rw [Function.update_of_ne hb, hQ.idem b]
  comm b c := by
    by_cases hb : b = i
    · rw [hb, Function.update_self]
      exact Commute.zero_left _
    · by_cases hc : c = i
      · rw [hc, Function.update_self]
        exact Commute.zero_right _
      · rw [Function.update_of_ne hb, Function.update_of_ne hc]
        exact hQ.comm b c

/-- **The factor of one block.** For `s i = false` and `R = patProj (Q[i ↦ 0]) s` (the product of the factors of the
other blocks), `projSel (Q i) t · R = patProj Q (s[i ↦ t])`. -/
theorem projSel_mul_patProj_update {M : ℕ} {Q : Fin M → Matrix ι ι ℂ} (hQ : IsProjFamily Q) {i : Fin M}
    {s : Fin M → Bool} (hs : s i = false) (t : Bool) :
    projSel (Q i) t * patProj (Function.update Q i 0) s = patProj Q (Function.update s i t) := by
  have hQ0 := isProjFamily_update_zero hQ i
  have hPb : ∀ b, Commute (projSel (Q b) (Function.update s i t b)) (patProj Q (Function.update s i t)) :=
    fun b => commute_patProj (fun c => commute_projSel_left (hQ.comm b c) _) _
  have hPabs : ∀ b, projSel (Q b) (Function.update s i t b) * patProj Q (Function.update s i t) =
      patProj Q (Function.update s i t) := fun b => hQ.projSel_mul_patProj b _
  have hRabs : ∀ b, projSel (Function.update Q i 0 b) (s b) * patProj (Function.update Q i 0) s =
      patProj (Function.update Q i 0) s := fun b => hQ0.projSel_mul_patProj b s
  have h1 : patProj Q (Function.update s i t) * (projSel (Q i) t * patProj (Function.update Q i 0) s) =
      projSel (Q i) t * patProj (Function.update Q i 0) s := by
    refine patProj_mul_of_forall Q _ fun b => ?_
    by_cases hb : b = i
    · rw [hb, Function.update_self, ← Matrix.mul_assoc, projSel_mul_self (hQ.idem i)]
    · have e2 := hRabs b
      rw [Function.update_of_ne hb] at e2
      have hc : Commute (projSel (Q b) (s b)) (projSel (Q i) t) :=
        commute_projSel (commute_projSel_left (hQ.comm b i) (s b)) t
      rw [Function.update_of_ne hb, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc, e2]
  have hPi : patProj Q (Function.update s i t) * projSel (Q i) t = patProj Q (Function.update s i t) := by
    have hc := hPb i
    have ha := hPabs i
    rw [Function.update_self] at hc ha
    rw [← hc.eq, ha]
  have hPR : patProj Q (Function.update s i t) * patProj (Function.update Q i 0) s =
      patProj Q (Function.update s i t) := by
    refine mul_patProj_of_forall _ _ fun b => ?_
    by_cases hb : b = i
    · rw [hb, Function.update_self, hs, projSel_false, sub_zero, Matrix.mul_one]
    · have hc := hPb b
      have ha := hPabs b
      rw [Function.update_of_ne hb] at hc ha
      rw [Function.update_of_ne hb, ← hc.eq, ha]
  calc projSel (Q i) t * patProj (Function.update Q i 0) s
      = patProj Q (Function.update s i t) * (projSel (Q i) t * patProj (Function.update Q i 0) s) := h1.symm
    _ = patProj Q (Function.update s i t) * patProj (Function.update Q i 0) s := by
        rw [← Matrix.mul_assoc, hPi]
    _ = patProj Q (Function.update s i t) := hPR

end PatternUpdate

/-! ## Two identities of the transport -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {Q : Matrix ι ι ℂ}
  {x t : ℝ}

omit [Fintype ι] in
/-- The upper form: `b • 1 − A ⪰ 0` from `a • 1 − A ⪰ 0` and `a ≤ b`. -/
theorem posSemidef_smul_one_sub_mono {A : Matrix ι ι ℂ} {a b : ℂ} (hab : 0 ≤ b - a)
    (h : (a • (1 : Matrix ι ι ℂ) - A).PosSemidef) : (b • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  have h2 : ((b - a) • (1 : Matrix ι ι ℂ)).PosSemidef := PosSemidef.one.smul hab
  convert h.add h2 using 1
  rw [sub_smul]
  abel

omit [Fintype ι] in
/-- The lower form: `A − a • 1 ⪰ 0` from `A − b • 1 ⪰ 0` and `a ≤ b`. -/
theorem posSemidef_sub_smul_one_mono {A : Matrix ι ι ℂ} {a b : ℂ} (hab : 0 ≤ b - a)
    (h : (A - b • (1 : Matrix ι ι ℂ)).PosSemidef) : (A - a • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have h2 : ((b - a) • (1 : Matrix ι ι ℂ)).PosSemidef := PosSemidef.one.smul hab
  convert h.add h2 using 1
  rw [sub_smul]
  abel

/-- **The transport maps a block into the block of `(1 − Q) R`.** For `R` a projection fixed by `E` and commuting
with `Q`, and `Y` with `R Y = Y = Y R`: `((1 − Q) R) Φ(Y) ((1 − Q) R) = Φ(Y)`. -/
theorem pairTransport_block (h : TransportData E Q x t) {R : Matrix ι ι ℂ} (hER : E R = R) (hRQ : Commute R Q)
    {Y : Matrix ι ι ℂ} (hRY : R * Y = Y) (hYR : Y * R = Y) :
    (1 - Q) * R * pairTransport E Q Y * ((1 - Q) * R) = pairTransport E Q Y := by
  have c1 : Commute R (E Q)⁻¹ := (h.commute_inv_fixed hER).symm
  have c2 : R * E Y = E Y := by
    have h1 := h.ce.mul_left R Y
    rw [hER, hRY] at h1
    exact h1.symm
  have c3 : E Y * R = E Y := by
    have h1 := h.ce.mul_right Y R
    rw [hER, hYR] at h1
    exact h1.symm
  have c4 : Commute R (1 - Q) := (Commute.one_right R).sub_right hRQ
  have c5 : (1 - Q) * (1 - Q) = 1 - Q := compl_mul_compl h.idem
  have c6 : Commute (1 - Q) (E Q)⁻¹ := (Commute.one_left _).sub_left h.comm_inv
  have c7 : (1 - Q) * E Y = E Y * (1 - Q) := h.one_sub_comm Y
  have hL : R * pairTransport E Q Y = pairTransport E Q Y := by
    rw [pairTransport_apply]
    calc R * ((1 - Q) * (E Q)⁻¹ * E Y) = R * (1 - Q) * (E Q)⁻¹ * E Y := by simp only [Matrix.mul_assoc]
      _ = (1 - Q) * (R * (E Q)⁻¹) * E Y := by rw [c4.eq]; simp only [Matrix.mul_assoc]
      _ = (1 - Q) * (E Q)⁻¹ * (R * E Y) := by rw [c1.eq]; simp only [Matrix.mul_assoc]
      _ = (1 - Q) * (E Q)⁻¹ * E Y := by rw [c2]
  have hR2 : pairTransport E Q Y * R = pairTransport E Q Y := by
    rw [pairTransport_apply, Matrix.mul_assoc, c3]
  have hK1 : (1 - Q) * pairTransport E Q Y = pairTransport E Q Y := by
    rw [pairTransport_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c5]
  have hK2 : pairTransport E Q Y * (1 - Q) = pairTransport E Q Y := by
    rw [pairTransport_apply]
    calc (1 - Q) * (E Q)⁻¹ * E Y * (1 - Q) = (1 - Q) * (E Q)⁻¹ * (E Y * (1 - Q)) := by
          rw [Matrix.mul_assoc]
      _ = (1 - Q) * (E Q)⁻¹ * ((1 - Q) * E Y) := by rw [← c7]
      _ = (1 - Q) * (1 - Q) * (E Q)⁻¹ * E Y := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (E Q)⁻¹ (1 - Q) (E Y), ← c6.eq, Matrix.mul_assoc (1 - Q) (E Q)⁻¹ (E Y)]
      _ = (1 - Q) * (E Q)⁻¹ * E Y := by rw [c5]
  rw [Matrix.mul_assoc (1 - Q) R (pairTransport E Q Y), hL, hK1,
    ← Matrix.mul_assoc (pairTransport E Q Y) (1 - Q) R, hK2, hR2]

/-- `Φ(Q R a) = (1 − Q) R a` for `R` and `a` fixed by `E`. -/
theorem pairTransport_mul_mul_fixed (h : TransportData E Q x t) {R a : Matrix ι ι ℂ} (hER : E R = R)
    (ha : E a = a) : pairTransport E Q (Q * R * a) = (1 - Q) * R * a := by
  have hRa : E (R * a) = R * a := by
    have h1 := h.ce.mul_left R a
    rw [hER, ha] at h1
    exact h1
  rw [Matrix.mul_assoc Q R a, Matrix.mul_assoc (1 - Q) R a]
  exact h.transport_mul_fixed hRa

end Generic

/-! ## The transport of a cell -/

section Cell

variable {r r' : ℕ} {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- **The transport of the cell `i`**: `Φ_i(Y) = z_i T_i⁻¹ F_i(Y)`, `T_i = F_i(Q_i)`. -/
def cellTransport (v : Fin n ≃ Fin n) (m : ℕ) (i : Fin (n / m)) : LatW →ₗ[ℂ] LatW :=
  Rqc.pairTransport (latIndepCE (r + 1) (r' + 1) α (cellSites v m i)) (latQ (r + 1) (r' + 1) α (cellSites v m i))

theorem cellTransport_apply (v : Fin n ≃ Fin n) (m : ℕ) (i : Fin (n / m)) (Y : LatW) :
    cellTransport v m i Y = pairTransport (latIndepCE (r + 1) (r' + 1) α (cellSites v m i))
      (latQ (r + 1) (r' + 1) α (cellSites v m i)) Y := rfl

/-- The transport data of a region `B` with `m ≤ |B| ≤ m + 1`. -/
theorem transportData_of_card (hq : 2 ≤ q) {B : Finset (Fin n)} {m : ℕ} (hmB : m ≤ B.card)
    (hBm : B.card ≤ m + 1) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) :
    TransportData (latIndepCE (q := q) (r + 1) (r' + 1) α B) (latQ (r + 1) (r' + 1) α B)
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) ((q : ℝ) ^ (2 * (m + 1)))⁻¹ := by
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α B
  have hαB : 2 * ((r + 1) + (r' + 1)) ≤ q ^ B.card := hα.trans (Nat.pow_le_pow_right (by omega) hmB)
  have hD : (q : ℝ) ^ (2 * m) ≤ ((q : ℝ) ^ B.card) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq1r (by omega)
  have hD' : ((q : ℝ) ^ B.card) ^ 2 ≤ (q : ℝ) ^ (2 * (m + 1)) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hq1r (by omega)
  have hpos : (0 : ℝ) < (q : ℝ) ^ (2 * m) := pow_pos hqpos _
  have hposB : (0 : ℝ) < ((q : ℝ) ^ B.card) ^ 2 := pow_pos (pow_pos hqpos _) _
  have hP0 : (0 : ℝ) ≤ 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) := by positivity
  have h1q : (1 : LatW) - latQ (r + 1) (r' + 1) α B = localPairProj B (r + 1) (r' + 1) α := rfl
  refine ⟨hF, conjTranspose_latQ (r + 1) (r' + 1) α B, latQ_mul_self (r + 1) (r' + 1) α B,
    fun X => latQ_mul_latIndepCE (r + 1) (r' + 1) α B X, ?_, ?_, ?_, ?_⟩
  · -- `T_B = 1 − F_B(z_B) ⪰ (1 − x) · 1`
    have hz := latIndepCE_localPairProj_le (α := α) (r := r) (r' := r') hq1 B hαB
    have hQz : latQ (q := q) (r + 1) (r' + 1) α B = 1 - localPairProj B (r + 1) (r' + 1) α := by
      rw [← h1q]
      abel
    have e : latIndepCE (r + 1) (r' + 1) α B (latQ (r + 1) (r' + 1) α B) -
        ((1 - 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) : ℝ) : ℂ) • (1 : LatW) =
        ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) : ℝ) : ℂ) • (1 : LatW) -
          latIndepCE (r + 1) (r' + 1) α B (localPairProj B (r + 1) (r' + 1) α) := by
      rw [hQz, map_sub, hF.map_one, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    rw [e]
    refine posSemidef_smul_one_sub_mono ?_ hz
    have hle : 2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 ≤
        2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) :=
      div_le_div_of_nonneg_left hP0 hpos hD
    have key : (0 : ℂ) ≤ ((2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m) -
        2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / ((q : ℝ) ^ B.card) ^ 2 : ℝ) : ℂ) :=
      Complex.zero_le_real.2 (sub_nonneg.2 hle)
    convert key using 1
    push_cast
    ring
  · -- `F_B(z_B) ⪰ t · 1`
    rw [h1q]
    have hz := latIndepCE_localPairProj_ge (α := α) (r := r) (r' := r') (q := q) hq1 B
    refine posSemidef_sub_smul_one_mono ?_ hz
    have hle : ((q : ℝ) ^ (2 * (m + 1)))⁻¹ ≤ (((q : ℝ) ^ B.card) ^ 2)⁻¹ := inv_anti₀ hposB hD'
    have key : (0 : ℂ) ≤ (((((q : ℝ) ^ B.card) ^ 2)⁻¹ - ((q : ℝ) ^ (2 * (m + 1)))⁻¹ : ℝ) : ℂ) :=
      Complex.zero_le_real.2 (sub_nonneg.2 hle)
    convert key using 1
    push_cast
    ring
  · -- `x < 1`
    have hN : 2 * ((r + 1) * (r' + 1)) < q ^ (2 * m) := by
      rw [mul_comm 2 m, pow_mul]
      have h2 := Nat.mul_le_mul hα hα
      nlinarith [h2]
    rw [div_lt_one hpos]
    exact_mod_cast hN
  · exact inv_pos.2 (pow_pos hqpos _)

/-- **Transport data of a cell** (P2 of the plan): `x = 2 P_r / q^{2m}`, `t = q^{−2(m+1)}`. -/
theorem transportData_cell (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (i : Fin (n / m)) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) :
    TransportData (latIndepCE (q := q) (r + 1) (r' + 1) α (cellSites v m i))
      (latQ (r + 1) (r' + 1) α (cellSites v m i))
      (2 * (((r + 1) * (r' + 1) : ℕ) : ℝ) / (q : ℝ) ^ (2 * m)) ((q : ℝ) ^ (2 * (m + 1)))⁻¹ :=
  have hc := card_cellSites hm hr v i.isLt
  transportData_of_card hq hc.1 hc.2 hα

/-- **The transports of two different cells commute.** -/
theorem cellTransport_comm (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {i i' : Fin (n / m)} (h : i ≠ i') (Y : LatW) :
    cellTransport v m i (cellTransport v m i' Y) = cellTransport v m i' (cellTransport v m i Y) := by
  have hd : Disjoint (cellSites v m i) (cellSites v m i') := disjoint_cellSites v fun h' => h (Fin.ext h')
  exact (transportData_cell (α := α) hq v hm hr i hα).transport_comm
    (transportData_cell (α := α) hq v hm hr i' hα)
    (fun X => latIndepCE_comm_of_disjoint (r + 1) (r' + 1) α hd X)
    (latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α hd)
    (latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α hd.symm)
    (commute_latQ_of_disjoint hd (actsOn_latQ (r + 1) (r' + 1) α _)) Y

/-- **The other factors of a pattern.** For `s i = false` there is a projection `R` (the product of the factors of
the cells `≠ i`) fixed by `F_i`, commuting with `Q_i`, with `Q_i R = P_{s[i ↦ true]}` and `z_i R = P_s`. -/
theorem exists_cellRest (v : Fin n ≃ Fin n) (m : ℕ) {s : Fin (n / m) → Bool} {i : Fin (n / m)}
    (hs : s i = false) :
    ∃ R : LatW, latIndepCE (r + 1) (r' + 1) α (cellSites v m i) R = R ∧ R * R = R ∧
      Commute R (latQ (r + 1) (r' + 1) α (cellSites v m i)) ∧
      latQ (r + 1) (r' + 1) α (cellSites v m i) * R =
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) ∧
      (1 - latQ (r + 1) (r' + 1) α (cellSites v m i)) * R = patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  have hQ0 := isProjFamily_update_zero hQ i
  have hF := isCondExp_latIndepCE (q := q) (r + 1) (r' + 1) α (cellSites v m i)
  refine ⟨patProj (Function.update (cellQ (q := q) (r + 1) (r' + 1) α v m) i 0) s, ?_, hQ0.patProj_mul_self s,
    ?_, projSel_mul_patProj_update hQ hs true, ?_⟩
  · refine hF.map_patProj (fun b => ?_) s
    by_cases hb : b = i
    · rw [hb, Function.update_self, map_zero]
    · rw [Function.update_of_ne hb, cellQ_apply]
      exact latIndepCE_latQ_of_disjoint (r + 1) (r' + 1) α
        (disjoint_cellSites v fun h => hb (Fin.ext h).symm)
  · refine Commute.symm (commute_patProj (fun b => ?_) s)
    by_cases hb : b = i
    · rw [hb, Function.update_self]
      exact Commute.zero_right _
    · rw [Function.update_of_ne hb]
      exact hQ.comm i b
  · have h1 := projSel_mul_patProj_update hQ hs false
    have e : Function.update s i false = s := by
      funext b
      by_cases hb : b = i
      · rw [hb, Function.update_self, hs]
      · rw [Function.update_of_ne hb]
    rw [e] at h1
    exact h1

/-- **The transport maps the block `s[i ↦ true]` into the block `s`** (general form): for `s i = false` and `Y`
with `P_{s'} Y = Y = Y P_{s'}`, `s' = s[i ↦ true]`: `P_s Φ_i(Y) P_s = Φ_i(Y)`. -/
theorem cellTransport_patProj_of_mem (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m)
    (hr : n % m ≤ n / m) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (s : Fin (n / m) → Bool) (i : Fin (n / m))
    (hs : s i = false) {Y : LatW}
    (hYl : patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) * Y = Y)
    (hYr : Y * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) = Y) :
    patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * cellTransport v m i Y *
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s = cellTransport v m i Y := by
  obtain ⟨R, hER, hRR, hRQ, hQR, hKR⟩ := exists_cellRest (q := q) (r := r) (r' := r') (α := α) v m hs
  have hRP : R * patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) := by
    rw [← hQR, ← Matrix.mul_assoc, hRQ.eq, Matrix.mul_assoc, hRR]
  have hPR : patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) * R =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) := by
    rw [← hQR, Matrix.mul_assoc, hRR]
  have hRY : R * Y = Y := by
    rw [← hYl, ← Matrix.mul_assoc, hRP]
  have hYR : Y * R = Y := by
    rw [← hYr, Matrix.mul_assoc, hPR]
  rw [← hKR]
  exact pairTransport_block (transportData_cell (α := α) hq v hm hr i hα) hER hRQ hRY hYR

/-- **The transport maps the block `s[i ↦ true]` into the block `s`**: for `s i = false`,
`P_s Φ_i(P_{s'} X P_{s'}) P_s = Φ_i(P_{s'} X P_{s'})`, `s' = s[i ↦ true]`. -/
theorem cellTransport_patProj (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m) (hr : n % m ≤ n / m)
    (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) (s : Fin (n / m) → Bool) (i : Fin (n / m)) (hs : s i = false)
    (X : LatW) :
    patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s *
        cellTransport v m i (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) * X *
          patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true)) *
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s =
      cellTransport v m i (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) * X *
        patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true)) := by
  have hQ := isProjFamily_cellQ (q := q) (r + 1) (r' + 1) α v m
  refine cellTransport_patProj_of_mem hq v hm hr hα s i hs ?_ ?_
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ.patProj_mul_self]
  · rw [Matrix.mul_assoc, hQ.patProj_mul_self]

/-- **Transport of a pair-free cell factor (P2(b))**: for `B_i ⊆ L`, `s i = false` and `a` fixed by `F_L`,
`Φ_i(P_{s[i ↦ true]} a) = P_s a`. -/
theorem cellTransport_mul_fixed_leaf (hq : 2 ≤ q) (v : Fin n ≃ Fin n) {m : ℕ} (hm : 2 ≤ m)
    (hr : n % m ≤ n / m) (hα : 2 * ((r + 1) + (r' + 1)) ≤ q ^ m) {i : Fin (n / m)} {L : Finset (Fin n)}
    (hiL : cellSites v m i ⊆ L) (s : Fin (n / m) → Bool) (hs : s i = false) {a : LatW}
    (ha : latIndepCE (r + 1) (r' + 1) α L a = a) :
    cellTransport v m i (patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) (Function.update s i true) * a) =
      patProj (cellQ (q := q) (r + 1) (r' + 1) α v m) s * a := by
  obtain ⟨R, hER, -, -, hQR, hKR⟩ := exists_cellRest (q := q) (r := r) (r' := r') (α := α) v m hs
  have hBa : latIndepCE (r + 1) (r' + 1) α (cellSites v m i) a = a := by
    have h1 := latIndepCE_latIndepCE_of_subset (r + 1) (r' + 1) α (by omega : 1 ≤ q) hiL a
    rw [ha] at h1
    exact h1
  rw [← hQR, ← hKR]
  exact pairTransport_mul_mul_fixed (transportData_cell (α := α) hq v hm hr i hα) hER hBa

end Cell

end StrongKDesign

end
