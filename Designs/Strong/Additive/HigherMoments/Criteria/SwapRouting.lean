import RqcLean.Entropy.JensenShannon.Route
import Designs.KCopies.Averages.GateRules
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister

/-!
# Routing a gate twirl along a short path with swaps (Lemma 3.1 of the bounded-degree notes)

The swap gate on an edge `t = (a, b)` conjugates the gate twirl of an edge `e` into the gate twirl of `e` with the
sites `a, b` exchanged. With the metric bounds of `RqcLean/Entropy/JensenShannon/Route.lean` this compares a pair of
sites of a path block of at most 4 sites with the edges of the block, without any spectral gap:
`JS(ρ, E_e ρ) ≤ 33 Σ_i JS(ρ, E_{blockEdge s i} ρ)`. The constant: at path distance 3,
`√JS(ρ, E_e ρ) ≤ 4 a₀ + a₁ + 4 a₂` (`a_i = √JS(ρ, E_{blockEdge s i} ρ)`), and `(4, 1, 4)` has squared norm 33.

## Main results

* `swapMat`, `swapU`: the swap of the two factors of `ℂ^q ⊗ ℂ^q`; `permEdge`: an edge with its sites relabeled.
* `embedGate_swap_conj`: `G_t(swap) G_e(u) G_t(swap)† = G_{τ e}(u)` for `τ = (a b)`.
* **`gateCE_permEdge`**: `E_{τ e} X = W E_e(W† X W) W†`, `W = R(G_t(swap)) ⊗ 1`.
* **`sqrt_qjs_gateCE_route`**: for distinct sites `x, y, z`,
  `√JS(ρ, E_{xz} ρ) ≤ 4 √JS(ρ, E_{xy} ρ) + √JS(ρ, E_{yz} ρ)`.
* **`qjs_gateCE_le_seg`**: a pair of sites of a path block of 2–4 sites against the block edges, constant 33.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## The swap gate and relabeled edges -/

section Swap

/-- The swap of the two tensor factors of `ℂ^q ⊗ ℂ^q`. -/
def swapMat : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ).submatrix (Equiv.prodComm (Fin q) (Fin q)) id

theorem swapMat_mem_unitaryGroup : (swapMat : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) ∈
    unitaryGroup (Fin q × Fin q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, swapMat, conjTranspose_submatrix, conjTranspose_one]
  exact (submatrix_mul_equiv (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) 1 id
    (Equiv.prodComm (Fin q) (Fin q)) id).trans (by rw [Matrix.mul_one, submatrix_id_id])

/-- The swap gate as an element of `U(q²)`. -/
def swapU : UG (Fin q × Fin q) := ⟨swapMat, swapMat_mem_unitaryGroup⟩

/-- The edge `e` with its sites relabeled by `τ`. -/
def permEdge (τ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨(τ e.1.1, τ e.1.2), fun h => e.2 (τ.injective h)⟩

/-- Relabeling of configurations, `x ↦ x ∘ τ⁻¹`. -/
def cfgPerm (τ : Equiv.Perm (Fin n)) : Reg n q ≃ Reg n q := τ.arrowCongr (Equiv.refl (Fin q))

theorem cfgPerm_apply (τ : Equiv.Perm (Fin n)) (x : Reg n q) (k : Fin n) : cfgPerm τ x k = x (τ.symm k) := rfl

/-- A gate with its configurations relabeled is the gate on the relabeled edge. -/
theorem embedGate_submatrix_cfgPerm (τ : Equiv.Perm (Fin n)) (e : Edge n)
    (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    (embedGate e u).submatrix (cfgPerm τ) (cfgPerm τ) = embedGate (permEdge τ.symm e) u := by
  ext x y
  simp only [Matrix.submatrix_apply, embedGate, Matrix.of_apply, cfgPerm_apply, permEdge]
  refine if_congr ⟨fun h1 j hj1 hj2 => ?_, fun h2 k hk1 hk2 => ?_⟩ rfl rfl
  · have := h1 (τ j) (fun h' => hj1 (by rw [← h', Equiv.symm_apply_apply]))
      (fun h' => hj2 (by rw [← h', Equiv.symm_apply_apply]))
    simpa only [Equiv.symm_apply_apply] using this
  · exact h2 (τ.symm k) (fun h' => hk1 (τ.symm.injective h')) (fun h' => hk2 (τ.symm.injective h'))

/-- The swap gate on `t = (a, b)` is the permutation matrix of `x ↦ x ∘ (a b)`. -/
theorem embedGate_swap (t : Edge n) :
    embedGate t (swapMat (q := q)) =
      (1 : Matrix (Reg n q) (Reg n q) ℂ).submatrix (cfgPerm (Equiv.swap t.1.1 t.1.2)) id := by
  ext x y
  simp only [embedGate, swapMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, id, Prod.mk.injEq]
  have hab := t.2
  have key : cfgPerm (Equiv.swap t.1.1 t.1.2) x = y ↔
      (∀ k, k ≠ t.1.1 → k ≠ t.1.2 → x k = y k) ∧ x t.1.2 = y t.1.1 ∧ x t.1.1 = y t.1.2 := by
    constructor
    · rintro rfl
      refine ⟨fun k hk1 hk2 => ?_, ?_, ?_⟩
      · rw [cfgPerm_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      · rw [cfgPerm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
      · rw [cfgPerm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    · rintro ⟨h1, h2, h3⟩
      funext k
      rw [cfgPerm_apply, Equiv.symm_swap]
      by_cases ka : k = t.1.1
      · rw [ka, Equiv.swap_apply_left, h2]
      · by_cases kb : k = t.1.2
        · rw [kb, Equiv.swap_apply_right, h3]
        · rw [Equiv.swap_apply_of_ne_of_ne ka kb, h1 k ka kb]
  rw [← ite_and]
  exact (if_congr key rfl rfl).symm

/-- **Conjugation of a gate by a swap**: `G_t(swap) G_e(u) G_t(swap)† = G_{(a b) e}(u)` for `t = (a, b)`. -/
theorem embedGate_swap_conj (t e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate t (swapMat (q := q)) * embedGate e u * (embedGate t (swapMat (q := q)))ᴴ =
      embedGate (permEdge (Equiv.swap t.1.1 t.1.2) e) u := by
  rw [embedGate_swap, conjTranspose_submatrix, conjTranspose_one]
  have h : (1 : Matrix (Reg n q) (Reg n q) ℂ).submatrix (cfgPerm (Equiv.swap t.1.1 t.1.2)) id * embedGate e u *
      (1 : Matrix (Reg n q) (Reg n q) ℂ).submatrix id (cfgPerm (Equiv.swap t.1.1 t.1.2)) =
      (embedGate e u).submatrix (cfgPerm (Equiv.swap t.1.1 t.1.2)) (cfgPerm (Equiv.swap t.1.1 t.1.2)) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h, embedGate_submatrix_cfgPerm, Equiv.symm_swap]

/-- The gate on a relabeled edge, at the level of unitary groups. -/
theorem gateRep_permEdge (t e : Edge n) (u : UG (Fin q × Fin q)) :
    gateRep (permEdge (Equiv.swap t.1.1 t.1.2) e) u = gateRep t swapU * gateRep e u * (gateRep t swapU)⁻¹ :=
  Subtype.ext (embedGate_swap_conj t e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)).symm

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The unitary `W = R(G_t(swap)) ⊗ 1` on the parallel register. -/
abbrev swapW (t : Edge n) : unitaryGroup (PReg n q p p' × α) ℂ := (parRepA p p' α).comp (gateRep t) swapU

/-- **The gate twirl of a relabeled edge**: `E_{(a b) e} X = W E_e(W† X W) W†`, `W = swapW t`. -/
theorem gateCE_permEdge (t e : Edge n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α (permEdge (Equiv.swap t.1.1 t.1.2) e) X =
      Rqc.cjι (swapW p p' α t) (gateCE p p' α e (Rqc.cjι (star (swapW p p' α t)) X)) := by
  set W := swapW (q := q) p p' α t with hW
  set π := (parRepA (n := n) (q := q) p p' α).comp (gateRep e) with hπ
  have hrep : ∀ u, (((parRepA p p' α).comp (gateRep (permEdge (Equiv.swap t.1.1 t.1.2) e)) u :
      unitaryGroup (PReg n q p p' × α) ℂ) : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) =
      (W : Matrix _ _ ℂ) * (π u : Matrix _ _ ℂ) * (W : Matrix _ _ ℂ)ᴴ := fun u => by
    rw [ContinuousMonoidHom.comp_toFun, gateRep_permEdge, map_mul, map_mul, map_inv]
    rfl
  have hc := Rqc.continuous_conj_rep π (Rqc.cjι (star W) X)
  show Rqc.groupTwirl _ _ X = (W : Matrix _ _ ℂ) * Rqc.groupTwirl _ π (Rqc.cjι (star W) X) * (W : Matrix _ _ ℂ)ᴴ
  rw [Rqc.groupTwirl_apply, Rqc.groupTwirl_apply, Rqc.mint_mul_left _ hc,
    Rqc.mint_mul_right _ ((continuous_const.matrix_mul hc))]
  congr 1
  funext u
  rw [hrep u]
  simp only [Rqc.cjι, Rqc.coe_star_unitaryGroup, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The swap unitary commutes with the image of the twirl of its own edge. -/
theorem cjι_star_swapW_gateCE (t : Edge n) (Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    Rqc.cjι (star (swapW p p' α t)) (gateCE p p' α t Y) = gateCE p p' α t Y := by
  have hc := Rqc.inRepCommutant_groupTwirl (haar (Fin q × Fin q)) ((parRepA p p' α).comp (gateRep t)) Y swapU
  set W : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
    ((swapW (q := q) p p' α t : unitaryGroup (PReg n q p p' × α) ℂ) :
      Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) with hW
  change W * gateCE p p' α t Y = gateCE p p' α t Y * W at hc
  show Wᴴ * gateCE p p' α t Y * Wᴴᴴ = _
  rw [conjTranspose_conjTranspose, Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup (swapW (q := q) p p' α t).2, Matrix.one_mul]

end Swap

/-! ## Routing along a path -/

section Route

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Routing a pair through a middle site.** For distinct sites `x, y, z` and edges `f'`, `t`, `f` on the pairs
`{x, z}`, `{x, y}`, `{y, z}`: `√JS(ρ, E_{f'} ρ) ≤ 4 √JS(ρ, E_t ρ) + √JS(ρ, E_f ρ)`. -/
theorem sqrt_qjs_gateCE_route {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {f' t f : Edge n}
    (hf' : edgeSym f' = s(x, z)) (ht : edgeSym t = s(x, y)) (hf : edgeSym f = s(y, z))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    √(Rqc.qjs ρ (gateCE p p' α f' ρ)) ≤
      4 * √(Rqc.qjs ρ (gateCE p p' α t ρ)) + √(Rqc.qjs ρ (gateCE p p' α f ρ)) := by
  set t₀ : Edge n := ⟨(x, y), hxy⟩
  set f₀ : Edge n := ⟨(y, z), hyz⟩
  have hperm : edgeSym (permEdge (Equiv.swap t₀.1.1 t₀.1.2) f₀) = s(x, z) := by
    show s(Equiv.swap x y y, Equiv.swap x y z) = s(x, z)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]
  rw [gateCE_eq_of_edgeSym_eq (q := q) p p' α (hf'.trans hperm.symm),
    gateCE_eq_of_edgeSym_eq (q := q) p p' α (show edgeSym t = edgeSym t₀ from ht),
    gateCE_eq_of_edgeSym_eq (q := q) p p' α (show edgeSym f = edgeSym f₀ from hf)]
  have h1 := Rqc.sqrt_qjs_route (isCondExp_gateCE p p' α f₀) (swapW p p' α t₀)
    (fun X => gateCE_permEdge p p' α t₀ f₀ X) hρ
  have h2 := Rqc.sqrt_qjs_cjι_le_two (isCondExp_gateCE p p' α t₀) (star (swapW p p' α t₀)) hρ
    (cjι_star_swapW_gateCE p p' α t₀ ρ)
  linarith

/-- `(4a + b + 4c)² ≤ 33 (a² + b² + c²)` (Cauchy–Schwarz with the vector `(4, 1, 4)`). -/
theorem sq_route_three (a b c : ℝ) : (4 * a + b + 4 * c) ^ 2 ≤ 33 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - 4 * b), sq_nonneg (c - 4 * b), sq_nonneg (a - c)]

/-- `(4a + b)² ≤ 17 (a² + b²)`. -/
theorem sq_route_two (a b : ℝ) : (4 * a + b) ^ 2 ≤ 17 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - 4 * b)]

/-- A pair of positions `i < j` of a path block of at most 4 sites, against the block edges. -/
theorem qjs_gateCE_le_seg_of_lt {b : ℕ} (s : Fin b ↪ Fin n) (hb4 : b ≤ 4) {i j : Fin b} (hij : i < j)
    {e : Edge n} (he : edgeSym e = s(s i, s j))
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.qjs ρ (gateCE p p' α e ρ) ≤
      33 * ∑ m : Fin (b - 1), Rqc.qjs ρ (gateCE p p' α (blockEdge s m) ρ) := by
  set J : Edge n → ℝ := fun f => Rqc.qjs ρ (gateCE p p' α f ρ) with hJ
  have hJnn : ∀ f, 0 ≤ J f := fun f => by
    have hE := isCondExp_gateCE (q := q) p p' α f
    exact Rqc.qjs_nonneg_of_trace_re_eq hρ (hE.posDef hρ) (by rw [hE.trace])
  have hsq : ∀ f, √(J f) ^ 2 = J f := fun f => Real.sq_sqrt (hJnn f)
  set a : Fin (b - 1) → ℝ := fun m => √(J (blockEdge s m)) with ha
  have hpair : ∀ m₁ m₂ : Fin (b - 1), m₁ ≠ m₂ →
      J (blockEdge s m₁) + J (blockEdge s m₂) ≤ ∑ m : Fin (b - 1), J (blockEdge s m) := by
    intro m₁ m₂ hm
    rw [← Finset.sum_pair (f := fun m => J (blockEdge s m)) hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => hJnn _
  have hS0 : 0 ≤ ∑ m : Fin (b - 1), J (blockEdge s m) := Finset.sum_nonneg fun m _ => hJnn _
  have hiv := i.2
  have hjv := j.2
  have hlt : i.1 < j.1 := hij
  -- the edge between the positions `m` and `m + 1`
  have hbe : ∀ (m : ℕ) (hm : m + 1 < b), edgeSym (blockEdge s ⟨m, by omega⟩) =
      s(s ⟨m, by omega⟩, s ⟨m + 1, hm⟩) := fun m hm => rfl
  have hsne : ∀ {u v : Fin b}, u.1 ≠ v.1 → s u ≠ s v := fun h h' => h (congrArg Fin.val (s.injective h'))
  obtain hd | hd | hd : j.1 = i.1 + 1 ∨ j.1 = i.1 + 2 ∨ j.1 = i.1 + 3 := by omega
  · -- adjacent: the pair is a block edge
    have hm : i.1 < b - 1 := by omega
    have hsym : edgeSym e = edgeSym (blockEdge s ⟨i.1, hm⟩) := by
      rw [he]
      show s(s i, s j) = s(s ⟨i.1, _⟩, s ⟨i.1 + 1, _⟩)
      congr 2
      exact Fin.ext hd
    have h1 : J e = J (blockEdge s ⟨i.1, hm⟩) := by
      simp only [hJ, gateCE_eq_of_edgeSym_eq (q := q) p p' α hsym]
    have h2 : J (blockEdge s ⟨i.1, hm⟩) ≤ ∑ m : Fin (b - 1), J (blockEdge s m) :=
      Finset.single_le_sum (fun m _ => hJnn _) (Finset.mem_univ _)
    show J e ≤ _
    linarith
  · -- distance 2: one swap
    have hm1 : i.1 < b - 1 := by omega
    have hm2 : i.1 + 1 < b - 1 := by omega
    have hj : j = ⟨i.1 + 2, by omega⟩ := Fin.ext hd
    rw [hj] at he
    have hr := sqrt_qjs_gateCE_route p p' α (x := s i) (y := s ⟨i.1 + 1, by omega⟩)
      (z := s ⟨i.1 + 2, by omega⟩) (hsne (by simp)) (hsne (by simp)) (hsne (by simp))
      he (t := blockEdge s ⟨i.1, hm1⟩) (f := blockEdge s ⟨i.1 + 1, hm2⟩) rfl rfl hρ
    have hsq2 := sq_route_two (a ⟨i.1, hm1⟩) (a ⟨i.1 + 1, hm2⟩)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rw [hsq e] at hpow
    have hp := hpair ⟨i.1, hm1⟩ ⟨i.1 + 1, hm2⟩ (by simp [Fin.ext_iff])
    simp only [ha, hsq] at hsq2
    show J e ≤ _
    nlinarith
  · -- distance 3: `b = 4`, positions 0 and 3, two swaps
    have hi0 : i.1 = 0 := by omega
    have hb : b = 4 := by omega
    subst hb
    have e0 : i = 0 := Fin.ext hi0
    have e3 : j = 3 := Fin.ext (by simp; omega)
    subst e0 e3
    set f₁₃ : Edge n := ⟨(s 1, s 3), hsne (by simp)⟩
    have hr1 := sqrt_qjs_gateCE_route p p' α (x := s 0) (y := s 1) (z := s 3)
      (hsne (by simp)) (hsne (by simp)) (hsne (by simp)) he (t := blockEdge s 0) (f := f₁₃) rfl rfl hρ
    have hr2 := sqrt_qjs_gateCE_route p p' α (x := s 3) (y := s 2) (z := s 1)
      (hsne (by simp)) (hsne (by simp)) (hsne (by simp)) (f' := f₁₃) (t := blockEdge s 2) (f := blockEdge s 1)
      (Sym2.eq_swap) Sym2.eq_swap Sym2.eq_swap hρ
    have hsum : ∑ m : Fin (4 - 1), J (blockEdge s m) =
        J (blockEdge s 0) + J (blockEdge s 1) + J (blockEdge s 2) := by
      exact Fin.sum_univ_three (fun m : Fin 3 => J (blockEdge s m))
    have hsq3 := sq_route_three (a 0) (a 1) (a 2)
    have hfull : √(J e) ≤ 4 * a 0 + a 1 + 4 * a 2 := by
      simp only [ha]
      show √(J e) ≤ 4 * √(J (blockEdge s 0)) + √(J (blockEdge s 1)) + 4 * √(J (blockEdge s 2))
      linarith
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfull 2
    rw [hsq e] at hpow
    simp only [ha, hsq] at hsq3
    show J e ≤ _
    rw [hsum]
    linarith

/-- **A pair of sites of a short path against its edges, without a gap.** If both ends of `e` are sites of a path
block `s` of at most 4 sites, then `JS(ρ, E_e ρ) ≤ 33 Σ_{i < b − 1} JS(ρ, E_{blockEdge s i} ρ)`. -/
theorem qjs_gateCE_le_seg {b : ℕ} (s : Fin b ↪ Fin n) (hb4 : b ≤ 4) (e : Edge n)
    (h₁ : e.1.1 ∈ Set.range s) (h₂ : e.1.2 ∈ Set.range s)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) :
    Rqc.qjs ρ (gateCE p p' α e ρ) ≤
      33 * ∑ m : Fin (b - 1), Rqc.qjs ρ (gateCE p p' α (blockEdge s m) ρ) := by
  obtain ⟨i₁, hi₁⟩ := h₁
  obtain ⟨i₂, hi₂⟩ := h₂
  have hne : i₁ ≠ i₂ := fun h => e.2 (by rw [← hi₁, ← hi₂, h])
  rcases lt_or_gt_of_ne hne with h | h
  · exact qjs_gateCE_le_seg_of_lt p p' α s hb4 h (by rw [hi₁, hi₂]; rfl) hρ
  · exact qjs_gateCE_le_seg_of_lt p p' α s hb4 h (by rw [hi₁, hi₂]; exact Sym2.eq_swap) hρ

end Route

end StrongKDesign
