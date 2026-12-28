import Designs.Weak.Relative.SecondMoments.Collision.Defs

/-!
# One gate on a product of blocks

`signedProd q C L` is the character of a set `C` of sites times the product of `χ_R - q^{-|R|}` over the blocks `R` of
the list `L`. The set `C` is arbitrary, so a block with the factor `1 - q^{-|R|} χ_R = χ_R (χ_R - q^{-|R|})` and free
sites with a factor `x_i` are included. `BlockCone q k` is the set of combinations, with nonnegative coefficients, of
such products over at most `k` pairwise disjoint blocks.

`BlockCone.gate`: a gate maps `BlockCone q k` to itself. The proof distinguishes three cases.

* No block separates the two sites of the gate (`gate_unsplit`, rule R1 of `r2_conjI_prove.md`).
* A block contains exactly one of the two sites and the other site is in no block (`gate_free`, rules R2 and R3).
* The two sites are in two different blocks (`gate_pair`, rules R4 and R5).

`gateAvg_affine` computes the action of a gate on a function that is affine in each of its two spins.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.BlockRules

variable {n : ℕ} {q : ℝ}

/-! ## The rate of a gate -/

private theorem rate_alg {q Q u : ℝ} (hQ : q * Q = 1) (hu : q = u * (q ^ 2 + 1)) : u * (1 + Q ^ 2) = Q := by
  linear_combination (-Q ^ 2) * hu + (Q - u * (1 + q * Q)) * hQ

/-- `u (1 + q⁻²) = q⁻¹`. -/
theorem moveRate_mul (hq : 1 < q) : moveRate q * (1 + q⁻¹ ^ 2) = q⁻¹ := by
  have h0 : q ≠ 0 := by linarith
  have h1 : q ^ 2 + 1 ≠ 0 := by positivity
  have hu : q = moveRate q * (q ^ 2 + 1) := (div_eq_iff h1).1 rfl
  exact rate_alg (mul_inv_cancel₀ h0) hu

theorem moveRate_nonneg (hq : 1 < q) : 0 ≤ moveRate q := by
  have h0 : 0 < q := by linarith
  unfold moveRate
  positivity

theorem inv_nonneg' (hq : 1 < q) : 0 ≤ q⁻¹ := inv_nonneg.2 (by linarith)

theorem inv_le_one' (hq : 1 < q) : q⁻¹ ≤ 1 := by
  have h0 : 0 < q := by linarith
  have h1 : q * q⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have h2 : 0 ≤ (q - 1) * q⁻¹ := mul_nonneg (by linarith) (inv_nonneg' hq)
  have h3 : (q - 1) * q⁻¹ = q * q⁻¹ - q⁻¹ := by ring
  linarith only [h1, h2, h3]

/-- `u / q ≤ 1/2`. -/
theorem moveRate_mul_inv_le (hq : 1 < q) : moveRate q * q⁻¹ ≤ 1 / 2 := by
  have h1 : 0 ≤ moveRate q * (1 - q⁻¹) ^ 2 := mul_nonneg (moveRate_nonneg hq) (sq_nonneg _)
  have h2 : moveRate q * (1 - q⁻¹) ^ 2 = moveRate q * (1 + q⁻¹ ^ 2) - 2 * (moveRate q * q⁻¹) := by ring
  have h3 := moveRate_mul hq
  have h4 := inv_le_one' hq
  linarith only [h1, h2, h3, h4]

/-! ## A gate on a function that is affine in two spins -/

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by
  cases b <;> simp [spin]

private theorem affine_alg {Q u s t R a b c d : ℝ} (hs : s * s = 1) (ht : t * t = 1) (hu : u * (1 + Q ^ 2) = Q) :
    (1 + s * Q) / 2 * ((1 + t * Q) / 2) * R * (a + b * s + c * t + d * (s * t)) +
        (1 + -s * Q) / 2 * ((1 + -t * Q) / 2) * R * (a - b * s - c * t + d * (s * t)) =
      (a + u * (b + c) * (1 + s * t) + d * (s * t)) *
        ((1 + s * Q) / 2 * ((1 + t * Q) / 2) * R + (1 + -s * Q) / 2 * ((1 + -t * Q) / 2) * R) := by
  linear_combination (-(Q * R * (Q * b * t ^ 2 * u + Q * c * t ^ 2 * u - b) / 2)) * hs +
    (-(Q * R * (Q * b * u + Q * c * u - c) / 2)) * ht + (-(R * (b + c) * (s * t + 1) / 2)) * hu

/-- The value of `E_e f` at `x`, if `f` is `a + b x_i + c x_j + d x_i x_j` on the two labels `x` and `x^e`. -/
theorem gateAvg_affine (hq : 1 < q) (e : Gate n) (f : Config n → ℝ) (x : Config n) (a b c d : ℝ)
    (hx : f x = a + b * spin (x e.fst) + c * spin (x e.snd) + d * (spin (x e.fst) * spin (x e.snd)))
    (hy : f (e.flip x) = a - b * spin (x e.fst) - c * spin (x e.snd) + d * (spin (x e.fst) * spin (x e.snd))) :
    gateAvg q e f x = a + moveRate q * (b + c) * (1 + spin (x e.fst) * spin (x e.snd)) +
      d * (spin (x e.fst) * spin (x e.snd)) := by
  have hW : gateAvg q e f x = (piWeight q x * f x + piWeight q (e.flip x) * f (e.flip x)) /
      (piWeight q x + piWeight q (e.flip x)) := mulVec_gate q e f x
  have hd : piWeight q x + piWeight q (e.flip x) ≠ 0 := (add_pos (piWeight_pos hq _) (piWeight_pos hq _)).ne'
  have hsite : ∀ b : Bool, siteW q b = (1 + spin b * q⁻¹) / 2 := fun b => by
    unfold siteW
    ring
  rw [hW, div_eq_iff hd, hx, hy, piWeight_split q e x, piWeight_split_flip q e x, hsite (x e.fst), hsite (x e.snd),
    hsite (!x e.fst), hsite (!x e.snd), spin_not (x e.fst), spin_not (x e.snd)]
  exact affine_alg (spin_mul_self _) (spin_mul_self _) (moveRate_mul hq)

/-- A function that does not change under the flip of the gate is fixed. -/
theorem gateAvg_invariant (hq : 1 < q) (e : Gate n) {f : Config n → ℝ} (h : ∀ x, f (e.flip x) = f x) :
    gateAvg q e f = f := by
  funext x
  have h1 := gateAvg_affine hq e f x (f x) 0 0 0 (by ring) (by rw [h x]; ring)
  rw [h1]
  ring

/-- The gate with its two sites exchanged. -/
def swapGate (e : Gate n) : Gate n := ⟨e.snd, e.fst, e.ne.symm⟩

theorem swapGate_flip (e : Gate n) (x : Config n) : (swapGate e).flip x = e.flip x := by
  funext k
  show (if k = e.snd ∨ k = e.fst then !x k else x k) = (if k = e.fst ∨ k = e.snd then !x k else x k)
  by_cases h : k = e.fst ∨ k = e.snd
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · have h2 : ¬(k = e.snd ∨ k = e.fst) := fun h' => h h'.symm
    rw [ite_eq_right h, ite_eq_right h2]

theorem gateAvg_swap (e : Gate n) (f : Config n → ℝ) : gateAvg q (swapGate e) f = gateAvg q e f := by
  funext x
  have h : ∀ e' : Gate n, gateAvg q e' f x = (piWeight q x * f x + piWeight q (e'.flip x) * f (e'.flip x)) /
      (piWeight q x + piWeight q (e'.flip x)) := fun e' => mulVec_gate q e' f x
  rw [h (swapGate e), h e, swapGate_flip]

/-! ## Characters -/

theorem charF_insert {C : Finset (Fin n)} {i : Fin n} (hi : i ∉ C) (x : Config n) :
    charF (insert i C) x = spin (x i) * charF C x :=
  Finset.prod_insert hi

/-- A character that contains both sites of the gate or none does not change under the flip. -/
theorem charF_flip (e : Gate n) {R : Finset (Fin n)} (h : e.fst ∈ R ↔ e.snd ∈ R) (x : Config n) :
    charF R (e.flip x) = charF R x := by
  rw [charF_split R (e.flip x) e.ne, charF_split R x e.ne, flip_fst, flip_snd, charF_flip_rest]
  by_cases h1 : e.fst ∈ R
  · have h2 : e.snd ∈ R := h.1 h1
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2, spin_not, spin_not, neg_mul_neg]
  · have h2 : e.snd ∉ R := fun h2 => h1 (h.2 h2)
    simp only [ite_eq_right h1, ite_eq_right h2]

theorem charF_mul_self (R : Finset (Fin n)) (x : Config n) : charF R x * charF R x = 1 := by
  unfold charF
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => spin_mul_self (x i)

/-- Every set is one of four sets, according to which of two given sites it contains. -/
theorem sign_cases (C : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    ∃ C0 : Finset (Fin n), i ∉ C0 ∧ j ∉ C0 ∧
      (C = C0 ∨ C = insert i C0 ∨ C = insert j C0 ∨ C = insert i (insert j C0)) := by
  refine ⟨(C.erase i).erase j, fun h => Finset.notMem_erase i C (Finset.mem_of_mem_erase h),
    Finset.notMem_erase j _, ?_⟩
  by_cases hi : i ∈ C
  · have h1 : insert i (C.erase i) = C := Finset.insert_erase hi
    by_cases hj : j ∈ C
    · have h2 : insert j ((C.erase i).erase j) = C.erase i :=
        Finset.insert_erase (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
      exact Or.inr (Or.inr (Or.inr (by rw [h2, h1])))
    · have h2 : (C.erase i).erase j = C.erase i :=
        Finset.erase_eq_of_notMem fun h => hj (Finset.mem_of_mem_erase h)
      exact Or.inr (Or.inl (by rw [h2, h1]))
  · have h1 : C.erase i = C := Finset.erase_eq_of_notMem hi
    by_cases hj : j ∈ C
    · have h2 : insert j ((C.erase i).erase j) = C := by
        rw [h1]
        exact Finset.insert_erase hj
      exact Or.inr (Or.inr (Or.inl h2.symm))
    · have h2 : (C.erase i).erase j = C := by
        rw [h1]
        exact Finset.erase_eq_of_notMem hj
      exact Or.inl h2.symm

/-- The four characters of `sign_cases` at `x` and at `x^e`. -/
theorem sign_vals (e : Gate n) {C0 : Finset (Fin n)} (hi : e.fst ∉ C0) (hj : e.snd ∉ C0) (x : Config n) :
    ∃ c : ℝ, charF C0 x = c ∧ charF C0 (e.flip x) = c ∧
      charF (insert e.fst C0) x = spin (x e.fst) * c ∧
      charF (insert e.fst C0) (e.flip x) = -spin (x e.fst) * c ∧
      charF (insert e.snd C0) x = spin (x e.snd) * c ∧
      charF (insert e.snd C0) (e.flip x) = -spin (x e.snd) * c ∧
      charF (insert e.fst (insert e.snd C0)) x = spin (x e.fst) * (spin (x e.snd) * c) ∧
      charF (insert e.fst (insert e.snd C0)) (e.flip x) = spin (x e.fst) * (spin (x e.snd) * c) := by
  have h0 : charF C0 (e.flip x) = charF C0 x := charF_flip e (iff_of_false hi hj) x
  have hi' : e.fst ∉ insert e.snd C0 := fun h => (Finset.mem_insert.1 h).elim e.ne hi
  refine ⟨charF C0 x, rfl, h0, charF_insert hi x, ?_, charF_insert hj x, ?_, ?_, ?_⟩
  · rw [charF_insert hi (e.flip x), flip_fst, spin_not, h0]
  · rw [charF_insert hj (e.flip x), flip_snd, spin_not, h0]
  · rw [charF_insert hi' x, charF_insert hj x]
  · rw [charF_insert hi' (e.flip x), charF_insert hj (e.flip x), flip_fst, flip_snd, spin_not, spin_not, h0]
    ring

/-! ## Blocks -/

theorem xFactor_flip (e : Gate n) {R : Finset (Fin n)} (h : e.fst ∈ R ↔ e.snd ∈ R) (x : Config n) :
    xFactor q R (e.flip x) = xFactor q R x := by
  unfold xFactor
  rw [charF_flip e h x]

theorem xFactor_pair (q : ℝ) {i j : Fin n} (h : i ≠ j) (x : Config n) :
    xFactor q {i, j} x = spin (x i) * spin (x j) - q⁻¹ ^ 2 := by
  have h1 : charF {i, j} x = spin (x i) * spin (x j) := Finset.prod_pair h
  unfold xFactor
  rw [h1, Finset.card_pair h]

/-- The factor of a block `R` that contains the site `i` of the gate and not the other site `j`: at `x`, at `x^e`, after
removing `i`, and after adding `j`. -/
theorem block_vals (hq : 1 < q) (e : Gate n) {R : Finset (Fin n)} {i j : Fin n} (hi : i ∈ R) (hj : j ∉ R)
    (hfi : ∀ x : Config n, e.flip x i = !x i)
    (hfr : ∀ x : Config n, charF (R.erase i) (e.flip x) = charF (R.erase i) x) :
    ∃ α : ℝ, 0 ≤ α ∧ ∀ x : Config n, ∃ a : ℝ,
      xFactor q R x = spin (x i) * a - q⁻¹ * α ∧ xFactor q R (e.flip x) = -spin (x i) * a - q⁻¹ * α ∧
      xFactor q (R.erase i) x = a - α ∧
      xFactor q (insert j R) x = spin (x j) * (spin (x i) * a) - q⁻¹ * (q⁻¹ * α) := by
  have hc : ∀ y : Config n, charF R y = spin (y i) * charF (R.erase i) y := fun y =>
    (Finset.mul_prod_erase R (fun m => spin (y m)) hi).symm
  have hp : q⁻¹ ^ R.card = q⁻¹ * q⁻¹ ^ (R.erase i).card := by
    rw [← Finset.card_erase_add_one hi, pow_succ']
  refine ⟨q⁻¹ ^ (R.erase i).card, pow_nonneg (inv_nonneg' hq) _, fun x => ⟨charF (R.erase i) x, ?_, ?_, rfl, ?_⟩⟩
  · unfold xFactor
    rw [hc x, hp]
  · unfold xFactor
    rw [hc (e.flip x), hp, hfi x, hfr x, spin_not]
  · unfold xFactor
    rw [charF_insert hj x, Finset.card_insert_of_notMem hj, hc x, pow_succ', hp]

/-! ## Products of blocks -/

/-- The product of `χ_R - q^{-|R|}` over the blocks of `L`. -/
def xProd (q : ℝ) (L : List (Finset (Fin n))) (x : Config n) : ℝ := (L.map fun R => xFactor q R x).prod

/-- The character of `C` times the product of `χ_R - q^{-|R|}` over the blocks of `L`. -/
def signedProd (q : ℝ) (C : Finset (Fin n)) (L : List (Finset (Fin n))) (x : Config n) : ℝ :=
  charF C x * xProd q L x

theorem xProd_cons (R : Finset (Fin n)) (L : List (Finset (Fin n))) (x : Config n) :
    xProd q (R :: L) x = xFactor q R x * xProd q L x := by
  simp only [xProd, List.map_cons, List.prod_cons]

theorem signedProd_eq (C : Finset (Fin n)) (L : List (Finset (Fin n))) (x : Config n) :
    signedProd q C L x = charF C x * xProd q L x := rfl

theorem signedProd_cons (C R : Finset (Fin n)) (L : List (Finset (Fin n))) (x : Config n) :
    signedProd q C (R :: L) x = charF C x * (xFactor q R x * xProd q L x) := by
  rw [signedProd_eq, xProd_cons]

theorem signedProd_cons₂ (C R R' : Finset (Fin n)) (L : List (Finset (Fin n))) (x : Config n) :
    signedProd q C (R :: R' :: L) x = charF C x * (xFactor q R x * (xFactor q R' x * xProd q L x)) := by
  rw [signedProd_eq, xProd_cons, xProd_cons]

theorem xProd_flip (e : Gate n) {L : List (Finset (Fin n))} (h : ∀ R ∈ L, (e.fst ∈ R ↔ e.snd ∈ R))
    (x : Config n) : xProd q L (e.flip x) = xProd q L x := by
  unfold xProd
  exact congrArg List.prod (List.map_congr_left fun R hR => xFactor_flip e (h R hR) x)

theorem signedProd_flip (e : Gate n) {C : Finset (Fin n)} {L : List (Finset (Fin n))}
    (hC : e.fst ∈ C ↔ e.snd ∈ C) (h : ∀ R ∈ L, (e.fst ∈ R ↔ e.snd ∈ R)) (x : Config n) :
    signedProd q C L (e.flip x) = signedProd q C L x := by
  rw [signedProd_eq, signedProd_eq, charF_flip e hC x, xProd_flip e h x]

theorem signedProd_perm {L L' : List (Finset (Fin n))} (h : L.Perm L') (C : Finset (Fin n)) :
    signedProd q C L = signedProd q C L' := by
  funext x
  have h1 : (L.map fun R => xFactor q R x).prod = (L'.map fun R => xFactor q R x).prod :=
    (h.map fun R => xFactor q R x).prod_eq
  unfold signedProd xProd
  rw [h1]

theorem pairwise_perm {L L' : List (Finset (Fin n))} (h : L.Perm L') (hL : L.Pairwise Disjoint) :
    L'.Pairwise Disjoint :=
  (h.pairwise_iff fun {_ _} h' => Disjoint.symm h').1 hL

/-! ## The cone -/

/-- Combinations with nonnegative coefficients of products over at most `k` pairwise disjoint blocks. -/
inductive BlockCone (q : ℝ) (k : ℕ) : (Config n → ℝ) → Prop
  | mk (C : Finset (Fin n)) (L : List (Finset (Fin n))) (hL : L.Pairwise Disjoint) (hk : L.length ≤ k) :
      BlockCone q k (signedProd q C L)
  | add {f g : Config n → ℝ} (hf : BlockCone q k f) (hg : BlockCone q k g) : BlockCone q k (f + g)
  | smul (c : ℝ) (hc : 0 ≤ c) {f : Config n → ℝ} (hf : BlockCone q k f) : BlockCone q k (c • f)

theorem BlockCone.comb₂ {k : ℕ} {f g₁ g₂ : Config n → ℝ} (c₁ c₂ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (H₁ : BlockCone q k g₁) (H₂ : BlockCone q k g₂) (h : ∀ x, f x = c₁ * g₁ x + c₂ * g₂ x) : BlockCone q k f := by
  have hf : f = c₁ • g₁ + c₂ • g₂ := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact h x
  rw [hf]
  exact BlockCone.add (BlockCone.smul c₁ h₁ H₁) (BlockCone.smul c₂ h₂ H₂)

theorem BlockCone.comb₅ {k : ℕ} {f g₁ g₂ g₃ g₄ g₅ : Config n → ℝ} (c₁ c₂ c₃ c₄ c₅ : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) (h₅ : 0 ≤ c₅) (H₁ : BlockCone q k g₁) (H₂ : BlockCone q k g₂)
    (H₃ : BlockCone q k g₃) (H₄ : BlockCone q k g₄) (H₅ : BlockCone q k g₅)
    (h : ∀ x, f x = c₁ * g₁ x + c₂ * g₂ x + c₃ * g₃ x + c₄ * g₄ x + c₅ * g₅ x) : BlockCone q k f := by
  have hf : f = c₁ • g₁ + c₂ • g₂ + c₃ • g₃ + c₄ • g₄ + c₅ • g₅ := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact h x
  rw [hf]
  exact BlockCone.add (BlockCone.add (BlockCone.add (BlockCone.add (BlockCone.smul c₁ h₁ H₁)
    (BlockCone.smul c₂ h₂ H₂)) (BlockCone.smul c₃ h₃ H₃)) (BlockCone.smul c₄ h₄ H₄)) (BlockCone.smul c₅ h₅ H₅)

/-! ## The gate rules -/

/-- Rule R1: no block separates the two sites of the gate. -/
theorem gate_unsplit (hq : 1 < q) (e : Gate n) {k : ℕ} (C : Finset (Fin n)) {L : List (Finset (Fin n))}
    (hL : L.Pairwise Disjoint) (hk : L.length ≤ k) (hs : ∀ R ∈ L, (e.fst ∈ R ↔ e.snd ∈ R)) :
    BlockCone q k (gateAvg q e (signedProd q C L)) := by
  obtain ⟨C0, hi0, hj0, hC⟩ := sign_cases C e.ne
  have hu0 := moveRate_nonneg hq
  have hP : ∀ x : Config n, xProd q L (e.flip x) = xProd q L x := fun x => xProd_flip e hs x
  rcases hC with hC | hC | hC | hC
  · have hinv : e.fst ∈ C ↔ e.snd ∈ C := by
      rw [hC]
      exact iff_of_false hi0 hj0
    rw [gateAvg_invariant hq e (signedProd_flip e hinv hs)]
    exact BlockCone.mk C L hL hk
  · rw [hC]
    refine BlockCone.comb₂ (moveRate q) (moveRate q) hu0 hu0 (BlockCone.mk C0 L hL hk)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) L hL hk) fun x => ?_
    obtain ⟨c, c1, -, c3, c4, -, -, c7, -⟩ := sign_vals e hi0 hj0 x
    have hx : signedProd q (insert e.fst C0) L x = 0 + (c * xProd q L x) * spin (x e.fst) + 0 * spin (x e.snd) +
        0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_eq, c3]
      ring
    have hy : signedProd q (insert e.fst C0) L (e.flip x) = 0 - (c * xProd q L x) * spin (x e.fst) -
        0 * spin (x e.snd) + 0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_eq, c4, hP x]
      ring
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_eq, signedProd_eq, c1, c7]
    ring
  · rw [hC]
    refine BlockCone.comb₂ (moveRate q) (moveRate q) hu0 hu0 (BlockCone.mk C0 L hL hk)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) L hL hk) fun x => ?_
    obtain ⟨c, c1, -, -, -, c5, c6, c7, -⟩ := sign_vals e hi0 hj0 x
    have hx : signedProd q (insert e.snd C0) L x = 0 + 0 * spin (x e.fst) + (c * xProd q L x) * spin (x e.snd) +
        0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_eq, c5]
      ring
    have hy : signedProd q (insert e.snd C0) L (e.flip x) = 0 - 0 * spin (x e.fst) -
        (c * xProd q L x) * spin (x e.snd) + 0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_eq, c6, hP x]
      ring
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_eq, signedProd_eq, c1, c7]
    ring
  · have hinv : e.fst ∈ C ↔ e.snd ∈ C := by
      rw [hC]
      exact iff_of_true (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [gateAvg_invariant hq e (signedProd_flip e hinv hs)]
    exact BlockCone.mk C L hL hk

/-- Rules R2 and R3: the first site is in the block `I` and the second site is in no block. -/
theorem gate_free (hq : 1 < q) (e : Gate n) {k : ℕ} (C : Finset (Fin n)) {I : Finset (Fin n)}
    {L : List (Finset (Fin n))} (hi : e.fst ∈ I) (hj : e.snd ∉ I) (hL : (I :: L).Pairwise Disjoint)
    (hjL : ∀ R ∈ L, e.snd ∉ R) (hk : (I :: L).length ≤ k) :
    BlockCone q k (gateAvg q e (signedProd q C (I :: L))) := by
  obtain ⟨hIL, hLL⟩ := List.pairwise_cons.1 hL
  have hiL : ∀ R ∈ L, e.fst ∉ R := fun R hR h => Finset.disjoint_left.1 (hIL R hR) hi h
  have hk' : L.length + 1 ≤ k := by
    rw [List.length_cons] at hk
    exact hk
  have k1 : (I.erase e.fst :: L).length ≤ k := by
    rw [List.length_cons]
    exact hk'
  have k2 : (insert e.snd I :: L).length ≤ k := by
    rw [List.length_cons]
    exact hk'
  have d1 : (I.erase e.fst :: L).Pairwise Disjoint :=
    List.pairwise_cons.2 ⟨fun R hR => (hIL R hR).mono_left (Finset.erase_subset _ _), hLL⟩
  have d2 : (insert e.snd I :: L).Pairwise Disjoint :=
    List.pairwise_cons.2 ⟨fun R hR => Finset.disjoint_insert_left.2 ⟨hjL R hR, hIL R hR⟩, hLL⟩
  have hu := moveRate_mul hq
  have hu0 := moveRate_nonneg hq
  have hu1 : 0 ≤ moveRate q * q⁻¹ := mul_nonneg hu0 (inv_nonneg' hq)
  have hu2 : 0 ≤ 1 - moveRate q * q⁻¹ := by
    have := moveRate_mul_inv_le hq
    linarith
  have hP : ∀ x : Config n, xProd q L (e.flip x) = xProd q L x := fun x =>
    xProd_flip e (fun R hR => iff_of_false (hiL R hR) (hjL R hR)) x
  obtain ⟨α, -, hv⟩ := block_vals hq e hi hj (flip_fst e)
    (charF_flip e (iff_of_false (Finset.notMem_erase _ _) fun h => hj (Finset.mem_of_mem_erase h)))
  obtain ⟨C0, hi0, hj0, hC⟩ := sign_cases C e.ne
  rcases hC with hC | hC | hC | hC
  · rw [hC]
    refine BlockCone.comb₂ (moveRate q) (moveRate q) hu0 hu0
      (BlockCone.mk C0 _ d1 k1)
      (BlockCone.mk C0 _ d2 k2) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨c, c1, c2, -⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hx : signedProd q C0 (I :: L) x = (-(c * (q⁻¹ * α) * P)) +
        (c * a * P) * spin (x e.fst) + 0 * spin (x e.snd) +
        0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c1, v1, p1]
      ring
    have hy : signedProd q C0 (I :: L) (e.flip x) = (-(c * (q⁻¹ * α) * P)) -
        (c * a * P) * spin (x e.fst) - 0 * spin (x e.snd) +
        0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c2, v2, p2]
      ring
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons, signedProd_cons,
      c1, v3, v4, p1]
    linear_combination (P * α * c) * hu
  · rw [hC]
    refine BlockCone.comb₂ (1 - moveRate q * q⁻¹) (moveRate q * q⁻¹) hu2 hu1
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d2 k2)
      (BlockCone.mk C0 _ d1 k1) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨c, c1, -, c3, c4, -, -, c7, -⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hs := spin_mul_self (x e.fst)
    have ht := spin_mul_self (x e.snd)
    have hx : signedProd q (insert e.fst C0) (I :: L) x = (c * a * P) +
        (-(c * (q⁻¹ * α) * P)) * spin (x e.fst) + 0 * spin (x e.snd) +
        0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c3, v1, p1]
      linear_combination (P * a * c) * hs
    have hy : signedProd q (insert e.fst C0) (I :: L) (e.flip x) = (c * a * P) -
        (-(c * (q⁻¹ * α) * P)) * spin (x e.fst) - 0 * spin (x e.snd) +
        0 * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c4, v2, p2]
      linear_combination (P * a * c) * hs
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons, signedProd_cons,
      c1, c7, v3, v4, p1]
    linear_combination (P * a * c * spin (x e.snd) ^ 2 * (q⁻¹ * moveRate q - 1)) * hs + (P * a * c * (q⁻¹ *
      moveRate q - 1)) * ht + (-(P * q⁻¹ * α * c * spin (x e.fst) * spin (x e.snd))) * hu
  · rw [hC]
    refine BlockCone.comb₂ (1 - moveRate q * q⁻¹) (moveRate q * q⁻¹) hu2 hu1
      (BlockCone.mk C0 _ d2 k2)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d1 k1) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨c, c1, -, -, -, c5, c6, c7, -⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hx : signedProd q (insert e.snd C0) (I :: L) x = 0 +
        0 * spin (x e.fst) + (-(c * (q⁻¹ * α) * P)) * spin (x e.snd) +
        (c * a * P) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c5, v1, p1]
      ring
    have hy : signedProd q (insert e.snd C0) (I :: L) (e.flip x) = 0 -
        0 * spin (x e.fst) - (-(c * (q⁻¹ * α) * P)) * spin (x e.snd) +
        (c * a * P) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c6, v2, p2]
      ring
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons, signedProd_cons,
      c1, c7, v3, v4, p1]
    linear_combination (-(P * q⁻¹ * α * c)) * hu
  · rw [hC]
    refine BlockCone.comb₂ (moveRate q) (moveRate q) hu0 hu0
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d1 k1)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d2 k2) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨c, -, -, -, -, -, -, c7, c8⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hs := spin_mul_self (x e.fst)
    have ht := spin_mul_self (x e.snd)
    have hx : signedProd q (insert e.fst (insert e.snd C0)) (I :: L) x = 0 +
        0 * spin (x e.fst) + (c * a * P) * spin (x e.snd) +
        (-(c * (q⁻¹ * α) * P)) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c7, v1, p1]
      linear_combination (P * a * c * spin (x e.snd)) * hs
    have hy : signedProd q (insert e.fst (insert e.snd C0)) (I :: L) (e.flip x) = 0 -
        0 * spin (x e.fst) - (c * a * P) * spin (x e.snd) +
        (-(c * (q⁻¹ * α) * P)) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons, c8, v2, p2]
      linear_combination (-(P * a * c * spin (x e.snd))) * hs
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons, signedProd_cons,
      c7, v3, v4, p1]
    linear_combination (-(P * a * c * spin (x e.snd) ^ 2 * moveRate q)) * hs + (-(P * a * c * moveRate q)) * ht +
      (P * α * c * spin (x e.fst) * spin (x e.snd)) * hu

/-- Two disjoint blocks in front of a list of disjoint blocks. -/
theorem pairwise_cons₂ {A B : Finset (Fin n)} {L : List (Finset (Fin n))} (h1 : Disjoint A B)
    (h2 : ∀ R ∈ L, Disjoint A R) (h3 : ∀ R ∈ L, Disjoint B R) (h4 : L.Pairwise Disjoint) :
    (A :: B :: L).Pairwise Disjoint := by
  refine List.pairwise_cons.2 ⟨fun R hR => ?_, List.pairwise_cons.2 ⟨h3, h4⟩⟩
  rcases List.mem_cons.1 hR with h | h
  · rw [h]
    exact h1
  · exact h2 R h

/-- Rules R4 and R5: the two sites are in two different blocks `I` and `J`. -/
theorem gate_pair (hq : 1 < q) (e : Gate n) {k : ℕ} (C : Finset (Fin n)) {I J : Finset (Fin n)}
    {L : List (Finset (Fin n))} (hi : e.fst ∈ I) (hj : e.snd ∉ I) (hj' : e.snd ∈ J)
    (hL : (I :: J :: L).Pairwise Disjoint) (hk : (I :: J :: L).length ≤ k) :
    BlockCone q k (gateAvg q e (signedProd q C (I :: J :: L))) := by
  obtain ⟨hI, hJL'⟩ := List.pairwise_cons.1 hL
  obtain ⟨hJL, hLL⟩ := List.pairwise_cons.1 hJL'
  have hIJ : Disjoint I J := hI J (List.mem_cons.2 (Or.inl rfl))
  have hIL : ∀ R ∈ L, Disjoint I R := fun R hR => hI R (List.mem_cons.2 (Or.inr hR))
  have hi' : e.fst ∉ J := fun h => Finset.disjoint_left.1 hIJ hi h
  have hiL : ∀ R ∈ L, e.fst ∉ R := fun R hR h => Finset.disjoint_left.1 (hIL R hR) hi h
  have hjL : ∀ R ∈ L, e.snd ∉ R := fun R hR h => Finset.disjoint_left.1 (hJL R hR) hj' h
  have hk' : L.length + 1 + 1 ≤ k := by
    rw [List.length_cons, List.length_cons] at hk
    exact hk
  have k0 : ∀ A B : Finset (Fin n), (A :: B :: L).length ≤ k := fun A B => by
    rw [List.length_cons, List.length_cons]
    exact hk'
  have k1 := k0 (insert e.snd I) (J.erase e.snd)
  have k2 := k0 (I.erase e.fst) (insert e.fst J)
  have k3 := k0 {e.fst, e.snd} (I.erase e.fst)
  have k4 := k0 {e.fst, e.snd} (J.erase e.snd)
  have k5 : (({e.fst, e.snd} : Finset (Fin n)) :: L).length ≤ k := by
    rw [List.length_cons]
    omega
  have hIe : ∀ R ∈ L, Disjoint (I.erase e.fst) R := fun R hR =>
    (hIL R hR).mono_left (Finset.erase_subset _ _)
  have hJe : ∀ R ∈ L, Disjoint (J.erase e.snd) R := fun R hR =>
    (hJL R hR).mono_left (Finset.erase_subset _ _)
  have hY : ∀ R : Finset (Fin n), e.fst ∉ R → e.snd ∉ R → Disjoint ({e.fst, e.snd} : Finset (Fin n)) R :=
    fun R h1 h2 => Finset.disjoint_insert_left.2 ⟨h1, Finset.disjoint_singleton_left.2 h2⟩
  have hYL : ∀ R ∈ L, Disjoint ({e.fst, e.snd} : Finset (Fin n)) R := fun R hR => hY R (hiL R hR) (hjL R hR)
  have d1 : (insert e.snd I :: J.erase e.snd :: L).Pairwise Disjoint :=
    pairwise_cons₂ (Finset.disjoint_insert_left.2
        ⟨Finset.notMem_erase _ _, hIJ.mono_right (Finset.erase_subset _ _)⟩)
      (fun R hR => Finset.disjoint_insert_left.2 ⟨hjL R hR, hIL R hR⟩) hJe hLL
  have d2 : (I.erase e.fst :: insert e.fst J :: L).Pairwise Disjoint :=
    pairwise_cons₂ (Finset.disjoint_insert_right.2
        ⟨Finset.notMem_erase _ _, hIJ.mono_left (Finset.erase_subset _ _)⟩)
      hIe (fun R hR => Finset.disjoint_insert_left.2 ⟨hiL R hR, hJL R hR⟩) hLL
  have d3 : (({e.fst, e.snd} : Finset (Fin n)) :: I.erase e.fst :: L).Pairwise Disjoint :=
    pairwise_cons₂ (hY _ (Finset.notMem_erase _ _) fun h => hj (Finset.mem_of_mem_erase h)) hYL hIe hLL
  have d4 : (({e.fst, e.snd} : Finset (Fin n)) :: J.erase e.snd :: L).Pairwise Disjoint :=
    pairwise_cons₂ (hY _ (fun h => hi' (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)) hYL hJe hLL
  have d5 : (({e.fst, e.snd} : Finset (Fin n)) :: L).Pairwise Disjoint := List.pairwise_cons.2 ⟨hYL, hLL⟩
  have hu := moveRate_mul hq
  have hu0 := moveRate_nonneg hq
  have hu3 : 0 ≤ 1 / 2 - moveRate q * q⁻¹ := by
    have := moveRate_mul_inv_le hq
    linarith
  have hu4 : 0 ≤ 1 - 2 * (moveRate q * q⁻¹) := by linarith
  have hP : ∀ x : Config n, xProd q L (e.flip x) = xProd q L x := fun x =>
    xProd_flip e (fun R hR => iff_of_false (hiL R hR) (hjL R hR)) x
  obtain ⟨α, hα, hv⟩ := block_vals hq e hi hj (flip_fst e)
    (charF_flip e (iff_of_false (Finset.notMem_erase _ _) fun h => hj (Finset.mem_of_mem_erase h)))
  obtain ⟨β, hβ, hw⟩ := block_vals hq e hj' hi' (flip_snd e)
    (charF_flip e (iff_of_false (fun h => hi' (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _)))
  obtain ⟨C0, hi0, hj0, hC⟩ := sign_cases C e.ne
  rcases hC with hC | hC | hC | hC
  · rw [hC]
    refine BlockCone.comb₅ (1 / 2) (1 / 2) ((1 / 2 - moveRate q * q⁻¹) * β) ((1 / 2 - moveRate q * q⁻¹) * α)
      ((1 - 2 * (moveRate q * q⁻¹)) * (α * β)) (by norm_num) (by norm_num) (mul_nonneg hu3 hβ) (mul_nonneg hu3 hα)
      (mul_nonneg hu4 (mul_nonneg hα hβ))
      (BlockCone.mk C0 _ d1 k1)
      (BlockCone.mk C0 _ d2 k2)
      (BlockCone.mk C0 _ d3 k3)
      (BlockCone.mk C0 _ d4 k4)
      (BlockCone.mk C0 _ d5 k5) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨b, w1, w2, w3, w4⟩ := hw x
    obtain ⟨c, c1, c2, -⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hx : signedProd q C0 (I :: J :: L) x = (c * (q⁻¹ * α) * (q⁻¹ * β) * P) +
        (-(c * a * (q⁻¹ * β) * P)) * spin (x e.fst) + (-(c * (q⁻¹ * α) * b * P)) * spin (x e.snd) +
        (c * a * b * P) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c1, v1, w1, p1]
      ring
    have hy : signedProd q C0 (I :: J :: L) (e.flip x) = (c * (q⁻¹ * α) * (q⁻¹ * β) * P) -
        (-(c * a * (q⁻¹ * β) * P)) * spin (x e.fst) - (-(c * (q⁻¹ * α) * b * P)) * spin (x e.snd) +
        (c * a * b * P) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c2, v2, w2, p2]
      ring
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons₂, signedProd_cons₂, signedProd_cons₂,
      signedProd_cons₂, signedProd_cons,
      c1, xFactor_pair q e.ne x, v3, v4, w3, w4, p1]
    linear_combination (-(P * q⁻¹ * c * (a * β + α * b))) * hu
  · rw [hC]
    refine BlockCone.comb₂ (moveRate q) (moveRate q) hu0 hu0
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d1 k1)
      (BlockCone.mk C0 _ d2 k2) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨b, w1, w2, w3, w4⟩ := hw x
    obtain ⟨c, c1, -, c3, c4, -, -, c7, -⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hs := spin_mul_self (x e.fst)
    have ht := spin_mul_self (x e.snd)
    have hx : signedProd q (insert e.fst C0) (I :: J :: L) x = (-(c * a * (q⁻¹ * β) * P)) +
        (c * (q⁻¹ * α) * (q⁻¹ * β) * P) * spin (x e.fst) + (c * a * b * P) * spin (x e.snd) +
        (-(c * (q⁻¹ * α) * b * P)) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c3, v1, w1, p1]
      linear_combination (P * a * c * (-(q⁻¹ * β) + b * spin (x e.snd))) * hs
    have hy : signedProd q (insert e.fst C0) (I :: J :: L) (e.flip x) = (-(c * a * (q⁻¹ * β) * P)) -
        (c * (q⁻¹ * α) * (q⁻¹ * β) * P) * spin (x e.fst) - (c * a * b * P) * spin (x e.snd) +
        (-(c * (q⁻¹ * α) * b * P)) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c4, v2, w2, p2]
      linear_combination (-(P * a * c * (q⁻¹ * β + b * spin (x e.snd)))) * hs
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons₂, signedProd_cons₂,
      c1, c7, v3, v4, w3, w4, p1]
    linear_combination (-(P * a * c * spin (x e.snd) ^ 2 * moveRate q * (b - β))) * hs + (-(P * a * c * moveRate q
      * (b - β))) * ht + (P * c * (a * β + α * b * spin (x e.fst) * spin (x e.snd))) * hu
  · rw [hC]
    refine BlockCone.comb₂ (moveRate q) (moveRate q) hu0 hu0
      (BlockCone.mk C0 _ d1 k1)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d2 k2) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨b, w1, w2, w3, w4⟩ := hw x
    obtain ⟨c, c1, -, -, -, c5, c6, c7, -⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hs := spin_mul_self (x e.fst)
    have ht := spin_mul_self (x e.snd)
    have hx : signedProd q (insert e.snd C0) (I :: J :: L) x = (-(c * (q⁻¹ * α) * b * P)) +
        (c * a * b * P) * spin (x e.fst) + (c * (q⁻¹ * α) * (q⁻¹ * β) * P) * spin (x e.snd) +
        (-(c * a * (q⁻¹ * β) * P)) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c5, v1, w1, p1]
      linear_combination (P * b * c * (-(q⁻¹ * α) + a * spin (x e.fst))) * ht
    have hy : signedProd q (insert e.snd C0) (I :: J :: L) (e.flip x) = (-(c * (q⁻¹ * α) * b * P)) -
        (c * a * b * P) * spin (x e.fst) - (c * (q⁻¹ * α) * (q⁻¹ * β) * P) * spin (x e.snd) +
        (-(c * a * (q⁻¹ * β) * P)) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c6, v2, w2, p2]
      linear_combination (-(P * b * c * (q⁻¹ * α + a * spin (x e.fst)))) * ht
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons₂, signedProd_cons₂,
      c1, c7, v3, v4, w3, w4, p1]
    linear_combination (-(P * b * c * spin (x e.snd) ^ 2 * moveRate q * (a - α))) * hs + (-(P * b * c * moveRate q
      * (a - α))) * ht + (P * c * (a * β * spin (x e.fst) * spin (x e.snd) + α * b)) * hu
  · rw [hC]
    refine BlockCone.comb₅ (1 / 2) (1 / 2) ((1 / 2 - moveRate q * q⁻¹) * β) ((1 / 2 - moveRate q * q⁻¹) * α)
      ((1 - 2 * (moveRate q * q⁻¹)) * (α * β)) (by norm_num) (by norm_num) (mul_nonneg hu3 hβ) (mul_nonneg hu3 hα)
      (mul_nonneg hu4 (mul_nonneg hα hβ))
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d1 k1)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d2 k2)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d3 k3)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d4 k4)
      (BlockCone.mk (insert e.fst (insert e.snd C0)) _ d5 k5) fun x => ?_
    obtain ⟨a, v1, v2, v3, v4⟩ := hv x
    obtain ⟨b, w1, w2, w3, w4⟩ := hw x
    obtain ⟨c, -, -, -, -, -, -, c7, c8⟩ := sign_vals e hi0 hj0 x
    obtain ⟨P, p1, p2⟩ : ∃ P, xProd q L x = P ∧ xProd q L (e.flip x) = P := ⟨_, rfl, hP x⟩
    have hs := spin_mul_self (x e.fst)
    have ht := spin_mul_self (x e.snd)
    have hx : signedProd q (insert e.fst (insert e.snd C0)) (I :: J :: L) x = (c * a * b * P) +
        (-(c * (q⁻¹ * α) * b * P)) * spin (x e.fst) + (-(c * a * (q⁻¹ * β) * P)) * spin (x e.snd) +
        (c * (q⁻¹ * α) * (q⁻¹ * β) * P) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c7, v1, w1, p1]
      linear_combination (P * a * c * spin (x e.snd) * (-(q⁻¹ * β) + b * spin (x e.snd))) * hs + (-(P * b * c *
        (q⁻¹ * α * spin (x e.fst) - a))) * ht
    have hy : signedProd q (insert e.fst (insert e.snd C0)) (I :: J :: L) (e.flip x) = (c * a * b * P) -
        (-(c * (q⁻¹ * α) * b * P)) * spin (x e.fst) - (-(c * a * (q⁻¹ * β) * P)) * spin (x e.snd) +
        (c * (q⁻¹ * α) * (q⁻¹ * β) * P) * (spin (x e.fst) * spin (x e.snd)) := by
      rw [signedProd_cons₂, c8, v2, w2, p2]
      linear_combination (P * a * c * spin (x e.snd) * (q⁻¹ * β + b * spin (x e.snd))) * hs + (P * b * c * (q⁻¹ * α
        * spin (x e.fst) + a)) * ht
    rw [gateAvg_affine hq e _ x _ _ _ _ hx hy, signedProd_cons₂, signedProd_cons₂, signedProd_cons₂,
      signedProd_cons₂, signedProd_cons,
      c7, xFactor_pair q e.ne x, v3, v4, w3, w4, p1]
    linear_combination (P * c * spin (x e.snd) ^ 2 * (q⁻¹ * a * β * moveRate q + q⁻¹ * α * b * moveRate q - a * b))
      * hs + (P * c * (q⁻¹ * a * β * moveRate q + q⁻¹ * α * b * moveRate q - a * b)) * ht + (-(P * q⁻¹ * c * spin
        (x e.fst) * spin (x e.snd) * (a * β + α * b))) * hu

/-- A block of `L` contains the first site of the gate and not the second one. -/
theorem gate_split (hq : 1 < q) (e : Gate n) {k : ℕ} (C : Finset (Fin n)) {I : Finset (Fin n)}
    {L : List (Finset (Fin n))} (hL : L.Pairwise Disjoint) (hk : L.length ≤ k) (hI : I ∈ L) (hi : e.fst ∈ I)
    (hj : e.snd ∉ I) : BlockCone q k (gateAvg q e (signedProd q C L)) := by
  obtain ⟨L1, p1⟩ : ∃ L1 : List (Finset (Fin n)), L.Perm (I :: L1) := ⟨_, List.perm_cons_erase hI⟩
  by_cases h : ∃ J ∈ L1, e.snd ∈ J
  · obtain ⟨J, hJ, hj'⟩ := h
    obtain ⟨L2, p2⟩ : ∃ L2 : List (Finset (Fin n)), L1.Perm (J :: L2) := ⟨_, List.perm_cons_erase hJ⟩
    have p3 : L.Perm (I :: J :: L2) := p1.trans (List.Perm.cons I p2)
    have hk3 : (I :: J :: L2).length ≤ k := by
      rw [← p3.length_eq]
      exact hk
    rw [signedProd_perm p3 C]
    exact gate_pair hq e C hi hj hj' (pairwise_perm p3 hL) hk3
  · have hk1 : (I :: L1).length ≤ k := by
      rw [← p1.length_eq]
      exact hk
    rw [signedProd_perm p1 C]
    exact gate_free hq e C hi hj (pairwise_perm p1 hL) (fun R hR hR' => h ⟨R, hR, hR'⟩) hk1

/-- One gate on one product of blocks. -/
theorem gate_signedProd (hq : 1 < q) (e : Gate n) {k : ℕ} (C : Finset (Fin n)) {L : List (Finset (Fin n))}
    (hL : L.Pairwise Disjoint) (hk : L.length ≤ k) : BlockCone q k (gateAvg q e (signedProd q C L)) := by
  by_cases h : ∀ R ∈ L, (e.fst ∈ R ↔ e.snd ∈ R)
  · exact gate_unsplit hq e C hL hk h
  · obtain ⟨R, h'⟩ := not_forall.1 h
    obtain ⟨hR, hn⟩ := not_forall.1 h'
    by_cases hi : e.fst ∈ R
    · exact gate_split hq e C hL hk hR hi fun hj => hn (iff_of_true hi hj)
    · have hj : e.snd ∈ R := by
        by_contra hj
        exact hn (iff_of_false hi hj)
      rw [← gateAvg_swap e]
      exact gate_split hq (swapGate e) C hL hk hR hj hi

/-- A gate maps the cone to itself. -/
theorem BlockCone.gate (hq : 1 < q) (e : Gate n) {k : ℕ} {f : Config n → ℝ} (h : BlockCone q k f) :
    BlockCone q k (gateAvg q e f) := by
  induction h with
  | mk C L hL hk => exact gate_signedProd hq e C hL hk
  | add _ _ ihf ihg =>
    rw [map_add]
    exact BlockCone.add ihf ihg
  | smul c hc _ ihf =>
    rw [map_smul]
    exact BlockCone.smul c hc ihf

end BlockEquilibration.Collision.BlockRules

end
