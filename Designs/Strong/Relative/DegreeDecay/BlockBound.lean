import Designs.Strong.Relative.DegreeDecay.BlockForm

/-!
# From eigenvectors of the Casimir operator to all operators

Two consequences of the bound `IntervalDecay q C a b` for eigenvectors of the Casimir operator of an interval.

## Main results

* **`hsRe_blockForm_sandwich_le`**: the hypothesis of `hsRe_chainLayerTwirl_le_of_blocks` for the maps `blockForm`;
* **`hsRe_chainLayerTwirl_le_short`**: the two layers of a whole chain on traceless operators, a bound that is useful
  for short chains.

Both proofs bound the eigenvalues of a symmetric map. The maps `blockForm`, the Casimir operator, the Haar average and
the two layers of one interval commute with each other (`comm_intervalSandwich`, `regionCas_blockForm_comm`,
`regionTwirl_blockForm_comm`), so it is enough to look at joint eigenvectors.
-/

open Matrix

noncomputable section

namespace StrongKDesign

open Rqc Rqc.Weingarten
open PathGap (Op edgeTwirlL layerTwirlL)

/-! ## The maps of one interval commute -/

section Commute

variable {n q j : ℕ}

/-- A map that commutes with the averages over the edges inside an interval commutes with `T = L₀' L₁' L₀'`. -/
theorem comm_intervalSandwich {G : Op n q j →ₗ[ℂ] Op n q j} {a b : ℕ}
    (hG : ∀ e : Fin (n - 1), a ≤ e.1 → e.1 + 1 < b → ∀ X, G (edgeTwirlL q j e X) = edgeTwirlL q j e (G X))
    (X : Op n q j) : G (intervalSandwich q j n a b X) = intervalSandwich q j n a b (G X) := by
  have h : ∀ r Y, G (intervalLayer q j n a b r Y) = intervalLayer q j n a b r (G Y) := fun r Y =>
    comm_listComp (fun e he Z => hG e (mem_intervalGates.1 he).2.1 (mem_intervalGates.1 he).2.2 Z) Y
  rw [intervalSandwich_apply, h, h, h, intervalSandwich_apply]

/-- `T = L₀' L₁' L₀'` is symmetric. -/
theorem trace_intervalSandwich (q j n a b : ℕ) (X Y : Op n q j) :
    ((intervalSandwich q j n a b X)ᴴ * Y).trace = (Xᴴ * intervalSandwich q j n a b Y).trace := by
  rw [intervalSandwich_apply, intervalSandwich_apply, (isHSProjection_intervalLayer q j n a b 0).trace_symm,
    (isHSProjection_intervalLayer q j n a b 1).trace_symm, (isHSProjection_intervalLayer q j n a b 0).trace_symm]

/-- `⟨X, T X⟩ ≤ ⟨X, X⟩`. -/
theorem hsRe_intervalSandwich_le_self (q j n a b : ℕ) (X : Op n q j) :
    hsRe X (intervalSandwich q j n a b X) ≤ hsRe X X := by
  have h0 := isHSProjection_intervalLayer q j n a b 0
  have h1 := isHSProjection_intervalLayer q j n a b 1
  rw [hsRe_intervalSandwich_eq, hsRe_proj_self h1]
  refine (hsRe_proj_le h1 _).trans ?_
  rw [hsRe_proj_self h0]
  exact hsRe_proj_le h0 X

/-- The Casimir operator of a set of sites commutes with the Haar average over these sites. -/
theorem regionCas_regionTwirl_comm (S : Finset (Fin n)) (X : Op n q j) :
    regionCas (splitReg S q) (PathGap.regionTwirl q j S X) =
      PathGap.regionTwirl q j S (regionCas (splitReg S q) X) := by
  rw [← regionCopiesTwirl_splitReg]
  exact regionCas_regionCopiesTwirl_comm _ X

/-- `blockForm` commutes with the Casimir operator of its interval. -/
theorem regionCas_blockForm_comm (a b : ℕ) (X : Op n q j) :
    regionCas (splitReg (chainInterval n a b) q) (blockForm q j n a b X) =
      blockForm q j n a b (regionCas (splitReg (chainInterval n a b) q) X) := by
  simp only [blockForm_apply, map_add, map_smul, map_sub, regionCas_regionTwirl_comm]

/-- `blockForm` commutes with the Haar average over its interval. -/
theorem regionTwirl_blockForm_comm (a b : ℕ) (X : Op n q j) :
    PathGap.regionTwirl q j (chainInterval n a b) (blockForm q j n a b X) =
      blockForm q j n a b (PathGap.regionTwirl q j (chainInterval n a b) X) := by
  simp only [blockForm_apply, map_add, map_smul, map_sub, regionCas_regionTwirl_comm]

/-- The eigenvalue of an eigenvector of the Casimir operator of an interval of `m` sites is `q^m v` with
`0 ≤ v ≤ 2 j + 2 j (j - 1) / q^m`. -/
theorem exists_eigenvalue_regionCas (hq : 2 ≤ q) {s m : ℕ} (hsm : s + m ≤ n) {L : ℝ} {X : Op n q j} (hX : X ≠ 0)
    (hL : regionCas (splitReg (chainInterval n s (s + m)) q) X = (L : ℂ) • X) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 2 * j + 2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ m ∧
      regionCas (splitReg (chainInterval n s (s + m)) q) X = (((q : ℝ) ^ m * v : ℝ) : ℂ) • X := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hN : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hpos := hsRe_self_pos hX
  have h0 := hsRe_regionCas_nonneg (splitReg (chainInterval n s (s + m)) q) X
  have h1 := hsRe_regionCas_le (splitReg (chainInterval n s (s + m)) q) X
  rw [hL, hsRe_smul_right] at h0 h1
  rw [card_SiteReg, card_chainInterval hsm, Nat.add_sub_cancel_left, Nat.cast_pow] at h1
  have h2 := le_of_mul_le_mul_right h1 hpos
  refine ⟨L / (q : ℝ) ^ m, div_nonneg (nonneg_of_mul_nonneg_left h0 hpos) hN.le, ?_, ?_⟩
  · rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    exact h2
  · rw [mul_div_cancel₀ _ hN.ne', hL]

end Commute

/-! ## The bound for the block forms -/

/-- The scalar inequality for one eigenvalue: `(v / 2 + 2 j (j - 1) / N) min(1, K (1 + v)^(-b))` is at most
`K (1 + 3 j)^(1 - b) + 2 j² / N` for `0 ≤ v ≤ 3 j`. -/
theorem blockForm_scalar_le {K b v j N x y : ℝ} (hK : 0 ≤ K) (hb1 : b ≤ 1) (hv : 0 ≤ v) (hvj : v ≤ 3 * j)
    (hj : 1 ≤ j) (hN : 0 < N) (hy : 0 ≤ y) (h1 : x ≤ y) (h2 : x ≤ K * (1 + v) ^ (-b) * y) :
    (v / 2 + 2 * j * (j - 1) / N) * x ≤ (K * (1 + 3 * j) ^ (1 - b) + 2 * j ^ 2 / N) * y := by
  have hv1 : 0 < 1 + v := by linarith only [hv]
  have h3 : v / 2 * (1 + v) ^ (-b) ≤ (1 + 3 * j) ^ (1 - b) := by
    calc v / 2 * (1 + v) ^ (-b) ≤ (1 + v) * (1 + v) ^ (-b) :=
          mul_le_mul_of_nonneg_right (by linarith only [hv]) (Real.rpow_nonneg hv1.le _)
      _ = (1 + v) ^ (1 - b) := by rw [sub_eq_add_neg, Real.rpow_add hv1, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow hv1.le (by linarith only [hvj]) (by linarith only [hb1])
  have h4 : v / 2 * x ≤ K * (1 + 3 * j) ^ (1 - b) * y := by
    calc v / 2 * x ≤ v / 2 * (K * (1 + v) ^ (-b) * y) := mul_le_mul_of_nonneg_left h2 (by linarith only [hv])
      _ = K * (v / 2 * (1 + v) ^ (-b)) * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hK) hy
  have hj0 : 0 ≤ j - 1 := by linarith only [hj]
  have h5 : 2 * j * (j - 1) / N * x ≤ 2 * j ^ 2 / N * y := by
    calc 2 * j * (j - 1) / N * x ≤ 2 * j * (j - 1) / N * y := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith only [hj]) hN.le) hy
  linarith only [h4, h5]

/-- **The product of `blockForm` with the two layers inside an interval of `m` sites.** Under `IntervalDecay q C a b`,
`⟨X, D T X⟩ ≤ (C q^(a m) (1 + 3 j)^(1 - b) + 2 j² / q^m) ⟨X, X - F X⟩` for all `X`, if `32 j ≤ q^m`. Here `D` is
`blockForm`, `T = L₀ L₁ L₀` for the layers inside the interval, and `F` is the Haar average over the interval. -/
theorem hsRe_blockForm_sandwich_le {q : ℕ} (hq : 2 ≤ q) {C a b : ℝ} (hC : 0 ≤ C) (hb1 : b ≤ 1)
    (hdec : IntervalDecay q C a b) {n j s m : ℕ} (hs : Even s) (hm : 2 ≤ m) (hsm : s + m ≤ n) (hj : 1 ≤ j)
    (hN : 32 * j ≤ q ^ m) (X : Op n q j) :
    hsRe X (blockForm q j n s (s + m) (intervalSandwich q j n s (s + m) X)) ≤
      (C * ((q : ℝ) ^ m) ^ a * (1 + 3 * j) ^ (1 - b) + 2 * j ^ 2 / (q : ℝ) ^ m) *
        hsRe X (X - PathGap.regionTwirl q j (chainInterval n s (s + m)) X) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hNpos : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hN' : 32 * (j : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast hN
  set c : ℝ := C * ((q : ℝ) ^ m) ^ a * (1 + 3 * j) ^ (1 - b) + 2 * j ^ 2 / (q : ℝ) ^ m with hc
  set D := blockForm q j n s (s + m) with hD
  set T := intervalSandwich q j n s (s + m) with hT
  set F := PathGap.regionTwirl q j (chainInterval n s (s + m)) with hF
  set R : Op n q j →ₗ[ℂ] Op n q j := regionCas (splitReg (chainInterval n s (s + m)) q) with hR
  have hFp : IsHSProjection F := PathGap.isHSProjection_regionTwirl q j _
  have hDs : ∀ Y Z, ((D Y)ᴴ * Z).trace = (Yᴴ * D Z).trace := trace_blockForm q j n s (s + m)
  have hTs : ∀ Y Z, ((T Y)ᴴ * Z).trace = (Yᴴ * T Z).trace := trace_intervalSandwich q j n s (s + m)
  have hDT : ∀ Y, D (T Y) = T (D Y) :=
    comm_intervalSandwich fun e h1 h2 Y => blockForm_edgeTwirlL_comm hsm (Or.inl ⟨h1, h2⟩) Y
  have hFT : ∀ Y, F (T Y) = T (F Y) :=
    comm_intervalSandwich fun e h1 h2 Y => edgeTwirlL_regionTwirl_comm hsm (Or.inl ⟨h1, h2⟩) Y
  have hRT : ∀ Y, R (T Y) = T (R Y) :=
    comm_intervalSandwich fun e h1 h2 Y => regionCas_edgeTwirlL_comm (Or.inl ⟨h1, h2⟩) Y
  have hRD : ∀ Y, R (D Y) = D (R Y) := regionCas_blockForm_comm s (s + m)
  have hFD : ∀ Y, F (D Y) = D (F Y) := regionTwirl_blockForm_comm s (s + m)
  have hRF : ∀ Y, R (F Y) = F (R Y) := regionCas_regionTwirl_comm _
  -- the map `D T - c (1 - F)`
  let M : Op n q j →ₗ[ℂ] Op n q j := D ∘ₗ T - (c : ℂ) • (LinearMap.id - F)
  have hM : ∀ Y, M Y = D (T Y) - (c : ℂ) • (Y - F Y) := fun _ => rfl
  have hMs : ∀ Y Z, ((M Y)ᴴ * Z).trace = (Yᴴ * M Z).trace := fun Y Z => by
    simp only [hM, conjTranspose_sub, conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hDs, hTs, hFp.trace_symm, Complex.star_def,
      Complex.conj_ofReal, hDT]
  have hMR : ∀ Y, M (R Y) = R (M Y) := fun Y => by
    rw [hM, hM, map_sub, map_smul, map_sub, hRD, hRT, hRF]
  have hMF : ∀ Y, M (F Y) = F (M Y) := fun Y => by
    rw [hM, hM, map_sub, map_smul, map_sub, hFD, hFT]
  have hMX : ∀ Y, hsRe Y (M Y) = hsRe Y (D (T Y)) - c * hsRe Y (Y - F Y) := fun Y => by
    rw [hM, hsRe_sub_right, hsRe_smul_right]
  have key : hsRe X (M X) ≤ 0 * hsRe X X := by
    refine hsRe_le_of_eigenvalue_le hMs (fun x Y hY0 hY => ?_) X
    obtain ⟨L, Z, -, hZ0, hZM, hZR⟩ := exists_joint_eigenvector (A := M) (B := R) hMR (trace_regionCas _) (W := ⊤)
      (fun _ _ => Submodule.mem_top) Submodule.mem_top hY0 hY
    obtain ⟨u, W, hWR', hW0, hWM, hWF⟩ := exists_joint_eigenvector (A := M) (B := F) hMF hFp.trace_symm
      (W := Module.End.eigenspace R (L : ℂ))
      (fun V hV => by
        rw [Module.End.mem_eigenspace_iff] at hV ⊢
        rw [hRF, hV, map_smul])
      (Module.End.mem_eigenspace_iff.2 hZR) hZ0 hZM
    have hWR : R W = (L : ℂ) • W := Module.End.mem_eigenspace_iff.1 hWR'
    have hpos := hsRe_self_pos hW0
    -- it is enough to bound the quadratic form of `M` on `W`
    suffices h : hsRe W (D (T W)) - c * hsRe W (W - F W) ≤ 0 by
      rw [← hMX, hWM, hsRe_smul_right] at h
      exact nonpos_of_mul_nonpos_left h hpos
    have hDW : hsRe W (D (T W)) = hsRe (D W) (T W) := (congrArg Complex.re (hDs W (T W))).symm
    by_cases hu : u = 0
    · -- `F W = 0`
      have hFW : F W = 0 := by rw [hWF, hu, Complex.ofReal_zero, zero_smul]
      obtain ⟨v, hv0, hv1, hv⟩ := exists_eigenvalue_regionCas hq hsm hW0 hWR
      have hDv : D W = ((v / 2 + 2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ m : ℝ) : ℂ) • W := by
        have e1 : D W = ((1 / (2 * (q : ℝ) ^ (s + m - s)) : ℝ) : ℂ) • R W +
            ((2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (s + m - s) : ℝ) : ℂ) • (W - F W) := rfl
        rw [e1, hFW, sub_zero, hR, hv, smul_smul, ← add_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          Nat.add_sub_cancel_left]
        congr 3
        field_simp
      have hv3 : v ≤ 3 * j := by
        refine hv1.trans ?_
        have h1 : 2 * (j : ℝ) * ((j : ℝ) - 1) / (q : ℝ) ^ m ≤ j := by
          rw [div_le_iff₀ hNpos]
          nlinarith only [hN', hj1]
        linarith only [h1]
      rw [hDW, hDv, hsRe_smul_left, hFW, sub_zero, sub_nonpos]
      exact blockForm_scalar_le (mul_nonneg hC (Real.rpow_nonneg hNpos.le _)) hb1 hv0 hv3 hj1 hNpos hpos.le
        (hsRe_intervalSandwich_le_self q j n s (s + m) W) (hdec n j s m hs hm hsm v hv0 W hv)
    · -- `F W = W`
      have hFW : F W = W := by
        have h1 : (u : ℂ) • F W = (u : ℂ) • W := by rw [← map_smul, ← hWF, hFp.idem]
        exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hu) h1
      have hR0 : R W = 0 := regionCas_of_twirl_eq (by rw [regionCopiesTwirl_splitReg]; exact hFW)
      have hD0 : D W = 0 := by
        have e1 : D W = ((1 / (2 * (q : ℝ) ^ (s + m - s)) : ℝ) : ℂ) • R W +
            ((2 * j * ((j : ℝ) - 1) / (q : ℝ) ^ (s + m - s) : ℝ) : ℂ) • (W - F W) := rfl
        rw [e1, hFW, hR0, sub_self, smul_zero, smul_zero, add_zero]
      rw [hDW, hD0, hFW, sub_self]
      simp [hsRe]
  rw [hMX, zero_mul] at key
  linarith only [key]

/-! ## Two layers of the whole chain -/

/-- For the interval of all sites, the averages over the gates inside the interval are the two layers of the chain. -/
theorem intervalLayer_zero_self (q j n r : ℕ) : intervalLayer q j n 0 n r = layerTwirlL q j n r := by
  rw [intervalLayer, layerTwirlL]
  congr 1
  refine List.filter_congr fun i _ => ?_
  have h : i.1 + 1 < n := by omega
  simp [h]

/-- **Two layers of a whole chain on traceless operators.** Under `IntervalDecay q C a b`,
`‖L₀ L₁ X‖² ≤ C q^(a n) (1 + j)^(-b) ‖X‖²` for traceless `X` on `j` copies: the normalised Casimir operator of the chain
is at least `j` on traceless operators. -/
theorem hsRe_chainLayerTwirl_le_short {q : ℕ} (hq : 2 ≤ q) {C a b : ℝ} (hC : 0 ≤ C) (hb0 : 0 ≤ b)
    (hdec : IntervalDecay q C a b) {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) {X : Op n q j} (hX : IsTracelessR X) :
    hsRe (chainLayerTwirl q j n 0 (chainLayerTwirl q j n 1 X)) (chainLayerTwirl q j n 0 (chainLayerTwirl q j n 1 X)) ≤
      C * ((q : ℝ) ^ n) ^ a * (1 + j) ^ (-b) * hsRe X X := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hNpos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hj0 : (0 : ℝ) < 1 + j := by positivity
  set K : ℝ := C * ((q : ℝ) ^ n) ^ a with hK
  have hK0 : 0 ≤ K := mul_nonneg hC (Real.rpow_nonneg hNpos.le _)
  have h0 := PathGap.isHSProjection_layerTwirlL q j n 0
  have h1 := PathGap.isHSProjection_layerTwirlL q j n 1
  have hS : ∀ r, ∀ Y ∈ tracelessOps q j n, layerTwirlL q j n r Y ∈ tracelessOps q j n :=
    layerTwirlL_mem fun e _ hY => edgeTwirlL_mem_tracelessOps e hY
  have hT : intervalSandwich q j n 0 n = layerTwirlL q j n 0 ∘ₗ layerTwirlL q j n 1 ∘ₗ layerTwirlL q j n 0 := by
    rw [intervalSandwich, intervalLayer_zero_self, intervalLayer_zero_self]
  have hTS : ∀ Y ∈ tracelessOps q j n, intervalSandwich q j n 0 n Y ∈ tracelessOps q j n := fun Y hY => by
    rw [hT]
    exact hS 0 _ (hS 1 _ (hS 0 _ hY))
  have hRT : ∀ Y : Op n q j, regionCas (splitReg (chainInterval n 0 n) q) (intervalSandwich q j n 0 n Y) =
      intervalSandwich q j n 0 n (regionCas (splitReg (chainInterval n 0 n) q) Y) :=
    comm_intervalSandwich fun e h1 h2 Y => regionCas_edgeTwirlL_comm (Or.inl ⟨h1, h2⟩) Y
  have hcard : Fintype.card (SiteReg (chainInterval n 0 n) q) = (q : ℝ) ^ n := by
    rw [card_SiteReg, card_chainInterval le_rfl, Nat.sub_zero, Nat.cast_pow]
  have : NeZero q := ⟨by omega⟩
  have : IsEmpty {i : Fin n // i ∉ chainInterval n 0 n} :=
    ⟨fun i => i.2 (mem_chainInterval.2 ⟨Nat.zero_le _, i.1.2⟩)⟩
  have hdec' := fun v hv => hdec n j 0 n Even.zero hn (by omega) v hv
  rw [zero_add] at hdec'
  have key : ∀ Y ∈ tracelessOps q j n,
      hsRe (layerTwirlL q j n 1 (layerTwirlL q j n 0 Y)) (layerTwirlL q j n 1 (layerTwirlL q j n 0 Y)) ≤
        K * (1 + j) ^ (-b) * hsRe Y Y := by
    intro Y hY
    rw [← hsRe_sandwich_eq h0 h1]
    have h2 := hsRe_le_of_eigenvalue_le_on (T := intervalSandwich q j n 0 n) (trace_intervalSandwich q j n 0 n)
      (S := tracelessOps q j n) hTS (C := K * (1 + j) ^ (-b)) (fun lam Z hZ hZ0 hlam => ?_) hY
    · rwa [hT] at h2
    obtain ⟨L, W, hW, hW0, hWT, hWR⟩ := exists_joint_eigenvector
      (B := regionCas (splitReg (chainInterval n 0 n) q)) (fun V => (hRT V).symm) (trace_regionCas _)
      (fun V hV => IsTraceless.regionCas (mem_tracelessOps.1 hV) _) hZ hZ0 hlam
    have hWR' : regionCas (splitReg (chainInterval n 0 n) q) W = (((q : ℝ) ^ n * (L / (q : ℝ) ^ n) : ℝ) : ℂ) • W := by
      rw [mul_div_cancel₀ _ hNpos.ne', hWR]
    have hv : (j : ℝ) ≤ L / (q : ℝ) ^ n := by
      refine le_of_V_eigenvector (splitReg (chainInterval n 0 n) q) (mem_tracelessOps.1 hW) hW0
        ((copiesAction_V_vecE_eq_smul_iff _ _ _).2 ?_)
      rw [hWR', hcard]
    have h3 := hdec' _ ((Nat.cast_nonneg j).trans hv) W hWR'
    rw [hWT, hsRe_smul_right] at h3
    refine (le_of_mul_le_mul_right h3 (hsRe_self_pos hW0)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact Real.rpow_le_rpow_of_nonpos hj0 (by linarith only [hv]) (by linarith only [hb0])
  simp only [chainLayerTwirl_eq_layerTwirlL]
  exact hsRe_comp_swap_le h1 h0 (hS 1) (hS 0) key (mem_tracelessOps.2 hX)

end StrongKDesign

end
