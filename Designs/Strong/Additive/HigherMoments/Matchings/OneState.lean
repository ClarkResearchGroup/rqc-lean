import Designs.Strong.Additive.HigherMoments.Matchings.SetAverages
import Designs.KCopies.Step3RegionsToAll.Chain
import Designs.KCopies.Step2GatesToRegion.OneSweep
import Designs.Strong.Additive.HigherMoments.Sweeps.Ordinary
import Designs.Graphs.BlockFamily

/-!
# Static bounds for random matchings

`y = staticY p p' α B ρ = (n / B) · avg_{|A| = 3B} D(ρ ‖ F_A ρ)`. For `p + p' ≤ k`, `pfW q k ≤ B` and `3 B ≤ n`:

* **`Drel_haarCE_le_two_mul_staticY`**: `D(ρ‖Eρ) ≤ 2 y` (and `Drel_haarCE_le_two_mul_staticYH` with the Haar twirls,
  in the ordinary sectors);
* `staticY_le`: `y ≤ 6 n k log q`;
* **`permAvg_staticY_le`**: after one uniform matching layer,
  `E y(ρ_σ) ≤ staticC q γ · k · B · (D(ρ‖Eρ) − E D(ρ_σ‖Eρ)) + E z(ρ_σ)`, `z = staticZ`, the part
  `(n / B) avg_A D(E_A ρ‖F_A ρ)`; `permAvg_staticYH_le` is the same with the Haar twirls and no last term;
* `matchAvg_staticY_succ_le`, `matchAvg_staticYH_succ_le`: the same along a history of layers;
* `setAvg_two_le_staticY`: a uniform pair of sites, `avg_{|U| = 2} D(ρ‖F_U ρ) ≤ (B / n) y`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-- The constant of the one-layer bound. -/
def staticC (q : ℕ) (γ : ℝ) : ℝ := 1458 * locC q γ

theorem staticC_nonneg {q : ℕ} (hq : 1 ≤ q) (γ : ℝ) : 0 ≤ staticC q γ :=
  mul_nonneg (by norm_num) (locC_nonneg hq γ)

variable {n q k p p' B : ℕ} {γ : ℝ} {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Nonnegativity, monotonicity, position sets -/

theorem Drel_latIndepCE_nonneg' {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) (A : Finset (Fin n)) : 0 ≤ Rqc.Drel ρ (latIndepCE p p' α A ρ) := by
  have hE := isCondExp_latIndepCE (q := q) p p' α A
  exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)

theorem Drel_latIndepCE_mono_static (hq : 1 ≤ q) {S T : Finset (Fin n)} (hST : S ⊆ T)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (latIndepCE p p' α S ρ) ≤ Rqc.Drel ρ (latIndepCE p p' α T ρ) := by
  have hS := isCondExp_latIndepCE (q := q) p p' α S
  have hT := isCondExp_latIndepCE (q := q) p p' α T
  have h := hS.Drel_chain' ρ (latIndepCE p p' α T ρ)
  rw [latIndepCE_latIndepCE_of_subset p p' α hq hST] at h
  have h0 := Rqc.Drel_nonneg (hS.posDef hρ).posSemidef (hT.posDef hρ) (by rw [hS.trace]; exact htr)
    (by rw [hT.trace]; exact htr)
  linarith

theorem pathSitesV_eq_map_refl (v : Fin n ≃ Fin n) (a b : ℕ) :
    pathSitesV v a b = (pathSitesV (Equiv.refl (Fin n)) a b).map v.toEmbedding := by
  unfold pathSitesV
  rw [Finset.map_map]
  rfl

theorem card_pathSitesV_le (v : Fin n ≃ Fin n) (a b : ℕ) : (pathSitesV v a b).card ≤ b - a := by
  unfold pathSitesV
  rw [Finset.card_map, Finset.card_attachFin, Nat.card_Ico]
  omega

/-! ## The chain against uniform sets -/

/-- Averaging the block chain over a uniform order of the sites: if `f` is monotone and nonnegative and
`x ≤ 2 Σ_s f(block s of v)` for every order `v`, then `x ≤ 2 (n / B) avg_{|A| = 3B} f(A)`. -/
theorem le_two_mul_setAvg_of_blocks (hB : 1 ≤ B) (hn : 3 * B ≤ n) {f : Finset (Fin n) → ℝ} {x : ℝ}
    (hf0 : ∀ A, 0 ≤ f A) (hmono : ∀ S T : Finset (Fin n), S ⊆ T → f S ≤ f T)
    (h : ∀ v : Fin n ≃ Fin n, x ≤ 2 * ∑ s ∈ Finset.range (ivN n B), f (pathSitesV v (ivLo B s) (ivHi n B s))) :
    x ≤ 2 * ((n : ℝ) / B * setAvg n (3 * B) f) := by
  have h2 : 2 * B ≤ n := by omega
  have hJ : ∀ s, ∃ J : Finset (Fin n), J.card = 3 * B ∧
      (s < ivN n B → pathSitesV (Equiv.refl (Fin n)) (ivLo B s) (ivHi n B s) ⊆ J) := by
    intro s
    by_cases hs : s < ivN n B
    · have hc := card_pathSitesV_le (Equiv.refl (Fin n)) (ivLo B s) (ivHi n B s)
      have hlt := ivHi_sub_ivLo_lt hB h2 hs
      obtain ⟨J, h1, -, h3⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (pathSitesV (Equiv.refl (Fin n)) (ivLo B s) (ivHi n B s)))
        (n := 3 * B) (by omega) (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
      exact ⟨J, h3, fun _ => h1⟩
    · obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := 3 * B)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
      exact ⟨J, hJ, fun h => absurd h hs⟩
  choose J hJc hJs using hJ
  have hv : ∀ v : Equiv.Perm (Fin n), x ≤ 2 * ∑ s ∈ Finset.range (ivN n B), f ((J s).map v.toEmbedding) := by
    intro v
    refine (h v).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => hmono _ _ ?_) (by norm_num))
    rw [pathSitesV_eq_map_refl]
    exact Finset.map_subset_map.2 (hJs s (Finset.mem_range.1 hs))
  have h3 := permAvg_mono (n := n) hv
  rw [permAvg_const, permAvg_const_mul, permAvg_sum] at h3
  have h4 : ∑ s ∈ Finset.range (ivN n B), permAvg n (fun v => f ((J s).map v.toEmbedding)) =
      (ivN n B : ℝ) * setAvg n (3 * B) f := by
    rw [Finset.sum_congr rfl fun s _ => by rw [permAvg_map_eq_setAvg, hJc s], Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [h4] at h3
  have h5 : (ivN n B : ℝ) ≤ (n : ℝ) / B := by
    refine le_trans ?_ Nat.cast_div_le
    exact_mod_cast Nat.sub_le _ _
  exact h3.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h5 (setAvg_nonneg fun A _ => hf0 A)) (by norm_num))

/-- **The global entropy is at most twice `y`** (estimate (11.3)). -/
theorem Drel_haarCE_le_two_mul_staticY (hq : 2 ≤ q) (hpk : p + p' ≤ k) (hB : pfW q k ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 * staticY p p' α B ρ := by
  have h5 : 5 ≤ pfW q k := le_max_left _ _
  refine le_two_mul_setAvg_of_blocks (by omega) hn (Drel_latIndepCE_nonneg' hρ htr)
    (fun S T h => Drel_latIndepCE_mono_static (by omega) h hρ htr) fun v => ?_
  exact Drel_haarCE_le_two_mul_blocks p p' α hq hpk v hB (by omega) hρ htr

/-- The same in the ordinary sectors, with the Haar twirls of the sets. -/
theorem Drel_haarCE_le_two_mul_staticYH (hq : 2 ≤ q) (hs : p = 0 ∨ p' = 0) (hpk : p + p' ≤ k)
    (hB : pfW q k ≤ B) (hn : 3 * B ≤ n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef)
    (htr : ρ.trace.re = 1) : Rqc.Drel ρ (haarCE p p' α ρ) ≤ 2 * staticYH p p' α B ρ := by
  have h5 : 5 ≤ pfW q k := le_max_left _ _
  refine le_two_mul_setAvg_of_blocks (by omega) hn (fun A => ?_)
    (fun S T h => Drel_regionCE_mono_sharp (by omega) h hρ htr) fun v => ?_
  · have hE := isCondExp_regionCE (n := n) (q := q) p p' α A
    exact Rqc.Drel_nonneg hρ.posSemidef (hE.posDef hρ) htr (by rw [hE.trace]; exact htr)
  · rw [haarCE_eq_regionCE_univ]
    exact Drel_regionCE_univ_le_two_mul_blocks (hq := hq) (hs := hs) (hpk := hpk) (v := v) (M := B) (hM := hB)
      (hn := by omega) (hρ := hρ) (htr := htr)

/-- `y ≤ 6 n k log q`. -/
theorem staticY_le (hq : 1 ≤ q) (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    staticY p p' α B ρ ≤ 6 * n * k * Real.log q := by
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have h : setAvg n (3 * B) (fun A => Rqc.Drel ρ (latIndepCE p p' α A ρ)) ≤ 6 * B * k * Real.log q := by
    refine setAvg_le_const hn fun A hA => ?_
    have hE := isCondExp_latIndepCE (q := q) p p' α A
    have hC : (0 : ℝ) < (((q ^ A.card : ℕ) : ℝ) ^ (2 * (p + p'))) :=
      pow_pos (by exact_mod_cast Nat.pow_pos hq) _
    refine (Rqc.Drel_le_log hρ (hE.posDef hρ) htr hC
      (posSemidef_smul_latIndepCE_sub A hρ.posSemidef)).trans ?_
    rw [Real.log_pow, Nat.cast_pow, Real.log_pow, hA]
    have hk : ((p : ℝ) + p') ≤ k := by exact_mod_cast hpk
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk (show (0 : ℝ) ≤ 6 * B * Real.log q by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- **A uniform pair of sites**: `avg_{|U| = 2} D(ρ‖F_U ρ) ≤ (B / n) y`. -/
theorem setAvg_two_le_staticY (hq : 1 ≤ q) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    setAvg n 2 (fun U => Rqc.Drel ρ (latIndepCE p p' α U ρ)) ≤ (B : ℝ) / n * staticY p p' α B ρ := by
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := 3 * B)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
  obtain ⟨U, hUJ, hU⟩ := Finset.exists_subset_card_eq (s := J) (n := 2) (by omega)
  have h : permAvg n (fun v => Rqc.Drel ρ (latIndepCE p p' α (U.map v.toEmbedding) ρ)) ≤
      permAvg n (fun v => Rqc.Drel ρ (latIndepCE p p' α (J.map v.toEmbedding) ρ)) :=
    permAvg_mono fun v => Drel_latIndepCE_mono_static hq (Finset.map_subset_map.2 hUJ) hρ htr
  rw [permAvg_map_eq_setAvg U fun A => Rqc.Drel ρ (latIndepCE p p' α A ρ),
    permAvg_map_eq_setAvg J fun A => Rqc.Drel ρ (latIndepCE p p' α A ρ), hU, hJ] at h
  refine h.trans (le_of_eq ?_)
  unfold staticY
  field_simp

/-! ## One layer -/

/-- The edge of a random position pair, after a random layer: the average defect is at most `162 / n` times the
average entropy production. -/
theorem permAvg_qjs_posEdge_le (hn : 2 ≤ n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (g : Edge n) :
    permAvg n (fun σ => permAvg n fun v => Rqc.qjs (chanList p p' α (matchLayer σ) ρ)
        (gateCE p p' α (posEdge v g) (chanList p p' α (matchLayer σ) ρ))) ≤
      162 / n * permAvg n (fun σ => Rqc.Drel ρ (haarCE p p' α ρ) -
        Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set f : Equiv.Perm (Fin n) → Edge n → ℝ := fun σ e => Rqc.qjs (chanList p p' α (matchLayer σ) ρ)
    (gateCE p p' α e (chanList p p' α (matchLayer σ) ρ)) with hf
  set Δ : Equiv.Perm (Fin n) → ℝ := fun σ => Rqc.Drel ρ (haarCE p p' α ρ) -
    Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ) with hΔ
  have h1 : ∀ σ, ∑ v : Equiv.Perm (Fin n), f σ (posEdge v g) =
      ∑ τ : Equiv.Perm (Fin n), f σ (posEdge σ (posEdge τ g)) := fun σ =>
    (Equiv.sum_comp (Equiv.mulLeft σ) fun v => f σ (posEdge v g)).symm
  have h2 : ∀ τ : Equiv.Perm (Fin n), ∑ σ, f σ (posEdge σ (posEdge τ g)) ≤ 162 / n * ∑ σ, Δ σ := by
    intro τ
    have h := matching_edge_compare_qjs (p := p) (p' := p') (α := α) hρ htr (posEdge τ g)
    rw [div_mul_eq_mul_div, le_div_iff₀ hnR, mul_comm]
    exact h
  have h3 : ∑ σ : Equiv.Perm (Fin n), ∑ v : Equiv.Perm (Fin n), f σ (posEdge v g) ≤
      (n.factorial : ℝ) * (162 / n * ∑ σ, Δ σ) := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun τ _ => h2 τ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  show permAvg n (fun σ => permAvg n fun v => f σ (posEdge v g)) ≤ 162 / n * permAvg n Δ
  unfold permAvg
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (Nat.cast_nonneg _)))
    (inv_nonneg.2 (Nat.cast_nonneg _))).trans (le_of_eq ?_)
  field_simp

/-- **The Haar twirls of uniform sets after one layer**:
`E (n / B) avg_A D(ρ_σ‖E_A ρ_σ) ≤ staticC · k · B · (D(ρ‖Eρ) − E D(ρ_σ‖Eρ))`. -/
theorem permAvg_staticYH_le (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    permAvg n (fun σ => staticYH p p' α B (chanList p p' α (matchLayer σ) ρ)) ≤
      staticC q γ * k * B * (Rqc.Drel ρ (haarCE p p' α ρ) -
        permAvg n (fun σ => Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ))) := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hlc := locC_nonneg hq γ
  set Δ := permAvg n (fun σ => Rqc.Drel ρ (haarCE p p' α ρ) -
    Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ)) with hΔ
  have hΔ' : Δ = Rqc.Drel ρ (haarCE p p' α ρ) -
      permAvg n (fun σ => Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ)) := by
    rw [hΔ, permAvg_sub, permAvg_const]
  have hΔ0 : 0 ≤ Δ := by
    have h0 : permAvg n (fun _ => (0 : ℝ)) ≤ Δ := permAvg_mono fun σ => by
      have h := Drel_haarCE_chanList_le (p := p) (p' := p') (α := α) (matchLayer σ) hρ.posSemidef htr
      rw [haarCE_chanList] at h
      linarith
    rwa [permAvg_const] at h0
  rw [← hΔ']
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := 3 * B)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
  obtain ⟨j0, hj0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  set T := J.erase j0 with hT
  have hTc : T.card = 3 * B - 1 := by rw [hT, Finset.card_erase_of_mem hj0, hJ]
  have hne : ∀ j ∈ T, j0 ≠ j := fun j hj => (Finset.ne_of_mem_erase hj).symm
  -- one set, one order
  set c : ℝ := locC q γ * k * (3 * B) with hc
  have hc0 : 0 ≤ c := by positivity
  set Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Fin n → ℝ := fun σ v j =>
    edgeQJS p p' α (chanList p p' α (matchLayer σ) ρ) s(v j0, v j) with hQ
  have hone : ∀ σ v : Equiv.Perm (Fin n),
      Rqc.Drel (chanList p p' α (matchLayer σ) ρ)
        (regionCE p p' α (J.map v.toEmbedding) (chanList p p' α (matchLayer σ) ρ)) ≤ c * ∑ j ∈ T, Q σ v j := by
    intro σ v
    set τ := chanList p p' α (matchLayer σ) ρ with hτ
    have hτpd : τ.PosDef := posDef_chanList p p' α _ hρ
    have hstar := connOn_star (n := n) (c := v j0) (T := T.map v.toEmbedding)
      (Finset.Nonempty.map (Finset.card_pos.1 (by omega)))
      (fun w hw => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hw
        exact fun h => hne j hj (v.injective h))
    have hU : insert (v j0) (T.map v.toEmbedding) = J.map v.toEmbedding := by
      conv_rhs => rw [← Finset.insert_erase hj0, ← hT, Finset.map_insert]
      rfl
    rw [hU] at hstar
    have h := Drel_regionCE_le_sum_qjs p p' α hq hγ hgap hr hpk hstar
      (Finset.Nonempty.image (Finset.Nonempty.map (Finset.card_pos.1 (by omega))) _) hτpd
    rw [Finset.card_map, hJ, Finset.sum_image (fun a _ b _ h => Sym2.congr_right.1 h), Finset.sum_map] at h
    push_cast at h
    exact h
  -- average over the order and over the layer
  have hQg : ∀ j ∈ T, permAvg n (fun σ => permAvg n fun v => Q σ v j) ≤ 162 / n * Δ := by
    intro j hj
    have h := permAvg_qjs_posEdge_le (α := α) (p := p) (p' := p') hn2 hρ htr ⟨(j0, j), hne j hj⟩
    have key : ∀ σ v : Equiv.Perm (Fin n), Q σ v j = Rqc.qjs (chanList p p' α (matchLayer σ) ρ)
        (gateCE p p' α (posEdge v ⟨(j0, j), hne j hj⟩) (chanList p p' α (matchLayer σ) ρ)) := by
      intro σ v
      have e : s(v j0, v j) = edgeSym (posEdge v ⟨(j0, j), hne j hj⟩) := rfl
      simp only [hQ, edgeQJS, e, edgeCE_edgeSym]
    simp only [key]
    exact h
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      setAvg n (3 * B) (fun A => Rqc.Drel (chanList p p' α (matchLayer σ) ρ)
        (regionCE p p' α A (chanList p p' α (matchLayer σ) ρ))) ≤
        c * ∑ j ∈ T, permAvg n (fun v => Q σ v j) := by
    intro σ
    rw [← hJ, ← permAvg_map_eq_setAvg J fun A => Rqc.Drel (chanList p p' α (matchLayer σ) ρ)
      (regionCE p p' α A (chanList p p' α (matchLayer σ) ρ))]
    refine (permAvg_mono (hone σ)).trans (le_of_eq ?_)
    rw [permAvg_const_mul, permAvg_sum]
  have htot : permAvg n (fun σ => setAvg n (3 * B) fun A => Rqc.Drel (chanList p p' α (matchLayer σ) ρ)
        (regionCE p p' α A (chanList p p' α (matchLayer σ) ρ))) ≤ c * (((3 * B - 1 : ℕ) : ℝ) * (162 / n * Δ)) := by
    refine (permAvg_mono hσ).trans ?_
    rw [permAvg_const_mul, permAvg_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hQg).trans (le_of_eq ?_)) hc0
    rw [Finset.sum_const, hTc, nsmul_eq_mul]
  unfold staticYH
  rw [permAvg_const_mul]
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans ?_
  have hcast : (((3 * B - 1 : ℕ)) : ℝ) ≤ 3 * B := by
    have : 3 * B - 1 ≤ 3 * B := by omega
    exact_mod_cast this
  have e : (n : ℝ) / B * (c * (((3 * B - 1 : ℕ) : ℝ) * (162 / n * Δ))) =
      (locC q γ * k * Δ * 486) * ((3 * B - 1 : ℕ) : ℝ) := by
    rw [hc]
    field_simp
    ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left hcast (by positivity)).trans (le_of_eq ?_)
  unfold staticC
  ring

/-- **One layer** (estimate (11.4)):
`E y(ρ_σ) ≤ staticC · k · B · (D(ρ‖Eρ) − E D(ρ_σ‖Eρ)) + E z(ρ_σ)`. -/
theorem permAvg_staticY_le (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    permAvg n (fun σ => staticY p p' α B (chanList p p' α (matchLayer σ) ρ)) ≤
      staticC q γ * k * B * (Rqc.Drel ρ (haarCE p p' α ρ) -
          permAvg n (fun σ => Rqc.Drel (chanList p p' α (matchLayer σ) ρ) (haarCE p p' α ρ))) +
        permAvg n (fun σ => staticZ p p' α B (chanList p p' α (matchLayer σ) ρ)) := by
  have hsplit : ∀ τ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      staticY p p' α B τ = staticYH p p' α B τ + staticZ p p' α B τ := by
    intro τ
    unfold staticY staticYH staticZ
    rw [← mul_add, ← setAvg_add]
    congr 2
    funext A
    exact Drel_latIndepCE_eq_add A τ
  simp only [hsplit]
  rw [permAvg_add]
  exact add_le_add (permAvg_staticYH_le hq hγ hgap hr hpk hB hn hρ htr) le_rfl

/-! ## Along a history -/

/-- `permAvg_staticYH_le` along a history of `s` layers. -/
theorem matchAvg_staticYH_succ_le (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (s : ℕ) :
    matchAvg n (s + 1) (fun l => staticYH p p' α B (chanList p p' α l ρ)) ≤
      staticC q γ * k * B *
        (matchAvg n s (fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ)) -
          matchAvg n (s + 1) (fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ))) := by
  rw [matchAvg_succ_right, matchAvg_succ_right, ← matchAvg_sub, ← matchAvg_const_mul]
  refine matchAvg_mono fun σ => ?_
  have h := permAvg_staticYH_le (B := B) hq hγ hgap hr hpk hB hn (posDef_chanList p p' α (matchSched σ) hρ)
    (by rw [trace_chanList]; exact htr)
  rw [haarCE_chanList] at h
  simp only [chanList_append]
  exact h

/-- `permAvg_staticY_le` along a history of `s` layers. -/
theorem matchAvg_staticY_succ_le (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) (s : ℕ) :
    matchAvg n (s + 1) (fun l => staticY p p' α B (chanList p p' α l ρ)) ≤
      staticC q γ * k * B *
        (matchAvg n s (fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ)) -
          matchAvg n (s + 1) (fun l => Rqc.Drel (chanList p p' α l ρ) (haarCE p p' α ρ))) +
        matchAvg n (s + 1) (fun l => staticZ p p' α B (chanList p p' α l ρ)) := by
  simp only [matchAvg_succ_right]
  rw [← matchAvg_sub, ← matchAvg_const_mul, ← matchAvg_add]
  refine matchAvg_mono fun σ => ?_
  have h := permAvg_staticY_le (B := B) hq hγ hgap hr hpk hB hn (posDef_chanList p p' α (matchSched σ) hρ)
    (by rw [trace_chanList]; exact htr)
  rw [haarCE_chanList] at h
  simp only [chanList_append]
  exact h

end StrongKDesign

end
