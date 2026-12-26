import Designs.Model.MinCutStatement
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.HsGap
import Designs.Strong.Additive.HigherMoments.RandomEdges.Law.PathConstants

/-!
# Random edges of a connected graph on small systems

On `n` sites every state of the sector `(p, p')`, `p + p' ≤ k`, satisfies `ρ ≤ q^{2nk} E ρ`. With the
Hilbert–Schmidt gap `mlGap` this gives accuracy `θ` after `O((E/c) (n + log (1/θ)))` gates, with a constant that
depends on `q`, `k` and the path gap only and without any assumption on the seed. For `n = O(log (1/θ))` the count is
`O((E/c) log (1/θ))`.

## Main results

* `posSemidef_smul_haarCE_sub`: `ρ ≤ R E ρ` for `ρ ⪰ 0` and `R ≥ q^{2n(p+p')}`.
* `secLeW_smallN`: `D(Φ^s ρ‖E Φ^s ρ) ≤ (1 − mlGap)^s · 2 R log R` with `R = q^{2nk}`, in every sector `p + p' ≤ k`.
* `aFwdLe_iidLawW_of_secLeW`: `SecLeW` at `2 θ²` in every sector with `p + p' ≤ k` gives
  `AFwdLe (iidLawW n q w T) k θ`.
* `aFwdLe_of_mlGap`: `s` gates with `mlGap · s ≥ 4 n k log q + 2 log (1/θ)` have parallel error at most `θ` in every sector
  `p + p' ≤ k`.
* `aFwdLe_smallN`: `s ≥ mlSmallC · (E/c) (n + log (1/θ))` gates have parallel error at most `θ` in every sector
  `p + p' ≤ k`; `aFwdLe_smallN_of_le`: the case `n ≤ B log (1/θ)`.
* `ml_le_log_of_le`: `n ≤ B (1 + log n + x)` and `x ≥ 1` imply `n ≤ 2 B (2 + log (2B)) x`.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ : ℝ}

/-! ## The parallel error from the sector bounds -/

section FromSectors

variable {θ : ℝ}

/-- `SecLeW` at `2 θ²` in every sector with `p + p' ≤ k` gives the parallel forward-moment bound. -/
theorem aFwdLe_iidLawW_of_secLeW {w : Edge n → ℝ} (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {T : ℕ}
    (hθ : 0 ≤ θ) (h : ∀ p p', p + p' ≤ k → SecLeW n q w p p' T (2 * θ ^ 2)) :
    AFwdLe (iidLawW n q w T) k θ :=
  fun p p' hpk => parErrLe_iidLawW_of_Drel w hw0 hw1 T p p' hθ fun α _ _ σ hσ hpd => h p p' hpk α σ hσ hpd

end FromSectors

/-- **Index bound as an operator inequality**: `ρ ≤ R · E ρ` for `ρ ⪰ 0` and `R ≥ q^{2n(p+p')}`. -/
theorem posSemidef_smul_haarCE_sub (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosSemidef) {R : ℝ}
    (hR : ((q : ℝ) ^ (n * (p + p'))) ^ 2 ≤ R) : (R • haarCE p p' α ρ - ρ).PosSemidef := by
  have hB : ∀ k : Fin n, k ∈ (Finset.univ : Finset (Fin n)) ↔
      ∃ j, vInterval (Equiv.refl (Fin n)) 0 n (by omega) j = k := fun k =>
    ⟨fun _ => ⟨⟨k.1, k.2⟩, Fin.ext (by simp [vInterval])⟩, fun _ => Finset.mem_univ k⟩
  have hE : (haarCE p p' α ρ).PosSemidef := (isCondExp_haarCE p p' α).posSemidef ρ hρ
  have h1 : haarCE (n := n) (q := q) p p' α =
      blockTwirl (vInterval (Equiv.refl (Fin n)) 0 n (by omega)) p p' α := by
    rw [haarCE_eq_regionCE_univ, regionCE_eq_blockTwirl _ hB p p' α]
  have h2 := Rqc.posSemidef_smul_groupTwirl_sub (μ := haar (Reg n q))
    (blockRep (q := q) (vInterval (Equiv.refl (Fin n)) 0 n (by omega)) p p' α) hρ
  have h3 := twirlDim_blockRep_le (q := q) (vInterval (Equiv.refl (Fin n)) 0 n (by omega)) p p' α
  set d := Rqc.twirlDim (blockRep (q := q) (vInterval (Equiv.refl (Fin n)) 0 n (by omega)) p p' α)
  have h4 : ((d : ℝ) • haarCE p p' α ρ - ρ).PosSemidef := by rw [h1]; exact h2
  have h5 : 0 ≤ R - d := sub_nonneg.2 (le_trans (by exact_mod_cast h3) hR)
  have h6 : R • haarCE p p' α ρ - ρ = (R - d) • haarCE p p' α ρ + ((d : ℝ) • haarCE p p' α ρ - ρ) := by
    rw [sub_smul]; abel
  rw [h6]
  exact (hE.smul h5).add h4

section Graph

variable {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {c : ℕ}

/-- **Entropy decay from the index bound**: `D(Φ^s ρ‖E Φ^s ρ) ≤ (1 − mlGap)^s · 2 R log R` with `R = q^{2nk}`. -/
theorem secLeW_smallN (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hc : G.IsEdgeConnected c) {p p' : ℕ} (hpk : p + p' ≤ k) (s : ℕ) :
    SecLeW n q (reW G) p p' s ((1 - mlGap Δ (reE G) c) ^ s *
      (2 * ((q : ℝ) ^ (n * k)) ^ 2 * Real.log (((q : ℝ) ^ (n * k)) ^ 2))) := by
  intro α _ _ ρ hρ hpd
  have hw1 := sum_reW (G := G) (reE_pos hn hconn)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hR : (1 : ℝ) ≤ ((q : ℝ) ^ (n * k)) ^ 2 := one_le_pow₀ (one_le_pow₀ hq1)
  rcases Nat.eq_zero_or_pos (p + p') with h0 | h1
  · have h2 := Drel_haarCE_le_index_n p p' α (by omega : 1 ≤ q)
      (posDef_annChanW p p' α (reW G) (reW_nonneg G) hw1 s hpd)
      (mem_stateSet_annChanW p p' α (reW G) (reW_nonneg G) hw1 s hρ).2
    rw [h0, Nat.mul_zero, Nat.cast_zero, mul_zero, zero_mul] at h2
    refine h2.trans (mul_nonneg (pow_nonneg (sub_nonneg.2 (mlGap_le_one hq hk hΔ hgap hn hconn hc)) s) ?_)
    have := Real.log_nonneg hR
    positivity
  · rw [haarCE_annChanW p p' α _ hw1]
    refine Drel_annChanW_le_of_index hq hΔ hgap h1 hpk hn hconn hc α ((isCondExp_haarCE p p' α).posDef hpd) rfl
      hpd hρ.2 hR (posSemidef_smul_haarCE_sub p p' α hρ.1 ?_) s
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hq1 (Nat.mul_le_mul_left n hpk)) 2

theorem mlSmallC_pos (q k : ℕ) (hΔ : 0 < Δ) : 0 < mlSmallC q k Δ := by
  have := Real.log_natCast_nonneg q
  unfold mlSmallC
  positivity

/-- `mlGap ≥ Δ² c / (4 E)`. -/
theorem le_mlGap (Δ : ℝ) (E c : ℕ) : Δ ^ 2 * c / (4 * E) ≤ mlGap Δ E c := by
  have h : (c : ℝ) / 2 ≤ rcSigma c := le_max_right _ _
  have h1 : Δ ^ 2 * c / (4 * E) = Δ ^ 2 * ((c : ℝ) / 2) / (2 * E) := by ring
  rw [h1, mlGap]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by positivity)

/-- **Accuracy `θ` from the Hilbert–Schmidt gap**: `s` gates with `mlGap · s ≥ 4 n k log q + 2 log (1/θ)`, in every sector
`p + p' ≤ k`. -/
theorem aFwdLe_of_mlGap (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hc : G.IsEdgeConnected c) {θ : ℝ} (hθ : 0 < θ) {s : ℕ}
    (hs : 4 * (n * k * Real.log q) + 2 * Real.log (1 / θ) ≤ mlGap Δ (reE G) c * s) :
    AFwdLe (iidLawW n q (reW G) s) k θ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hg1 := mlGap_le_one hq hk hΔ hgap hn hconn hc
  refine aFwdLe_iidLawW_of_secLeW (reW_nonneg G) (sum_reW (reE_pos hn hconn)) hθ.le fun p p' hpk =>
    (secLeW_smallN hq hk hΔ hgap hn hconn hc hpk s).mono ?_
  set R : ℝ := ((q : ℝ) ^ (n * k)) ^ 2 with hRdef
  have hR0 : 0 < R := by positivity
  have hlR : Real.log R = 2 * (n * k * Real.log q) := by
    rw [hRdef, Real.log_pow, Real.log_pow]; push_cast; ring
  have hpow : (1 - mlGap Δ (reE G) c) ^ s ≤ Real.exp (-(mlGap Δ (reE G) c * s)) := by
    calc (1 - mlGap Δ (reE G) c) ^ s ≤ Real.exp (-mlGap Δ (reE G) c) ^ s :=
          pow_le_pow_left₀ (sub_nonneg.2 hg1) (Real.one_sub_le_exp_neg _) s
      _ = Real.exp (-(mlGap Δ (reE G) c * s)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hval : Real.exp (-(4 * (n * k * Real.log q) + 2 * Real.log (1 / θ))) * R ^ 2 = θ ^ 2 := by
    have e1 : R ^ 2 = Real.exp (4 * (n * k * Real.log q)) := by
      rw [← Real.exp_log (pow_pos hR0 2), Real.log_pow, hlR]; push_cast; ring_nf
    have e2 : θ ^ 2 = Real.exp (-(2 * Real.log (1 / θ))) := by
      rw [← Real.exp_log (pow_pos hθ 2), Real.log_pow, one_div, Real.log_inv]; push_cast; ring_nf
    rw [e1, e2, ← Real.exp_add]; ring_nf
  have hRR : R * Real.log R ≤ R ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hR0]) hR0.le
  have h5 : (1 - mlGap Δ (reE G) c) ^ s ≤ Real.exp (-(4 * (n * k * Real.log q) + 2 * Real.log (1 / θ))) :=
    hpow.trans (Real.exp_le_exp.2 (by linarith only [hs]))
  calc (1 - mlGap Δ (reE G) c) ^ s * (2 * R * Real.log R)
      ≤ (1 - mlGap Δ (reE G) c) ^ s * (2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (sub_nonneg.2 hg1) s)
    _ ≤ Real.exp (-(4 * (n * k * Real.log q) + 2 * Real.log (1 / θ))) * (2 * R ^ 2) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = 2 * θ ^ 2 := by rw [← hval]; ring

/-- **Accuracy `θ` on `n` sites after `mlSmallC · (E/c) (n + log (1/θ))` gates**, in every sector `p + p' ≤ k`. -/
theorem aFwdLe_smallN (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hc : G.IsEdgeConnected c) (hc1 : 1 ≤ c) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {s : ℕ}
    (hs : mlSmallC q k Δ * ((reE G : ℝ) / c * (n + Real.log (1 / θ))) ≤ s) :
    AFwdLe (iidLawW n q (reW G) s) k θ := by
  have hE0 : (0 : ℝ) < reE G := by exact_mod_cast reE_pos hn hconn
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlq := Real.log_natCast_nonneg q
  have hL : 0 ≤ Real.log (1 / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
  refine aFwdLe_of_mlGap hq hk hΔ hgap hn hconn hc hθ ?_
  have h1 : Δ ^ 2 * c / (4 * reE G) * (mlSmallC q k Δ * ((reE G : ℝ) / c * (n + Real.log (1 / θ)))) =
      (4 * k * Real.log q + 2) * (n + Real.log (1 / θ)) := by
    unfold mlSmallC
    field_simp
  have h2 : (4 * k * Real.log q + 2) * (n + Real.log (1 / θ)) ≤ mlGap Δ (reE G) c * s := by
    rw [← h1]
    exact mul_le_mul (le_mlGap Δ _ c) hs
      (mul_nonneg (mlSmallC_pos q k hΔ).le (by positivity)) (mlGap_nonneg _ _ _)
  have h3 : 0 ≤ 4 * k * Real.log q * Real.log (1 / θ) := by positivity
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **Small systems, `n ≤ B log (1/θ)`**: `mlSmallC (B + 1) (E/c) log (1/θ)` gates give accuracy `θ`. -/
theorem aFwdLe_smallN_of_le (hq : 2 ≤ q) (hk : 1 ≤ k) (hΔ : 0 < Δ) (hgap : PathGapGe q k Δ) (hn : 2 ≤ n)
    (hconn : G.Connected) (hc : G.IsEdgeConnected c) (hc1 : 1 ≤ c) {θ B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hB : (n : ℝ) ≤ B * Real.log (1 / θ)) {s : ℕ}
    (hs : mlSmallC q k Δ * (B + 1) * ((reE G : ℝ) / c * Real.log (1 / θ)) ≤ s) :
    AFwdLe (iidLawW n q (reW G) s) k θ := by
  refine aFwdLe_smallN hq hk hΔ hgap hn hconn hc hc1 hθ hθ1 (le_trans ?_ hs)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mlSmallC_pos q k hΔ).le
  calc (reE G : ℝ) / c * (n + Real.log (1 / θ)) ≤ (reE G : ℝ) / c * ((B + 1) * Real.log (1 / θ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (B + 1) * ((reE G : ℝ) / c * Real.log (1 / θ)) := by ring

end Graph

/-- `n ≤ B (1 + log n + x)` with `B, x ≥ 1` forces `n ≤ 2 B (2 + log (2B)) x`. -/
theorem ml_le_log_of_le {y B x : ℝ} (hy : 0 < y) (hB : 1 ≤ B) (hx : 1 ≤ x) (h : y ≤ B * (1 + Real.log y + x)) :
    y ≤ 2 * B * (2 + Real.log (2 * B)) * x := by
  have hB0 : 0 < 2 * B := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hB0)
  rw [Real.log_div hy.ne' hB0.ne'] at h1
  have h2 : B * Real.log y ≤ B * (y / (2 * B) - 1 + Real.log (2 * B)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : B * (y / (2 * B)) = y / 2 := by field_simp
  have hl : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have h4 : B * Real.log (2 * B) * 1 ≤ B * Real.log (2 * B) * x :=
    mul_le_mul_of_nonneg_left hx (mul_nonneg (by linarith) hl)
  have h5 : 0 ≤ B * x := by nlinarith
  linarith

end StrongKDesign

end
