import Designs.Strong.Additive.HigherMoments.Matchings.OneState
import Designs.KCopies.Averages.RandomEdge
import Designs.Model.RandomEdgeUniform

/-!
# Uniformly random pairs: static bounds for one gate

`Φ = avgGateCEw p p' α (reW ⊤)` is the averaged channel of one gate on a uniformly random pair of the `n` sites, and
`y = staticY p p' α B ρ = (n / B) · avg_{|A| = 3B} D(ρ‖F_A ρ)`, `z = staticZ`, `staticYH` are the static quantities of
`Matchings/OneStateDefs.lean`.

## Main results

* `permAvg_posEdge_eq`: a fixed edge, moved by a uniformly random permutation of the sites, is a uniformly random edge.
* `staticYH_le_gAvgW`: `(n / B) avg_A D(ρ‖E_A ρ) ≤ staticC q γ · k · B · n · g(ρ)`, `g(ρ) = gAvgW p p' α (reW ⊤) ρ` the
  average entropy production of one gate.
* **`staticYH_le_drop`**, **`staticY_le_drop`**: hence, with the decrease `D(ρ‖Eρ) − D(Φρ‖EΦρ)` of the entropy in one
  step, `staticYH ≤ staticC · k · B · n · (decrease)` and `staticY ≤ staticC · k · B · n · (decrease) + staticZ`.
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k p p' B : ℕ} {γ : ℝ}

/-- A fixed edge moved by a uniformly random permutation is a uniformly random edge of the complete graph. -/
theorem permAvg_posEdge_eq (hn : 2 ≤ n) (f : Edge n → ℝ) (g : Edge n) :
    permAvg n (fun v => f (posEdge v g)) = ∑ e, reW (⊤ : SimpleGraph (Fin n)) e * f e := by
  rw [me_reW_top hn]
  have h1 : ∀ g' : Edge n, permAvg n (fun v => f (posEdge v g')) = permAvg n (fun v => f (posEdge v g)) := by
    intro g'
    obtain ⟨τ, h1, h2, -⟩ := exists_perm_pair g.2 g'.2 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _)
    have hτ : posEdge τ g = g' := Subtype.ext (Prod.ext h1 h2)
    unfold permAvg
    congr 1
    rw [← hτ]
    exact Equiv.sum_comp (Equiv.mulRight τ) fun v => f (posEdge v g)
  calc permAvg n (fun v => f (posEdge v g))
      = ∑ g' : Edge n, unifW n g' * permAvg n (fun v => f (posEdge v g)) := by
        rw [← Finset.sum_mul, sum_unifW hn, one_mul]
    _ = ∑ g' : Edge n, permAvg n (fun v => unifW n g' * f (posEdge v g')) :=
        Finset.sum_congr rfl fun g' _ => by rw [permAvg_const_mul, h1 g']
    _ = permAvg n (fun v => ∑ g' : Edge n, unifW n g' * f (posEdge v g')) := (permAvg_sum _ _).symm
    _ = permAvg n (fun _ => ∑ e : Edge n, unifW n e * f e) := by
        congr 1
        funext v
        exact Equiv.sum_comp (posEdgeEquiv v) fun e => unifW n e * f e
    _ = ∑ e : Edge n, unifW n e * f e := permAvg_const _

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The Haar twirls of uniform sets against one uniformly random gate.** -/
theorem staticYH_le_gAvgW (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    staticYH p p' α B ρ ≤ staticC q γ * k * B * (n * gAvgW p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ) := by
  have hn2 : 2 ≤ n := by omega
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hlc := locC_nonneg hq γ
  set g := gAvgW p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ with hg
  have hg0 : 0 ≤ g := gAvgW_nonneg p p' α _ (reW_nonneg _) hρ htr
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := 3 * B)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
  obtain ⟨j0, hj0⟩ : J.Nonempty := Finset.card_pos.1 (by omega)
  set T := J.erase j0 with hT
  have hTc : T.card = 3 * B - 1 := by rw [hT, Finset.card_erase_of_mem hj0, hJ]
  have hne : ∀ j ∈ T, j0 ≠ j := fun j hj => (Finset.ne_of_mem_erase hj).symm
  set c : ℝ := locC q γ * k * (3 * B) with hc
  have hc0 : 0 ≤ c := by positivity
  set Q : Equiv.Perm (Fin n) → Fin n → ℝ := fun v j => edgeQJS p p' α ρ s(v j0, v j) with hQ
  -- one set, in the star order around the image of `j0`
  have hone : ∀ v : Equiv.Perm (Fin n),
      Rqc.Drel ρ (regionCE p p' α (J.map v.toEmbedding) ρ) ≤ c * ∑ j ∈ T, Q v j := by
    intro v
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
      (Finset.Nonempty.image (Finset.Nonempty.map (Finset.card_pos.1 (by omega))) _) hρ
    rw [Finset.card_map, hJ, Finset.sum_image (fun a _ b _ h => Sym2.congr_right.1 h), Finset.sum_map] at h
    push_cast at h
    exact h
  -- each star edge is a uniformly random edge
  have hQg : ∀ j ∈ T, permAvg n (fun v => Q v j) ≤ g := by
    intro j hj
    have key : ∀ v : Equiv.Perm (Fin n),
        Q v j ≤ Rqc.Drel ρ (gateCE p p' α (posEdge v ⟨(j0, j), hne j hj⟩) ρ) := by
      intro v
      have e : s(v j0, v j) = edgeSym (posEdge v ⟨(j0, j), hne j hj⟩) := rfl
      have hE := isCondExp_gateCE (q := q) p p' α (posEdge v ⟨(j0, j), hne j hj⟩)
      have h2 := Rqc.two_mul_qjs_le_Drel hρ (hE.posDef hρ) (by rw [hE.trace])
      have h3 := Rqc.qjs_nonneg_of_posDef hρ (hE.posDef hρ)
      simp only [hQ, edgeQJS, e, edgeCE_edgeSym]
      linarith
    refine (permAvg_mono key).trans (le_of_eq ?_)
    exact permAvg_posEdge_eq hn2 (fun e => Rqc.Drel ρ (gateCE p p' α e ρ)) _
  have htot : setAvg n (3 * B) (fun A => Rqc.Drel ρ (regionCE p p' α A ρ)) ≤ c * (((3 * B - 1 : ℕ) : ℝ) * g) := by
    have hset := permAvg_map_eq_setAvg J fun A => Rqc.Drel ρ (regionCE p p' α A ρ)
    rw [hJ] at hset
    rw [← hset]
    refine (permAvg_mono hone).trans ?_
    rw [permAvg_const_mul, permAvg_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hQg).trans (le_of_eq ?_)) hc0
    rw [Finset.sum_const, hTc, nsmul_eq_mul]
  unfold staticYH
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans ?_
  have hcast : (((3 * B - 1 : ℕ)) : ℝ) ≤ 3 * B := by
    have : 3 * B - 1 ≤ 3 * B := by omega
    exact_mod_cast this
  have e : (n : ℝ) / B * (c * (((3 * B - 1 : ℕ) : ℝ) * g)) =
      (3 * locC q γ * k * (n * g)) * ((3 * B - 1 : ℕ) : ℝ) := by
    rw [hc]
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_left hcast (by positivity)).trans ?_
  have h0 : 0 ≤ locC q γ * k * B * (n * g) := by positivity
  unfold staticC
  linarith

/-- `staticYH ≤ staticC · k · B · n · (D(ρ‖Eρ) − D(Φρ‖EΦρ))` for one gate on a uniformly random pair. -/
theorem staticYH_le_drop (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    staticYH p p' α B ρ ≤ staticC q γ * k * B * n * (Rqc.Drel ρ (haarCE p p' α ρ) -
      Rqc.Drel (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ)
        (haarCE p p' α (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ))) := by
  have hn2 : 2 ≤ n := by omega
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := by rw [me_reW_top hn2]; exact sum_unifW hn2
  have h1 := staticYH_le_gAvgW (α := α) hq hγ hgap hr hpk hB hn hρ htr
  have h2 := Drel_haarCE_avgGateCEw_le p p' α (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _) hw1 hρ htr
  have hc : 0 ≤ staticC q γ * k * B * n := by
    have := staticC_nonneg hq γ
    positivity
  refine h1.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

/-- `staticY ≤ staticC · k · B · n · (D(ρ‖Eρ) − D(Φρ‖EΦρ)) + staticZ` for one gate on a uniformly random pair. -/
theorem staticY_le_drop (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hr : 1 ≤ p + p')
    (hpk : p + p' ≤ k) (hB : 1 ≤ B) (hn : 3 * B ≤ n)
    {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    staticY p p' α B ρ ≤ staticC q γ * k * B * n * (Rqc.Drel ρ (haarCE p p' α ρ) -
      Rqc.Drel (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ)
        (haarCE p p' α (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ))) + staticZ p p' α B ρ := by
  have hsplit : staticY p p' α B ρ = staticYH p p' α B ρ + staticZ p p' α B ρ := by
    unfold staticY staticYH staticZ
    rw [← mul_add, ← setAvg_add]
    congr 2
    funext A
    exact Drel_latIndepCE_eq_add A ρ
  rw [hsplit]
  exact add_le_add (staticYH_le_drop hq hγ hgap hr hpk hB hn hρ htr) le_rfl

end StrongKDesign

end
