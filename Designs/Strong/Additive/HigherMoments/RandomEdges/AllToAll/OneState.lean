import Designs.Strong.Additive.HigherMoments.Matchings.OneState
import Designs.KCopies.Averages.RandomEdge
import Designs.KCopies.Step2GatesToRegion.RelativeEntropyForm
import Designs.Model.RandomEdgeUniform

/-!
# Uniformly random pairs: static bounds for one gate

`Φ = avgGateCEw p p' α (reW ⊤)` is the averaged channel of one gate on a uniformly random pair of the `n` sites, and
`y = staticY p p' α B ρ = (n / B) · avg_{|A| = 3B} D(ρ‖F_A ρ)`, `z = staticZ`, `staticYH` are the static quantities of
`Matchings/OneStateDefs.lean`.

## Main results

* `permAvg_posEdge_eq`: a fixed edge, moved by a uniformly random permutation of the sites, is a uniformly random edge.
* `StaticLe n q k B c`: the bound `(n / B) avg_A D(ρ‖E_A ρ) ≤ c · n · g(ρ)` in every sector and for every reference,
  `g(ρ) = gAvgW p p' α (reW ⊤) ρ` the average entropy production of one gate;
* `staticLe_of_path`: it follows with `c = 3 C` from `D(ρ‖E_A ρ) ≤ C Σ_j D(ρ‖E_{j,j+1} ρ)` for paths on `3B` sites;
* **`staticLe_lcC`**: it holds with `c = 3 lcC q k γ (3B)`, which is `O(k B)`.
* **`StaticLe.staticYH_le_drop`**, **`StaticLe.staticY_le_drop`**: hence, with the decrease `D(ρ‖Eρ) − D(Φρ‖EΦρ)` of the
  entropy in one step, `staticYH ≤ c · n · (decrease)` and `staticY ≤ c · n · (decrease) + staticZ`.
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

/-- `(n / B) avg_{|A| = 3B} D(ρ‖E_A ρ) ≤ c · n · g(ρ)` for all states in all sectors `1 ≤ p + p' ≤ k`, where `g(ρ)` is the
average entropy production of one gate on a uniformly random pair. -/
def StaticLe (n q k B : ℕ) (c : ℝ) : Prop :=
  ∀ p p' : ℕ, 1 ≤ p + p' → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
    (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      staticYH p p' α B ρ ≤ c * (n * gAvgW p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ)

/-- **From paths to uniform sets.** If the Haar twirl of every path of `3B` sites costs at most `C` times the sum over the
edges of the path, then `StaticLe n q k B (3 C)`: on average over the orders of the sites, every edge of the path is a
uniformly random pair. -/
theorem staticLe_of_path (hB : 1 ≤ B) (hn : 3 * B ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p p' : ℕ, 1 ≤ p + p' → p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 → ∀ v : Fin n ≃ Fin n,
        Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 (3 * B)) ρ) ≤
          C * ∑ j ∈ Finset.Ico 0 (3 * B - 1), vEdgeDrel p p' α v ρ j) :
    StaticLe n q k B (3 * C) := by
  intro p p' hr hpk α _ _ ρ hρ htr
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  set g := gAvgW p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ with hg
  have hg0 : 0 ≤ g := gAvgW_nonneg p p' α _ (reW_nonneg _) hρ htr
  -- every edge of the path is a uniformly random edge
  have hE : ∀ j ∈ Finset.Ico 0 (3 * B - 1), permAvg n (fun v => vEdgeDrel p p' α v ρ j) = g := by
    intro j hj
    have hjn : j + 1 < n := by have := Finset.mem_Ico.1 hj; omega
    have hne : (⟨j, by omega⟩ : Fin n) ≠ ⟨j + 1, hjn⟩ := fun e => by simpa using congrArg Fin.val e
    refine Eq.trans ?_ (permAvg_posEdge_eq (by omega) (fun e => Rqc.Drel ρ (gateCE p p' α e ρ))
      ⟨(⟨j, by omega⟩, ⟨j + 1, hjn⟩), hne⟩)
    congr 1
    funext v
    unfold vEdgeDrel
    rw [dite_eq_left hjn]
    rfl
  -- the sites of the path are a uniformly random set
  have hset : permAvg n (fun v => Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 (3 * B)) ρ)) =
      setAvg n (3 * B) fun A => Rqc.Drel ρ (regionCE p p' α A ρ) := by
    set J : Finset (Fin n) := (Finset.Ico 0 (min (3 * B) n)).attachFin fun m hm => by
      rw [Finset.mem_Ico] at hm
      omega with hJdef
    have hJ : J.card = 3 * B := by rw [hJdef, Finset.card_attachFin, Nat.card_Ico]; omega
    have h := permAvg_map_eq_setAvg J fun A => Rqc.Drel ρ (regionCE p p' α A ρ)
    rw [hJ] at h
    exact h
  have htot : setAvg n (3 * B) (fun A => Rqc.Drel ρ (regionCE p p' α A ρ)) ≤ C * (((3 * B - 1 : ℕ) : ℝ) * g) := by
    rw [← hset]
    refine (permAvg_mono fun v => h p p' hr hpk α ρ hρ htr v).trans (le_of_eq ?_)
    rw [permAvg_const_mul, permAvg_sum, Finset.sum_congr rfl hE, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.sub_zero]
  have hcast : (((3 * B - 1 : ℕ)) : ℝ) ≤ 3 * B := by
    have : 3 * B - 1 ≤ 3 * B := by omega
    exact_mod_cast this
  unfold staticYH
  calc (n : ℝ) / B * setAvg n (3 * B) (fun A => Rqc.Drel ρ (regionCE p p' α A ρ))
      ≤ n / B * (C * (3 * B * g)) := mul_le_mul_of_nonneg_left
        (htot.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcast hg0) hC)) (by positivity)
    _ = 3 * C * (n * g) := by field_simp

/-- **The Haar twirls of uniform sets against one uniformly random gate.** -/
theorem staticLe_lcC (hq : 1 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hB : 1 ≤ B) (hn : 3 * B ≤ n) :
    StaticLe n q k B (3 * lcC q k γ (3 * B)) :=
  staticLe_of_path hB hn (lcC_nonneg hq k hγ _) fun p p' hr hpk α _ _ _ hρ htr v =>
    Drel_pathSitesV_le_lcC p p' α hq hγ hgap hr hpk v (by omega) hn (by omega) hρ htr

variable {c : ℝ} {α : Type} [Fintype α] [DecidableEq α]

/-- `staticYH ≤ c · n · (D(ρ‖Eρ) − D(Φρ‖EΦρ))` for one gate on a uniformly random pair. -/
theorem StaticLe.staticYH_le_drop (h : StaticLe n q k B c) (hc : 0 ≤ c) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    staticYH p p' α B ρ ≤ c * n * (Rqc.Drel ρ (haarCE p p' α ρ) -
      Rqc.Drel (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ)
        (haarCE p p' α (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ))) := by
  have hw1 : ∑ e, reW (⊤ : SimpleGraph (Fin n)) e = 1 := by rw [me_reW_top hn]; exact sum_unifW hn
  have h2 := Drel_haarCE_avgGateCEw_le p p' α (reW (⊤ : SimpleGraph (Fin n))) (reW_nonneg _) hw1 hρ htr
  refine (h p p' hr hpk α ρ hρ htr).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- `staticY ≤ c · n · (D(ρ‖Eρ) − D(Φρ‖EΦρ)) + staticZ` for one gate on a uniformly random pair. -/
theorem StaticLe.staticY_le_drop (h : StaticLe n q k B c) (hc : 0 ≤ c) (hr : 1 ≤ p + p') (hpk : p + p' ≤ k)
    (hn : 2 ≤ n) {ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hρ : ρ.PosDef) (htr : ρ.trace.re = 1) :
    staticY p p' α B ρ ≤ c * n * (Rqc.Drel ρ (haarCE p p' α ρ) -
      Rqc.Drel (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ)
        (haarCE p p' α (avgGateCEw p p' α (reW (⊤ : SimpleGraph (Fin n))) ρ))) + staticZ p p' α B ρ := by
  have hsplit : staticY p p' α B ρ = staticYH p p' α B ρ + staticZ p p' α B ρ := by
    unfold staticY staticYH staticZ
    rw [← mul_add, ← setAvg_add]
    congr 2
    funext A
    exact Drel_latIndepCE_eq_add A ρ
  rw [hsplit]
  exact add_le_add (h.staticYH_le_drop hc hr hpk hn hρ htr) le_rfl

end StrongKDesign

end
