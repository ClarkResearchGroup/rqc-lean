import Designs.KCopies.Step2GatesToRegion.BlockAsRegion
import Designs.Weak.Relative.SecondMoments.ChannelComparison
import Misc.Designs.Sharpenings.LabelChain.TotalVariation
import Misc.Designs.Sharpenings.PairsRelative.Process
import Misc.Designs.Sharpenings.WeakAdditiveSharp.Statement

/-!
# Random pairs without one-site gates, weak additive error: definitions and intermediate statements

The proof of `WeakDesignPairsSharp` is described in `PAIRS_BLUEPRINT.md` in this folder. Fix the set `Z` of the sites
without a gate. Then the circuit is the identity on `Z`, and on the other `N` sites it is given by a list of random pairs
conditioned to touch every site (`condCover`).

## Main definitions

* `pairCount q η n = (1 + η) (q² + 1)/(4 (q² - 1)) n log n`: the gate count of the theorem.
* `roughMean q ε`: the mean over a random pair that has the uniform law with probability `1 - ε` and is the worst pair
  with probability `ε`.
* `condCover X`: the random schedule `X`, conditioned to touch every site.
* `siteOf Z`: the sites outside `Z`, in increasing order. `offAcc x Z`: the acceptance probability of the experiment `x` with
  two queries to a unitary that is the identity on `Z` and Haar on the other sites.

## Intermediate statements

* `RoughRate`: after `2 T` rough gates one part is left, up to a relative error `δ`.
* `CoverTV`: total variation distance of the label chain of `condCover` of `T` random pairs.
* `ListRestriction`: the lists that leave exactly the sites `Z` untouched are the covering lists on the other sites.
* `UntouchedMoments`: the mean number of untouched sites, and the exponential moment of the overlap of two copies.
* `RestrictedAdvantage`: the reduction to the label chain, with the untouched sites in the memory of the experiment.
* `IdentityHiding`: the identity on a random small set and Haar on the other sites cannot be told from Haar on all sites.
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.WeakPairs

open BlockEquilibration StrongKDesign

variable {n q : ℕ}

/-- `(1 + η) (q² + 1)/(4 (q² - 1)) n log n`. -/
def pairCount (q η : ℝ) (n : ℕ) : ℝ := (1 + η) * ((q ^ 2 + 1) / (4 * (q ^ 2 - 1)) * n * Real.log n)

/-! ## A random pair with a law close to the uniform one -/

/-- The mean of `G` after one gate, on a uniformly random pair with probability `1 - ε`, and on the worst pair with
probability `ε`. -/
def roughMean (q ε : ℝ) (G : SLab n → ℝ) (X : SLab n) : ℝ :=
  (1 - ε) * pairMean q G X + ε * ⨆ e : Edge n, gateMean q G e X

theorem gateMean_mono {Q : ℝ} (hQ : 2 ≤ Q) {G G' : SLab n → ℝ} (h : ∀ Y, G Y ≤ G' Y) (e : Edge n) (X : SLab n) :
    gateMean Q G e X ≤ gateMean Q G' e X := by
  obtain ⟨hη0, hη1⟩ := eta_bounds hQ
  unfold gateMean
  split_ifs with hab
  · exact h X
  · have h1 := h (X.merge (X.l e.1.1) (X.l e.1.2))
    have h2 := h (X.move e.1.1 (X.l e.1.2))
    have h3 := h (X.move e.1.2 (X.l e.1.1))
    have h4 : 0 ≤ (1 - eta Q) / 2 := by linarith only [hη1]
    have h5 : 0 ≤ eta Q / 2 := by linarith only [hη0]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 h4) (mul_le_mul_of_nonneg_left h2 h5))
      (mul_le_mul_of_nonneg_left h3 h5)

theorem gateMean_le_iSup (Q : ℝ) (G : SLab n → ℝ) (e : Edge n) (X : SLab n) :
    gateMean Q G e X ≤ ⨆ e' : Edge n, gateMean Q G e' X :=
  le_ciSup (f := fun e' : Edge n => gateMean Q G e' X) (Finite.bddAbove_range _) e

theorem iSup_gateMean_le (hn : 2 ≤ n) {Q : ℝ} {G : SLab n → ℝ} {X : SLab n} {c : ℝ}
    (h : ∀ e, gateMean Q G e X ≤ c) : ⨆ e : Edge n, gateMean Q G e X ≤ c := by
  haveI : Nonempty (Edge n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  exact ciSup_le h

theorem roughMean_mono (hn : 2 ≤ n) {Q ε : ℝ} (hQ : 2 ≤ Q) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Monotone (roughMean Q ε : (SLab n → ℝ) → SLab n → ℝ) := by
  intro G G' h X
  have h1 := pairMean_monotone hQ h X
  have h2 : ⨆ e : Edge n, gateMean Q G e X ≤ ⨆ e : Edge n, gateMean Q G' e X :=
    iSup_gateMean_le hn fun e => (gateMean_mono hQ h e X).trans (gateMean_le_iSup Q G' e X)
  unfold roughMean
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hε1)) (mul_le_mul_of_nonneg_left h2 hε0)

/-! ## Schedules conditioned to touch every site -/

/-- The probability that every site is touched. -/
def coverMass (X : RandomSchedule n) : ℝ := X.mean fun S => if untouched S = ∅ then 1 else 0

/-- The random schedule `X`, conditioned to touch every site. -/
def condCover (X : RandomSchedule n) (h : 0 < coverMass X) : RandomSchedule n where
  Ω := X.Ω
  prob ω := X.prob ω * (if untouched (X.sched ω) = ∅ then 1 else 0) / coverMass X
  prob_nonneg ω := div_nonneg (mul_nonneg (X.prob_nonneg ω) (by split_ifs <;> norm_num)) h.le
  sum_prob := by
    rw [← Finset.sum_div]
    exact div_self h.ne'
  sched := X.sched

theorem mean_condCover (X : RandomSchedule n) (h : 0 < coverMass X) (f : List (Edge n) → ℝ) :
    (condCover X h).mean f = (X.mean fun S => if untouched S = ∅ then f S else 0) / coverMass X := by
  change ∑ ω, X.prob ω * (if untouched (X.sched ω) = ∅ then 1 else 0) / coverMass X * f (X.sched ω) =
    (∑ ω, X.prob ω * (if untouched (X.sched ω) = ∅ then f (X.sched ω) else 0)) / coverMass X
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

/-! ## The sites outside a set, and the acceptance probabilities -/

/-- The sites outside `Z`, in increasing order. -/
def siteOf (Z : Finset (Fin n)) : Fin (Zᶜ.card) ↪ Fin n := (Zᶜ.orderEmbOfFin rfl).toEmbedding

theorem exists_siteOf {Z : Finset (Fin n)} {k : Fin n} : (∃ j, siteOf Z j = k) ↔ k ∉ Z := by
  rw [← Finset.mem_compl, ← Finset.mem_coe, ← Zᶜ.range_orderEmbOfFin rfl]
  exact Iff.rfl

section Accept

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The acceptance probability of two queries to the circuit with the gates `S`. -/
def circAcc (x : Experiment n q α) (S : List (Edge n)) : ℝ :=
  ∫ g, accept Query.fwd Query.fwd x (circuit S.get g) ∂gateMeasure q S.length

/-- The acceptance probability of two queries to a Haar unitary on the sites `s`, the identity on the other sites. -/
def embAcc (x : Experiment n q α) {N : ℕ} (s : Fin N ↪ Fin n) : ℝ :=
  ∫ U : UG (Reg N q), accept Query.fwd Query.fwd x (embedBlock s (U : Matrix (Reg N q) (Reg N q) ℂ)) ∂haar (Reg N q)

/-- The acceptance probability of two queries to a unitary that is the identity on `Z` and Haar on the other sites. -/
def offAcc (x : Experiment n q α) (Z : Finset (Fin n)) : ℝ := embAcc x (siteOf Z)

/-- The acceptance probability of two queries to a Haar unitary. -/
def haarAcc (x : Experiment n q α) : ℝ :=
  ∫ U : UG (Reg n q), accept Query.fwd Query.fwd x (U : Matrix (Reg n q) (Reg n q) ℂ) ∂haar (Reg n q)

end Accept

/-! ## The intermediate statements -/

/-- **The rate survives a rough law of the pairs.** For a small `ε = ε(q, η, δ)`, the mean of `16^(parts - 1)` after `2 T`
rough gates is at most `1 + δ`, from every start. (Part RATE.) -/
def RoughRate : Prop :=
  ∀ q η δ : ℝ, 2 ≤ q → 0 < η → 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 5 ∧ ∃ N₀ : ℕ, ∀ N T : ℕ, N₀ ≤ N →
    pairCount q η N ≤ T → ∀ X : SLab N, (roughMean q ε)^[2 * T] (powParts q 15) X ≤ (1 + δ) * X.h q

/-- **The label chain of a covering list.** `T` random pairs, conditioned to touch every one of `N` sites, bring the label
chain within total variation distance `δ` of its limit, from every start. (Part COVER, from `RoughRate`.) -/
def CoverTV : Prop :=
  ∀ (q : ℕ) (η δ : ℝ), 2 ≤ q → 0 < η → 0 < δ → ∃ N₀ : ℕ, ∀ (N T : ℕ) (h0 : ∀ e, 0 ≤ unifW N e)
    (h1 : ∑ e, unifW N e = 1), N₀ ≤ N → pairCount q η N ≤ T →
    ∀ (hc : 0 < coverMass (randomEdges (unifW N) h0 h1 T)) (σ : Config N),
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover (randomEdges (unifW N) h0 h1 T) hc) σ τ) 0 ≤ δ ∧
      ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q (condCover (randomEdges (unifW N) h0 h1 T) hc).rev σ τ) 0 ≤ δ

/-- **The untouched set.** The lists of random pairs whose untouched sites are exactly those outside the range of `s` are the
images of the lists of random pairs of `N` sites that touch every site. (Part COVER.) -/
def ListRestriction : Prop :=
  ∀ (n N T : ℕ) (s : Fin N ↪ Fin n) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1) (h0' : ∀ e, 0 ≤ unifW N e)
    (h1' : ∑ e, unifW N e = 1), 2 ≤ N → ∀ f : List (Edge n) → ℝ,
    (randomEdges (unifW n) h0 h1 T).mean (fun S => if untouched S = (univ.map s)ᶜ then f S else 0) =
      ((N : ℝ) * (N - 1) / ((n : ℝ) * (n - 1))) ^ T *
        (randomEdges (unifW N) h0' h1' T).mean fun S => if untouched S = ∅ then f (S.map (mapEdge s)) else 0

/-- **Moments of the untouched set** of `T` random pairs. (Part RATE.) -/
def UntouchedMoments : Prop :=
  ∀ (n T : ℕ) (h0 : ∀ e, 0 ≤ unifW n e) (h1 : ∑ e, unifW n e = 1), 2 ≤ n →
    (randomEdges (unifW n) h0 h1 T).mean (fun S => ((untouched S).card : ℝ)) ≤ n * Real.exp (-(2 * T / n)) ∧
    ∀ Q : ℝ, 1 ≤ Q →
      (randomEdges (unifW n) h0 h1 T).mean (fun S => (randomEdges (unifW n) h0 h1 T).mean fun S' =>
        Q ^ (untouched S ∩ untouched S').card) ≤ Real.exp ((Q - 1) * (n * Real.exp (-(4 * T / n))))

/-- **Reduction to the label chain, on a part of the sites.** The gates act on the sites `s`; the other sites belong to the
memory of the experiment. (Part FINAL.) -/
def RestrictedAdvantage : Prop :=
  ∀ (n q N : ℕ) (s : Fin N ↪ Fin n), 2 ≤ q → 2 ≤ N → ∀ (X : RandomSchedule N) (δ : ℝ),
    X.mean (fun S => if untouched S = ∅ then 0 else 1) = 0 →
    (∀ σ, ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X σ τ) 0 ≤ δ) →
    (∀ σ, ∑ τ, max (sectorKernel (q : ℝ) σ τ - labelKernel q X.rev σ τ) 0 ≤ δ) →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |X.mean (fun S => circAcc x (S.map (mapEdge s))) - embAcc x s| ≤ δ

/-- **The identity on a small random set is hidden.** `Z i` has probability `p i` (total mass at most one) and at most `n/4`
sites. The acceptance probabilities of "identity on `Z`, Haar on the other sites", averaged over `Z`, and of Haar on all sites
differ by at most `2 r + √(2 V + (2 V + 8) r)`, with `V = ∑ᵢⱼ pᵢ pⱼ (q^(4 |Zᵢ ∩ Zⱼ|) - 1)` and `r = q^(-⌊n/2⌋)`. (Part FINAL.) -/
def IdentityHiding : Prop :=
  ∀ n q : ℕ, 2 ≤ q → 4 ≤ n → ∀ (ι : Type) [Fintype ι] (p : ι → ℝ) (Z : ι → Finset (Fin n)), (∀ i, 0 ≤ p i) →
    ∑ i, p i ≤ 1 → (∀ i, 4 * (Z i).card ≤ n) → ∀ V : ℝ,
    ∑ i, ∑ j, p i * p j * ((q : ℝ) ^ (4 * (Z i ∩ Z j).card) - 1) ≤ V →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (x : Experiment n q α),
      |∑ i, p i * (offAcc x (Z i) - haarAcc x)| ≤
        2 * ((q : ℝ)⁻¹) ^ (n / 2) + Real.sqrt (2 * V + (2 * V + 8) * ((q : ℝ)⁻¹) ^ (n / 2))

end StrongDesign.WeakPairs

end
