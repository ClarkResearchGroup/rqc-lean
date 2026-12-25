import Designs.Strong.Additive.HigherMoments.Matchings.Count
import Designs.Strong.Additive.HigherMoments.Matchings.OneStateDefs

/-!
# The count over random matching layers, for the static quantities `y` and `z`

`match_count` for a root set of `3 B` sites, written with `staticY` and `staticZ`. It bounds the term
`E z(ρ_s)` left over in `matchAvg_staticY_succ_le` by a convolution of the earlier `E y` with the kernel `γ^j`,
`γ = matchDecay q`, and terminal terms.

## Main results

* **`match_count_static`**: for initial states with weights and a cap on the Bell weights on at most `L > 3 B` sites,
  `E z(ρ_s) ≤ (c_B / q^(3B)) ((n/B) (b_L + γ^s b) + C k² Σ_{j<s} γ^j E y(ρ_{s−1−j}))`, `c_B = lem7C q r r' (3 B)`.
* **`match_count_seed`**: the same after a seed of `a` random matching layers with small `(1,1)` error.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign Rqc.Weingarten
open Rqc hiding Reg UG embedGate

variable {n q r r' k B : ℕ} {γ : ℝ} {α : Type} [Fintype α] [DecidableEq α]
variable {Ω : Type*} [Fintype Ω]

local notation "LatM" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

theorem setAvg_eq_symAvg (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : setAvg n A.card F = symAvg A F :=
  (symAvg_eq_powersetCard A F).symm

theorem histAvg_staticY {p : Ω → ℝ} {ρ : Ω → LatM} {A : Finset (Fin n)} (hA : A.card = 3 * B) (s : ℕ) :
    histAvg p ρ s (staticY (r + 1) (r' + 1) α B) = (n : ℝ) / B * matchDF p ρ s A := by
  unfold matchDF
  rw [← histAvg_const_mul]
  congr 1
  funext τ
  unfold staticY
  rw [← hA, setAvg_eq_symAvg]

/-- **The count of the paired blocks over independent random matching layers**, in the static quantities. -/
theorem match_count_static (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k)
    {p : Ω → ℝ} {ρ : Ω → LatM} (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (hρ : ∀ ω, (ρ ω).PosDef)
    (htr : ∀ ω, (ρ ω).trace.re = 1) {L : ℕ} (hLn : L ≤ n)
    (hcap : ∀ l : List (Edge n), ∀ S : Finset (Fin n), S.card ≤ L →
      ∑ ω, p ω * (bellK α S * chanList (r + 1) (r' + 1) α l (ρ ω)).trace.re ≤ 3 * bellU q S)
    (hB : 1 ≤ B) (hBL : 3 * B < L) (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (3 * B)) (s : ℕ) :
    histAvg p ρ s (staticZ (r + 1) (r' + 1) α B) ≤
      lem7C q r r' (3 * B) / (q : ℝ) ^ (3 * B) *
        ((n : ℝ) / B * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + matchDecay q ^ s * sdB q k r r') +
          matchCountC q γ * (k : ℝ) ^ 2 * ∑ j ∈ range s,
            matchDecay q ^ j * histAvg p ρ (s - 1 - j) (staticY (r + 1) (r' + 1) α B)) := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 3 * B)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have h := match_count_paired hq hγ hgap hrk hp hp1 hρ htr hLn hcap (A := A) (by omega) (by omega)
    (by rw [hA]; exact hd) s
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ n / B by positivity)
  have hz : histAvg p ρ s (staticZ (r + 1) (r' + 1) α B) = (n : ℝ) / B * histAvg p ρ s (fun τ =>
      symAvg A fun S => Rqc.Drel (regionCE (r + 1) (r' + 1) α S τ) (latIndepCE (r + 1) (r' + 1) α S τ)) := by
    rw [← histAvg_const_mul]
    congr 1
    funext τ
    unfold staticZ
    rw [← hA, setAvg_eq_symAvg]
  rw [hz]
  refine h'.trans (le_of_eq ?_)
  have hy : ∑ j ∈ range s, matchDecay q ^ j * histAvg p ρ (s - 1 - j) (staticY (r + 1) (r' + 1) α B) =
      (n : ℝ) / B * ∑ j ∈ range s, matchDecay q ^ j * matchDF p ρ (s - 1 - j) A := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [histAvg_staticY hA]
    ring
  rw [hy, hA]
  ring

/-- **The count after a random matching seed.** `σ = mixId δ ρ₀` is a regularised state of the `Q` sector, the first
`a` layers are the seed. -/
theorem match_count_seed (hq : 2 ≤ q) (hγ : 0 < γ) (hgap : PathGapGe q k γ) (hrk : (r + 1) + (r' + 1) ≤ k)
    {L a : ℕ} (hLn : L ≤ n) (hW : ParErrLe (matchLaw n q a) 1 1 (1 / (q : ℝ) ^ (2 * L))) {ρ₀ : LatM}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : δ ≤ 1 / (q : ℝ) ^ (2 * L)) (hB : 1 ≤ B) (hBL : 3 * B < L)
    (hd : 2 * ((r + 1) + (r' + 1)) ≤ q ^ (3 * B)) (s : ℕ) :
    matchAvg n (a + s) (fun W =>
        staticZ (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α W (Rqc.mixId δ ρ₀))) ≤
      lem7C q r r' (3 * B) / (q : ℝ) ^ (3 * B) *
        ((n : ℝ) / B * (sdB q k r r' * ((L : ℝ) + 1) / (q : ℝ) ^ L + matchDecay q ^ s * sdB q k r r') +
          matchCountC q γ * (k : ℝ) ^ 2 * ∑ j ∈ range s, matchDecay q ^ j *
            matchAvg n (a + (s - 1 - j)) (fun W =>
              staticY (r + 1) (r' + 1) α B (chanList (r + 1) (r' + 1) α W (Rqc.mixId δ ρ₀)))) := by
  have hn : 1 ≤ n := by omega
  set σ := Rqc.mixId δ ρ₀ with hσ
  have hpd : σ.PosDef := Rqc.posDef_mixId hρ₀.1 hρ₀.2 hδ0 hδ1
  have htr : σ.trace.re = 1 := Rqc.re_trace_mixId hρ₀.2 δ
  simp only [← matchAvg_eq_seed_family a]
  refine match_count_static hq hγ hgap hrk (fun _ => by positivity) ?_ (fun ω => posDef_chanList _ _ α _ hpd)
    (fun ω => by rw [trace_chanList]; exact htr) hLn (fun l S hS => ?_) hB hBL hd s
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ card_matchIdx_pos.ne']
  · exact matching_seed_cap hq hn hW hρ₀ hQ hδ0 hδ1 hδ l S hS

end StrongKDesign

end
