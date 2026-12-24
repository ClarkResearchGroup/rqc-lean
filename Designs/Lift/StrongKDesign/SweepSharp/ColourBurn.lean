import StrongKDesign.Middle.SweepQSector
import StrongKDesign.SweepSharp.ColourLemma

/-!
# Burn-in: from a seed of constant accuracy to capped Bell weights

A seed with `(1,1)` error `η` — not depending on `n` — on a harmonic input, followed by
`T ≥ 3 d (log max(4, η⁻¹) + 2 L log q)` graph sweeps, gives a state within half trace norm `√(4 (r+1)(r'+1) η)` of a
harmonic state whose Bell weights are capped, `tr(K_S σ_t) ≤ 3 u_S` for `|S| ≤ L`, after any further gates.

The argument: replace the seeded state by the harmonic state `σ` of `simultaneous_bell`, with
`tr(Ω_{ij,A} σ) ≤ D₀ α^{|A|}`. The weights `h(A) = q^{|A|} tr(Ω_{ij,A} σ_t)` obey an exact backward recursion under a
gate: nothing changes if the gate does not cross `A`, and `h(A)` becomes `q/(q²+1)` times the sum of `h` over the two
neighbouring sets if it does. `q^{-|A|}` is invariant under this recursion, and `(q α)^{|A|}`, cut off to `0` on `∅`
and on all sites (harmonicity), is a supersolution which gains a factor `μ < 1` in every sweep of a connected graph.
So `h_0 ≤ q^{-|A|} + D₀ (q α)^{|A|}` becomes `h_T ≤ q^{-|A|} + D₀ μ^T (q α)^{|A|}`.

## Main results

* `walk_list`: the two barriers under a list of gates;
* **`cap_of_bell_bounds`**: `tr(Ω_{ij,S} σ) ≤ 2 u_S` for `|S| ≤ L` after `T` sweeps and any further gates;
* `pairMarg_of_seed`: the marginal hypothesis of `simultaneous_bell` from the `(1,1)` error of a seed;
* **`seed_burn_in`**: the combination, with the cap in the form used by `qsec_sweep_of_cap`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.SweepColour

open StrongDesign
open Rqc hiding Reg UG embedGate

variable {n q r r' d : ℕ}

/-! ## The barrier -/

/-- `(q α)^{|A|}`, except `0` on `∅` and on the set of all sites. -/
def burnG (q d : ℕ) (A : Finset (Fin n)) : ℝ :=
  if A = ∅ ∨ A = Finset.univ then 0 else ((q : ℝ) * colourAlpha q d) ^ A.card

/-- The gain of the barrier at a crossing gate, `q/(q²+1) · (q α + (q α)⁻¹)`. -/
def burnMu (q d : ℕ) : ℝ :=
  (q : ℝ) / ((q : ℝ) ^ 2 + 1) * ((q : ℝ) * colourAlpha q d + ((q : ℝ) * colourAlpha q d)⁻¹)

theorem burnG_nonneg (hq : 1 ≤ q) (hd : 1 ≤ d) (A : Finset (Fin n)) : 0 ≤ burnG q d A := by
  unfold burnG
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (colourAlpha_pos hq hd).le) _

theorem burnG_le (hq : 1 ≤ q) (hd : 1 ≤ d) (A : Finset (Fin n)) :
    burnG q d A ≤ ((q : ℝ) * colourAlpha q d) ^ A.card := by
  unfold burnG
  split_ifs
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (colourAlpha_pos hq hd).le) _
  · exact le_rfl

theorem burnMu_nonneg (hq : 1 ≤ q) (hd : 1 ≤ d) : 0 ≤ burnMu q d := by
  have := (colourAlpha_pos hq hd).le
  unfold burnMu
  positivity

/-- `1 - μ ≥ 9 / (25 d)`. -/
theorem burnMu_le (hq : 2 ≤ q) (hd : 2 ≤ d) : burnMu q d ≤ 1 - 9 / (25 * (d : ℝ)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < q := by linarith
  set Q : ℝ := (q : ℝ) ^ 2 with hQ
  have hQ4 : 4 ≤ Q := by rw [hQ]; nlinarith only [hq2]
  have hQ0 : 0 < Q := by linarith
  set a := colourAlpha q d with ha
  have ha0 : 0 < a := colourAlpha_pos (by omega) (by omega)
  have h1a : 1 - a = (Q - 1) / (Q * d) := by
    rw [ha, colourAlpha, ← hQ]
    field_simp
    ring
  have halow : (Q + 1) / (2 * Q) ≤ a := by
    have h1 : 1 - a ≤ (Q - 1) / (Q * 2) := by
      rw [h1a]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) (mul_le_mul_of_nonneg_left hd2 hQ0.le)
    have e : (Q + 1) / (2 * Q) = 1 - (Q - 1) / (Q * 2) := by field_simp; ring
    rw [e]; linarith
  have hinv : a⁻¹ ≤ 2 * Q / (Q + 1) := by
    have h := inv_anti₀ (by positivity) halow
    rwa [inv_div] at h
  have e : burnMu q d = 1 - (1 - a) * (Q - a⁻¹) / (Q + 1) := by
    unfold burnMu
    rw [← ha, hQ]
    field_simp
    ring
  have h2 : Q * (Q - 1) / (Q + 1) ≤ Q - a⁻¹ := by
    have e2 : Q * (Q - 1) / (Q + 1) = Q - 2 * Q / (Q + 1) := by field_simp; ring
    rw [e2]; linarith
  have h3 : 9 / (25 * (d : ℝ)) ≤ (1 - a) * (Q - a⁻¹) / (Q + 1) := by
    have h4 : (Q - 1) / (Q * d) * (Q * (Q - 1) / (Q + 1)) / (Q + 1) ≤ (1 - a) * (Q - a⁻¹) / (Q + 1) := by
      rw [h1a]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
        (div_nonneg (by linarith) (by positivity))) (by positivity)
    refine le_trans ?_ h4
    have e3 : (Q - 1) / (Q * d) * (Q * (Q - 1) / (Q + 1)) / (Q + 1) = (Q - 1) ^ 2 / (d * (Q + 1) ^ 2) := by
      field_simp
    rw [e3, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 3 * (Q + 1) ≤ 5 * (Q - 1) := by linarith
    have h6 : (3 * (Q + 1)) ^ 2 ≤ (5 * (Q - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ d)
    linarith
  rw [e]; linarith

theorem burnMu_le_one (hq : 2 ≤ q) (hd : 2 ≤ d) : burnMu q d ≤ 1 := by
  have h : (0 : ℝ) ≤ 9 / (25 * (d : ℝ)) := by positivity
  linarith [burnMu_le hq hd]

/-! ## The backward recursion -/

/-- The gate `e` crosses the boundary of `A`. -/
def Crosses (e : Edge n) (A : Finset (Fin n)) : Prop := ¬(e.1.1 ∈ A ↔ e.1.2 ∈ A)

section Walk

variable {α : Type} [Fintype α] [DecidableEq α]

local notation "LatW" => Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ

/-- `h(A) = q^{|A|} tr(Ω_{ij,A} σ)`. -/
def walkH (i : Fin (r + 1)) (j : Fin (r' + 1)) (σ : LatW) (A : Finset (Fin n)) : ℝ :=
  (q : ℝ) ^ A.card * (latPair α A i j * σ).trace.re

omit [Fintype α] in
theorem re_trace_latPair_gateCE [Fintype α] (e : Edge n) (A : Finset (Fin n)) (i : Fin (r + 1))
    (j : Fin (r' + 1)) (σ : LatW) :
    (latPair α A i j * gateCE (r + 1) (r' + 1) α e σ).trace =
      (gateCE (q := q) (r + 1) (r' + 1) α e (latPair α A i j) * σ).trace :=
  ((isCondExp_gateCE (r + 1) (r' + 1) α e).trace_mul _ _).symm

theorem walkH_gate_of_not_crosses (hq : 2 ≤ q) {e : Edge n} {A : Finset (Fin n)} (h : ¬ Crosses e A)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (σ : LatW) :
    walkH i j (gateCE (r + 1) (r' + 1) α e σ) A = walkH i j σ A := by
  have h' : e.1.1 ∈ A ↔ e.1.2 ∈ A := not_not.1 h
  have hfix : gateCE (q := q) (r + 1) (r' + 1) α e (latPair α A i j) = latPair α A i j := by
    by_cases hx : e.1.1 ∈ A
    · exact gateCE_latPair_of_subset α hq e hx (h'.1 hx) i j
    · exact gateCE_latPair_of_not_mem α (by omega) e hx (fun hy => hx (h'.2 hy)) i j
  rw [walkH, walkH, re_trace_latPair_gateCE, hfix]

/-- At a crossing gate `h(A)` becomes `q/(q²+1)` times the sum over the two neighbouring sets. -/
theorem walkH_gate_of_crosses (hq : 2 ≤ q) {e : Edge n} {A : Finset (Fin n)} (h : Crosses e A)
    (i : Fin (r + 1)) (j : Fin (r' + 1)) (σ : LatW) :
    ∃ Am Ap : Finset (Fin n), Am.card + 1 = A.card ∧ Ap.card = A.card + 1 ∧
      walkH i j (gateCE (r + 1) (r' + 1) α e σ) A =
        (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (walkH i j σ Am + walkH i j σ Ap) := by
  have key : ∀ (Am Ap : Finset (Fin n)), Am.card + 1 = A.card → Ap.card = A.card + 1 →
      gateCE (q := q) (r + 1) (r' + 1) α e (latPair α A i j) =
        ((q : ℂ) ^ 2 + 1)⁻¹ • latPair α Am i j + ((q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1)) • latPair α Ap i j →
      walkH i j (gateCE (r + 1) (r' + 1) α e σ) A =
        (q : ℝ) / ((q : ℝ) ^ 2 + 1) * (walkH i j σ Am + walkH i j σ Ap) := by
    intro Am Ap hm hp he
    have c1 : ((q : ℂ) ^ 2 + 1)⁻¹ = ((((q : ℝ) ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have c2 : (q : ℂ) ^ 2 / ((q : ℂ) ^ 2 + 1) = (((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    unfold walkH
    rw [re_trace_latPair_gateCE, he, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul,
      trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul, c1, c2, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← hm, hp, ← hm]
    ring
  by_cases hx : e.1.1 ∈ A
  · have hy : e.1.2 ∉ A := fun hy => h ⟨fun _ => hy, fun _ => hx⟩
    refine ⟨A.erase e.1.1, insert e.1.2 A, Finset.card_erase_add_one hx, Finset.card_insert_of_notMem hy,
      key _ _ (Finset.card_erase_add_one hx) (Finset.card_insert_of_notMem hy)
        (gateCE_latPair_cross α hq e hx hy i j)⟩
  · have hy : e.1.2 ∈ A := by
      by_contra hy
      exact h ⟨fun h' => absurd h' hx, fun h' => absurd h' hy⟩
    refine ⟨A.erase e.1.2, insert e.1.1 A, Finset.card_erase_add_one hy, Finset.card_insert_of_notMem hx,
      key _ _ (Finset.card_erase_add_one hy) (Finset.card_insert_of_notMem hx)
        (gateCE_latPair_cross' α hq e hy hx i j)⟩

/-- The bound `h ≤ q^{-|A|} + c g(A)` for every `A`. -/
def Barrier (d : ℕ) (i : Fin (r + 1)) (j : Fin (r' + 1)) (σ : LatW) (c : ℝ) : Prop :=
  ∀ A : Finset (Fin n), walkH i j σ A ≤ ((q : ℝ) ^ A.card)⁻¹ + c * burnG q d A

/-- **The barrier under a list of gates**: it is preserved, and on the sets crossed by some gate of the list the
second term gains the factor `μ`. -/
theorem walk_list (hq : 2 ≤ q) (hd : 2 ≤ d) (i : Fin (r + 1)) (j : Fin (r' + 1)) {σ : LatW} {c : ℝ} (hc : 0 ≤ c)
    (h : Barrier d i j σ c) (l : List (Edge n)) :
    Barrier d i j (chanList (r + 1) (r' + 1) α l σ) c ∧
      ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ Finset.univ → (∃ e ∈ l, Crosses e A) →
        walkH i j (chanList (r + 1) (r' + 1) α l σ) A ≤
          ((q : ℝ) ^ A.card)⁻¹ + c * burnMu q d * burnG q d A := by
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  induction l using List.reverseRecOn with
  | nil => exact ⟨h, fun A _ _ ⟨e, he, _⟩ => by simp at he⟩
  | append_singleton l e ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have estep : chanList (r + 1) (r' + 1) α (l ++ [e]) σ =
        gateCE (r + 1) (r' + 1) α e (chanList (r + 1) (r' + 1) α l σ) := by
      rw [chanList_append]; rfl
    set τ := chanList (r + 1) (r' + 1) α l σ with hτ
    -- a crossing gate, applied last
    have hcross : ∀ A : Finset (Fin n), Crosses e A →
        walkH i j (gateCE (r + 1) (r' + 1) α e τ) A ≤
          ((q : ℝ) ^ A.card)⁻¹ + c * burnMu q d * burnG q d A := by
      intro A hA
      obtain ⟨Am, Ap, hm, hp, heq⟩ := walkH_gate_of_crosses hq hA i j τ
      have hne : A ≠ ∅ := by
        rintro rfl; exact hA (by simp)
      have hnu : A ≠ Finset.univ := by
        rintro rfl; exact hA (by simp)
      have hG : burnG q d A = ((q : ℝ) * colourAlpha q d) ^ A.card := ite_eq_right (not_or.2 ⟨hne, hnu⟩)
      set β := (q : ℝ) * colourAlpha q d with hβ
      have hβ0 : 0 < β := mul_pos hq0 (colourAlpha_pos hq1 hd1)
      have h1 := ih1 Am
      have h2 := ih1 Ap
      have g1 := mul_le_mul_of_nonneg_left (burnG_le hq1 hd1 Am) hc
      have g2 := mul_le_mul_of_nonneg_left (burnG_le hq1 hd1 Ap) hc
      rw [← hβ] at g1 g2
      have hk : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by positivity
      rw [heq, hG]
      refine (mul_le_mul_of_nonneg_left (add_le_add (h1.trans (add_le_add le_rfl g1))
        (h2.trans (add_le_add le_rfl g2))) hk).trans (le_of_eq ?_)
      rw [burnMu, ← hβ, hp, ← hm]
      simp only [pow_succ]
      field_simp
      ring
    have hmono : ∀ A : Finset (Fin n), c * burnMu q d * burnG q d A ≤ c * burnG q d A := fun A =>
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc (burnMu_le_one hq hd)) (burnG_nonneg hq1 hd1 A)
    rw [estep]
    constructor
    · intro A
      by_cases hA : Crosses e A
      · exact (hcross A hA).trans (add_le_add le_rfl (hmono A))
      · rw [walkH_gate_of_not_crosses hq hA]; exact ih1 A
    · intro A hne hnu hex
      by_cases hA : Crosses e A
      · exact hcross A hA
      · rw [walkH_gate_of_not_crosses hq hA]
        obtain ⟨f, hf, hfA⟩ := hex
        rcases List.mem_append.1 hf with hf | hf
        · exact ih2 A hne hnu ⟨f, hf, hfA⟩
        · rw [List.mem_singleton] at hf
          exact absurd (hf ▸ hfA) hA

/-! ## Sweeps of a connected graph -/

theorem exists_crosses_of_sweep {G : SimpleGraph (Fin n)} (hG : G.Connected) {B : List (Edge n)}
    (hB : ∀ u v, G.Adj u v → ∃ e ∈ B, edgeSym e = s(u, v)) {A : Finset (Fin n)} (hne : A ≠ ∅)
    (hnu : A ≠ Finset.univ) : ∃ e ∈ B, Crosses e A := by
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ A := by
    by_contra h
    push Not at h
    exact hnu (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨dt, -, h1, h2⟩ := p.exists_boundary_dart (A : Set (Fin n)) hu hv
  obtain ⟨e, he, hs⟩ := hB _ _ dt.adj
  refine ⟨e, he, ?_⟩
  have h1' : dt.fst ∈ A := h1
  have h2' : dt.snd ∉ A := h2
  unfold edgeSym at hs
  unfold Crosses
  rcases Sym2.eq_iff.1 hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]; tauto
  · rw [a, b]; tauto

theorem walk_sweeps (hq : 2 ≤ q) (hd : 2 ≤ d) (i : Fin (r + 1)) (j : Fin (r' + 1)) {G : SimpleGraph (Fin n)}
    (hG : G.Connected) {Bs : ℕ → List (Edge n)} (hB : ∀ t u v, G.Adj u v → ∃ e ∈ Bs t, edgeSym e = s(u, v))
    {σ : LatW} {c : ℝ} (hc : 0 ≤ c) (h : Barrier d i j σ c) (T : ℕ) :
    Barrier d i j (chanList (r + 1) (r' + 1) α (winList Bs T) σ) (c * burnMu q d ^ T) := by
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by omega
  have hμ := burnMu_nonneg hq1 hd1
  induction T with
  | zero => rwa [pow_zero, mul_one]
  | succ T ih =>
    have hc' : 0 ≤ c * burnMu q d ^ T := mul_nonneg hc (pow_nonneg hμ T)
    obtain ⟨h1, h2⟩ := walk_list (α := α) hq hd i j hc' ih (Bs T)
    rw [winList, chanList_append]
    intro A
    rw [pow_succ, ← mul_assoc]
    by_cases hA : A = ∅ ∨ A = Finset.univ
    · have hz : burnG q d A = 0 := ite_eq_left hA
      have := h1 A
      rw [hz, mul_zero] at this ⊢
      exact this
    · rw [not_or] at hA
      exact h2 A hA.1 hA.2 (exists_crosses_of_sweep hG (hB T) hA.1 hA.2)

/-- **The cap after the burn-in.** A harmonic state with `tr(Ω_{ij,A} σ) ≤ D₀ α^{|A|}` for all `A`, followed by
`T ≥ 3 d (log D₀ + 2 L log q)` sweeps of a connected graph and any further gates `l`, has
`tr(Ω_{ij,S} ·) ≤ 2 u_S` for every `|S| ≤ L`. -/
theorem cap_of_bell_bounds (hq : 2 ≤ q) (hd : 2 ≤ d) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {Bs : ℕ → List (Edge n)} (hB : ∀ t u v, G.Adj u v → ∃ e ∈ Bs t, edgeSym e = s(u, v))
    {σ : LatW} (hσ : σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * σ = σ) {D₀ : ℝ} (hD : 1 ≤ D₀)
    (hbell : ∀ (A : Finset (Fin n)) (i : Fin (r + 1)) (j : Fin (r' + 1)),
      (latPair α A i j * σ).trace.re ≤ D₀ * colourAlpha q d ^ A.card)
    {L T : ℕ} (hT : 3 * (d : ℝ) * (Real.log D₀ + 2 * L * Real.log q) ≤ T) (l : List (Edge n))
    (S : Finset (Fin n)) (hS : S.card ≤ L) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair α S i j * chanList (r + 1) (r' + 1) α (winList Bs T ++ l) σ).trace.re ≤ 2 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  have hd1 : 1 ≤ d := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hα0 := colourAlpha_pos (d := d) hq1 hd1
  have hα1 := colourAlpha_le_one (d := d) hq1
  have hμ0 := burnMu_nonneg (d := d) hq1 hd1
  have hD0 : 0 < D₀ := by linarith
  have base : Barrier d i j σ D₀ := by
    intro A
    unfold walkH burnG
    split_ifs with h
    · rcases h with rfl | rfl
      · rw [latPair_empty hq1, Matrix.one_mul, hσ.2]
        simp
      · rw [latPair_univ, globalPair_weight_eq_zero hσ.1 hQ, mul_zero, mul_zero, add_zero]
        positivity
    · have h1 := mul_le_mul_of_nonneg_left (hbell A i j) (pow_nonneg hq0.le A.card)
      have e : (q : ℝ) ^ A.card * (D₀ * colourAlpha q d ^ A.card) = D₀ * ((q : ℝ) * colourAlpha q d) ^ A.card := by
        rw [mul_pow]; ring
      have h2 : (0 : ℝ) ≤ ((q : ℝ) ^ A.card)⁻¹ := by positivity
      linarith
  have h1 := walk_sweeps hq hd i j hG hB hD0.le base T
  have h2 := (walk_list (α := α) hq hd i j (mul_nonneg hD0.le (pow_nonneg hμ0 T)) h1 l).1 S
  rw [← chanList_append] at h2
  -- `D₀ μ^T ≤ q^{-2L}`
  have hX : 0 ≤ Real.log D₀ + 2 * L * Real.log q := by
    have := Real.log_nonneg hD
    have := Real.log_nonneg hqR
    positivity
  have hsmall : D₀ * burnMu q d ^ T ≤ (((q : ℝ) ^ L) ^ 2)⁻¹ := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h3 : burnMu q d ≤ Real.exp (-(9 / (25 * (d : ℝ)))) :=
      (burnMu_le hq hd).trans (Real.one_sub_le_exp_neg _)
    have h4 : burnMu q d ^ T ≤ Real.exp (-(Real.log D₀ + 2 * L * Real.log q)) := by
      refine (pow_le_pow_left₀ hμ0 h3 T).trans ?_
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ 9 / (25 * (d : ℝ)) by positivity)
      have e : 9 / (25 * (d : ℝ)) * (3 * (d : ℝ) * (Real.log D₀ + 2 * L * Real.log q)) =
          27 / 25 * (Real.log D₀ + 2 * L * Real.log q) := by field_simp; ring
      have e2 : (T : ℝ) * -(9 / (25 * (d : ℝ))) = -(9 / (25 * (d : ℝ)) * T) := by ring
      rw [e2]; linarith
    refine (mul_le_mul_of_nonneg_left h4 hD0.le).trans (le_of_eq ?_)
    have e : Real.exp (2 * L * Real.log q) = ((q : ℝ) ^ L) ^ 2 := by
      rw [← pow_mul, ← Real.exp_log (pow_pos hq0 (L * 2)), Real.log_pow]
      congr 1; push_cast; ring
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hD0, e, ← mul_assoc,
      mul_inv_cancel₀ hD0.ne', one_mul]
  have hu : bellU q S = (((q : ℝ) ^ S.card) ^ 2)⁻¹ := rfl
  have hLS : (((q : ℝ) ^ L) ^ 2)⁻¹ ≤ bellU q S := by
    rw [hu]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hqR hS) 2)
  -- conclude
  have hG' : burnG q d S * ((q : ℝ) ^ S.card)⁻¹ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (burnG_le hq1 hd1 S) (by positivity)).trans ?_
    rw [mul_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
    exact pow_le_one₀ hα0.le hα1
  have h6 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ ((q : ℝ) ^ S.card)⁻¹ by positivity)
  unfold walkH at h6
  rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul] at h6
  have e : (((q : ℝ) ^ S.card)⁻¹ + D₀ * burnMu q d ^ T * burnG q d S) * ((q : ℝ) ^ S.card)⁻¹ =
      bellU q S + D₀ * burnMu q d ^ T * (burnG q d S * ((q : ℝ) ^ S.card)⁻¹) := by
    rw [hu, ← inv_pow, ← inv_pow]; ring
  have h7 : D₀ * burnMu q d ^ T * (burnG q d S * ((q : ℝ) ^ S.card)⁻¹) ≤ D₀ * burnMu q d ^ T :=
    mul_le_of_le_one_right (mul_nonneg hD0.le (pow_nonneg hμ0 T)) hG'
  linarith

/-! ## Channel facts -/

theorem chanList_one (l : List (Edge n)) : chanList (q := q) (r + 1) (r' + 1) α l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    show chanList (r + 1) (r' + 1) α l (gateCE (r + 1) (r' + 1) α e 1) = 1
    rw [(isCondExp_gateCE (r + 1) (r' + 1) α e).map_one, ih]

theorem trace_mul_chanList (l : List (Edge n)) (M X : LatW) :
    (M * chanList (r + 1) (r' + 1) α l X).trace = (chanList (r + 1) (r' + 1) α l.reverse M * X).trace := by
  induction l generalizing M X with
  | nil => rfl
  | cons e l ih =>
    change (M * chanList (r + 1) (r' + 1) α l (gateCE (r + 1) (r' + 1) α e X)).trace = _
    rw [ih, ← (isCondExp_gateCE (r + 1) (r' + 1) α e).trace_mul, List.reverse_cons, chanList_append]
    rfl

/-- Closeness in half trace norm survives any gates. -/
theorem effClose_chanList {ρ σ : LatW} {β : ℝ} (h : EffClose ρ σ β) (l : List (Edge n)) :
    EffClose (chanList (r + 1) (r' + 1) α l ρ) (chanList (r + 1) (r' + 1) α l σ) β := by
  intro M hM hM1
  rw [trace_mul_chanList, trace_mul_chanList]
  refine h _ (posSemidef_chanList _ _ α _ hM) ?_
  have h1 := posSemidef_chanList (r + 1) (r' + 1) α l.reverse hM1
  rwa [map_sub, chanList_one] at h1

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite matrix with no weight on a projection is killed by it. -/
theorem proj_mul_eq_zero_of_trace {κ : Type*} [Fintype κ] [DecidableEq κ] {P X : Matrix κ κ ℂ} (hP : IsProj P)
    (hX : X.PosSemidef) (h : (P * X).trace.re = 0) : P * X = 0 := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.2 hX)
  have e : (C * P)ᴴ * (C * P) = P * (star C * C) * P := by
    rw [conjTranspose_mul, hP.1, star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  have htr : ((C * P)ᴴ * (C * P)).trace = 0 := by
    have hpsd := posSemidef_conjTranspose_mul_self (C * P)
    have him := (Complex.nonneg_iff.1 hpsd.trace_nonneg).2
    have hre : ((C * P)ᴴ * (C * P)).trace.re = 0 := by
      rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.2]; exact h
    exact Complex.ext (by simpa using hre) (by simpa using him.symm)
  have h0 : C * P = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 htr
  have h1 : P * star C = 0 := by
    have := congrArg conjTranspose h0
    rwa [conjTranspose_mul, hP.1, conjTranspose_zero, ← star_eq_conjTranspose] at this
  rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]

/-- Gates preserve the weight of a global pair projector. -/
theorem trace_globalPair_chanList (hq : 2 ≤ q) (i : Fin (r + 1)) (j : Fin (r' + 1)) (l : List (Edge n)) (X : LatW) :
    (globalPair α i j * chanList (r + 1) (r' + 1) α l X).trace = (globalPair α i j * X).trace := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    change (globalPair α i j * chanList (r + 1) (r' + 1) α l (gateCE (r + 1) (r' + 1) α e X)).trace = _
    rw [ih, ← latPair_univ, re_trace_latPair_gateCE, gateCE_latPair_of_subset α hq e (Finset.mem_univ _)
      (Finset.mem_univ _)]

/-- Gates preserve harmonicity of positive semidefinite operators. -/
theorem harmonic_chanList (hq : 2 ≤ q) (l : List (Edge n)) {σ : LatW} (hσ : σ.PosSemidef)
    (h : (1 - pairProj (n := n) (q := q) r r' α) * σ = σ) :
    (1 - pairProj (n := n) (q := q) r r' α) * chanList (r + 1) (r' + 1) α l σ =
      chanList (r + 1) (r' + 1) α l σ := by
  have h0 : ∀ i j, globalPair (n := n) (q := q) α i j * chanList (r + 1) (r' + 1) α l σ = 0 := by
    intro i j
    refine proj_mul_eq_zero_of_trace ?_ (posSemidef_chanList _ _ α _ hσ) ?_
    · rw [← latPair_univ]
      exact ⟨conjTranspose_latPair α _ i j, latPair_mul_self α (by omega) _ i j⟩
    · rw [trace_globalPair_chanList hq]
      exact globalPair_weight_eq_zero hσ h i j
  rw [Matrix.sub_mul, Matrix.one_mul, pairProj_mul_eq_zero h0, sub_zero]

/-- The maximally mixed state has Bell weights exactly `u_S`. -/
theorem re_trace_latPair_div (hq : 1 ≤ q) [Nonempty (PReg n q r r' × α)] (S : Finset (Fin n))
    (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (latPair (q := q) α S i j).trace.re / (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ) = bellU q S := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hrest : (0 : ℝ) < Fintype.card (PReg n q r r' × α) := by exact_mod_cast Fintype.card_pos
  have htr : (latPair (q := q) α S i j).trace =
      (regionEpr (q := q) S).trace * (Fintype.card (PReg n q r r' × α) : ℂ) := by
    rw [latPair, Rqc.trace_submatrix_equiv, trace_kronecker, trace_one]
  have hcard : Fintype.card (PReg n q (r + 1) (r' + 1) × α) =
      (q ^ n * q ^ n) * Fintype.card (PReg n q r r' × α) := by
    rw [Fintype.card_congr (pairSplit α i j), Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have e : (regionEpr (q := q) S).trace * (Fintype.card (PReg n q r r' × α) : ℂ) =
      (((((q : ℝ) ^ (n - S.card)) ^ 2 * Fintype.card (PReg n q r r' × α)) : ℝ) : ℂ) := by
    rw [trace_regionEpr hq]
    push_cast
    rfl
  have h1 : (q : ℝ) ^ n = (q : ℝ) ^ (n - S.card) * (q : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  rw [htr, e, Complex.ofReal_re, hcard, bellU, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, h1]
  field_simp

/-! ## The seed -/

/-- A seed with `(1,1)` error `η`, on a harmonic state, gives the marginal hypothesis of `simultaneous_bell`. -/
theorem pairMarg_of_seed (hq : 2 ≤ q) (hn : 1 ≤ n) {a : ℕ} (W : Fin a → Edge n) {η : ℝ}
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 η) {ρ : LatW}
    (hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ) :
    PairMarg (chanList (r + 1) (r' + 1) α (List.ofFn W) ρ) η := by
  intro i j M hM hM1
  have hq1 : 1 ≤ q := by omega
  have hd := two_le_card_reg hq hn
  set ps := pairSplit (n := n) (q := q) (r := r) (r' := r') α i j with hps
  set ρ' := ρ.submatrix ps.symm ps.symm with hρ'def
  have hρ' : ρ' ∈ Rqc.stateSet ((Reg n q × Reg n q) × (PReg n q r r' × α)) :=
    ⟨hρ.1.submatrix _, by rw [hρ'def, Rqc.trace_submatrix_equiv]; exact hρ.2⟩
  set t := pairTest M hM hM1 ρ' hρ' with htdef
  have hpt : ∀ U : Matrix (Reg n q) (Reg n q) ℂ, U ∈ unitaryGroup (Reg n q) ℂ →
      (pairLift α i j M * ((parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ))ᴴ)).trace.re = parProb t U true := by
    intro U hU
    rw [htdef, parProb_pairTest_true]
    congr 1
    have hR : parRep (r + 1) (r' + 1) U ⊗ₖ (1 : Matrix α α ℂ) =
        ((U ⊗ₖ U.map star) ⊗ₖ (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))).submatrix ps ps := by
      rw [← parRep_kron_one_submatrix_pairSplit, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hρs : ρ = ρ'.submatrix ps ps := by
      rw [hρ'def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    have hRu : (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ))ᴴ * (parRep r r' U ⊗ₖ (1 : Matrix α α ℂ)) = 1 :=
      Rqc.mem_unitaryGroup_iff_conjTranspose_mul.1 (parRep_kron_one_mem r r' α hU)
    rw [pairLift, hR, hρs, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_mul_equiv, Rqc.trace_submatrix_equiv]
    exact trace_kron_conj_eq M (U ⊗ₖ U.map star) hRu ρ'
  have hcirc : (pairLift α i j M * chanList (r + 1) (r' + 1) α (List.ofFn W) ρ).trace.re =
      lawAvg W (fun U => parProb t U true) := by
    rw [← circChan_eq_chanList, circChan, ← integral_re_trace_mul (gateMeasure q a) (pairLift α i j M)
      (fun g => (parRep (r + 1) (r' + 1) (circuit W g) ⊗ₖ (1 : Matrix α α ℂ)) * ρ *
        (parRep (r + 1) (r' + 1) (circuit W g) ⊗ₖ (1 : Matrix α α ℂ))ᴴ)
      (fun i j => integrable_gate_of_continuous
        ((continuous_circConj (r + 1) (r' + 1) α W ρ).matrix_elem i j))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => hpt _ (circuit_mem_unitary W g))
  have htest : lawAvg W (fun U => parProb t U true) ≤ haarLaw (fun U => parProb t U true) + η := by
    let _ : DecidableEq (PReg n q 1 1 × (PReg n q r r' × α)) :=
      @instDecidableEqProd _ _ inferInstance inferInstance
    have h := hW _ Bool t
    unfold parErr tv at h
    rw [Fintype.sum_bool] at h
    have hsum : ∀ X, X.trace.re = 1 → (t.M true * X).trace.re + (t.M false * X).trace.re = 1 := fun X hX => by
      rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul]
      have hs := t.M_sum
      rw [Fintype.sum_bool] at hs
      rw [hs, Matrix.one_mul, hX]
    have hl := hsum (circChan 1 1 _ W t.ρ) (by
      rw [circChan_eq_chanList, trace_chanList, t.ρ_trace, Complex.one_re])
    have hh := hsum (haarCE 1 1 _ t.ρ) (by
      rw [(isCondExp_haarCE 1 1 _).trace, t.ρ_trace, Complex.one_re])
    rw [← lawAvg_parProb, ← lawAvg_parProb] at hl
    rw [← haarLaw_parProb, ← haarLaw_parProb] at hh
    have e : |lawAvg W (fun U => parProb t U false) - haarLaw (fun U => parProb t U false)| =
        |lawAvg W (fun U => parProb t U true) - haarLaw (fun U => parProb t U true)| := by
      rw [← abs_neg]; congr 1; linarith
    rw [e] at h
    have := le_abs_self (lawAvg W (fun U => parProb t U true) - haarLaw (fun U => parProb t U true))
    linarith
  -- the Haar value
  have hzero : ((Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ').trace =
      0 := by
    set D : ℂ := (Fintype.card (Reg n q) : ℂ) with hD
    have hD0 : D ≠ 0 := by rw [hD]; exact_mod_cast (by omega : Fintype.card (Reg n q) ≠ 0)
    set Ω := globalPair (n := n) (q := q) α i j with hΩ
    have hΩΩ : Ω * Ω = Ω := by
      rw [hΩ, ← latPair_univ, latPair_mul_self α hq1]
    have hΩh : Ωᴴ = Ω := by
      rw [hΩ, globalPair_eq, conjTranspose_kronecker, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_one]
    have h0 : (Ω * ρ).trace = 0 := by
      have hpsd := hρ.1.mul_mul_conjTranspose_same Ω
      rw [hΩh] at hpsd
      have e : (Ω * ρ * Ω).trace = (Ω * ρ).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hΩΩ]
      have him := (Complex.nonneg_iff.1 hpsd.trace_nonneg).2
      rw [e] at him
      exact Complex.ext (by simpa using globalPair_weight_eq_zero hρ.1 hQ i j) (by simpa using him.symm)
    have e : (Rqc.eprOp (Reg n q) ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ' =
        D • ((Ω * ρ).submatrix ps.symm ps.symm) := by
      rw [hρ'def, ← submatrix_mul_equiv Ω ρ ps.symm ps.symm ps.symm, hΩ, globalPair, ← hps,
        submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, smul_kronecker, Matrix.smul_mul, smul_smul,
        ← hD, mul_inv_cancel₀ hD0, one_smul]
    rw [e, trace_smul, Rqc.trace_submatrix_equiv, h0, smul_zero]
  have hhaar : haarLaw (fun U => parProb t U true) = (M * tauPair n q).trace.re := by
    have hpt' : ∀ U : StrongDesign.UG (Reg n q), parProb t (U : Matrix (Reg n q) (Reg n q) ℂ) true =
        ((M ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
          ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ' *
          (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ))ᴴ)).trace.re := fun U => by
      rw [htdef, parProb_pairTest_true]
    have hcont : Continuous fun U : Rqc.UGι (Reg n q) =>
        ((M ⊗ₖ (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) *
          ((((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ)) * ρ' *
          (((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ))ᴴ)).trace := by
      have hk : Continuous fun U : Rqc.UGι (Reg n q) =>
          ((U : Matrix (Reg n q) (Reg n q) ℂ) ⊗ₖ (U : Matrix (Reg n q) (Reg n q) ℂ).map star) ⊗ₖ
            (1 : Matrix (PReg n q r r' × α) (PReg n q r r' × α) ℂ) := by
        refine continuous_matrix fun p p' => ?_
        simp only [kroneckerMap_apply, map_apply]
        exact ((continuous_subtype_val.matrix_elem _ _).mul
          ((continuous_subtype_val.matrix_elem _ _).star)).mul continuous_const
      exact (continuous_const.matrix_mul ((hk.matrix_mul continuous_const).matrix_mul
        hk.matrix_conjTranspose)).matrix_trace
    have hre := integral_re (𝕜 := ℂ) (μ := Rqc.haarι (Reg n q)) (Rqc.integrable_of_cont hcont)
    simp only [RCLike.re_to_complex] at hre
    unfold haarLaw
    simp_rw [hpt']
    refine hre.trans (congrArg Complex.re ?_)
    refine (Rqc.integral_trace_mixed11_kron hd M ρ').trans ?_
    have htr : ρ'.trace = 1 := trace_eq_one_of_mem_stateSet hρ'
    rw [hzero, htr, tauPair, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, trace_smul,
      trace_sub, trace_smul]
    simp only [smul_eq_mul]
    ring
  rw [hcirc, ← hhaar]
  exact htest

/-! ## Seed and burn-in -/

/-- **A seed of constant accuracy and a burn-in.** Sector `(r + 1, r' + 1)`, `d ≥ 2, r + 1, r' + 1`; a seed `W` with
`(1,1)` error `η`, `8 (r+1)(r'+1) η ≤ 1`, on a harmonic state `ρ₀`; then `T ≥ 3 d (log max(4, η⁻¹) + 2 L log q)`
sweeps of a connected graph. There is a harmonic state `σ` such that

* after any further gates `l`, the true state is within half trace norm `√(4 (r+1)(r'+1) η)` of `σ` evolved by `l`;
* `σ` evolved by any gates `l`, also mixed with the maximally mixed state, has `tr(K_S ·) ≤ 3 u_S` for `|S| ≤ L`.

The count does not depend on `n` except through `L`. -/
theorem seed_burn_in (hq : 2 ≤ q) (hn : 1 ≤ n) (hd : 2 ≤ d) (hr : r + 1 ≤ d) (hr' : r' + 1 ≤ d)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) {Bs : ℕ → List (Edge n)}
    (hB : ∀ t u v, G.Adj u v → ∃ e ∈ Bs t, edgeSym e = s(u, v)) {a : ℕ} (W : Fin a → Edge n) {η : ℝ}
    (hη : 0 < η) (hη1 : 8 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * η ≤ 1)
    (hW : ParErrLe (lawAvg (q := q) W) 1 1 η) {ρ₀ : LatW}
    (hρ₀ : ρ₀ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α))
    (hQ : (1 - pairProj (n := n) (q := q) r r' α) * ρ₀ = ρ₀) {L T : ℕ}
    (hT : 3 * (d : ℝ) * (Real.log (max 4 η⁻¹) + 2 * L * Real.log q) ≤ T) :
    ∃ σ : LatW, σ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) ∧
      (1 - pairProj (n := n) (q := q) r r' α) * σ = σ ∧
      (∀ l : List (Edge n), EffClose
        (chanList (r + 1) (r' + 1) α (List.ofFn W ++ winList Bs T ++ l) ρ₀)
        (chanList (r + 1) (r' + 1) α l σ) (Real.sqrt (4 * (((r : ℝ) + 1) * ((r' : ℝ) + 1)) * η))) ∧
      ∀ (l : List (Edge n)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → ∀ S : Finset (Fin n), S.card ≤ L →
        (bellK α S * chanList (r + 1) (r' + 1) α l (Rqc.mixId δ σ)).trace.re ≤ 3 * bellU q S := by
  have hq1 : 1 ≤ q := by omega
  set ρ := chanList (r + 1) (r' + 1) α (List.ofFn W) ρ₀ with hρdef
  have hρ : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × α) := mem_stateSet_chanList _ _ α _ hρ₀
  have hQρ : (1 - pairProj (n := n) (q := q) r r' α) * ρ = ρ := harmonic_chanList hq _ hρ₀.1 hQ
  obtain ⟨σ₀, hσ₀, hQσ, hclose, hbell⟩ := simultaneous_bell hq hn hr hr' hη hη1 hρ hQρ
    (pairMarg_of_seed hq hn W hW hρ₀ hQ)
  refine ⟨chanList (r + 1) (r' + 1) α (winList Bs T) σ₀, mem_stateSet_chanList _ _ α _ hσ₀,
    harmonic_chanList hq _ hσ₀.1 hQσ, fun l => ?_, fun l δ hδ0 hδ1 S hS => ?_⟩
  · rw [List.append_assoc, chanList_append, ← hρdef, ← chanList_append (r + 1) (r' + 1) α (winList Bs T) l σ₀]
    exact effClose_chanList hclose _
  · have hne : Nonempty (PReg n q r r' × α) := by
      rcases isEmpty_or_nonempty (PReg n q (r + 1) (r' + 1) × α) with h | h
      · have := hρ₀.2
        simp [Matrix.trace] at this
      · obtain ⟨w⟩ := h
        exact ⟨(pairSplit α 0 0 w).2⟩
    refine re_trace_bellK_le_of_latPair fun i j => ?_
    have hD : (1 : ℝ) ≤ max 4 η⁻¹ := le_trans (by norm_num) (le_max_left _ _)
    have h1 := cap_of_bell_bounds hq hd hG hB hσ₀ hQσ hD hbell hT l S hS i j
    rw [chanList_append] at h1
    set τ := chanList (r + 1) (r' + 1) α l (chanList (r + 1) (r' + 1) α (winList Bs T) σ₀) with hτ
    have hu : (0 : ℝ) ≤ bellU q S := by unfold bellU; positivity
    have hmix : (latPair α S i j * chanList (r + 1) (r' + 1) α l
          (Rqc.mixId δ (chanList (r + 1) (r' + 1) α (winList Bs T) σ₀))).trace.re =
        (1 - δ) * (latPair α S i j * τ).trace.re + δ * bellU q S := by
      have e : (δ / (Fintype.card (PReg n q (r + 1) (r' + 1) × α) : ℝ)) * (latPair (q := q) α S i j).trace.re =
          δ * bellU q S := by
        rw [← re_trace_latPair_div (α := α) hq1 S i j]; ring
      rw [Rqc.mixId, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, chanList_one, ← hτ,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul, trace_smul,
        Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, e]
    rw [hmix]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - δ by linarith)
    have h3 : (1 - δ) * (2 * bellU q S) ≤ 2 * bellU q S :=
      mul_le_of_le_one_left (by linarith) (by linarith)
    have h4 : δ * bellU q S ≤ bellU q S := mul_le_of_le_one_left hu hδ1
    linarith

end Walk

end StrongKDesign.SweepColour

end
