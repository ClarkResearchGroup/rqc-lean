import Designs.TwoCopies.VoterReduction.Coins
import Designs.Model.TwoQueries.WindowStatement

/-!
# Coin expectations for the biased voter model (part not on the main line)

Split off from `Designs/TwoCopies/VoterReduction/Coins.lean`, which keeps what the main line uses.

## Main results

* `ex_eq_sum`: `ex q B V F = ∑ ω, wt q ω * F (run B V (extC ω))`; `ex_ge_pow` (forced coins cost `p ^ |T|`).
* `ex_windows`: a window decomposition turns per-window and per-filler bounds into `η ^ R`.
-/

open Finset

noncomputable section

namespace StrongDesign.Coins

variable {n : ℕ}

/-! ## Bridge to the voter kernel -/

theorem alphaFrom_of_absorbed {L : ℕ} (q : ℕ) (S : Fin L → Edge n) {V : Finset (Fin n)}
    (hV : Absorbed V) : alphaFrom q S V = 0 := by
  rw [alphaFrom_eq_ex, ex_of_absorbed q _ hV]; simp [notAbs, hV]

/-! ## Pathwise form -/

/-- Product weight of the coins. -/
def wt (q : ℕ) {m : ℕ} (ω : Fin m → Bool) : ℝ := ∏ i, if ω i then coefP q else 1 - coefP q

/-- Extend finitely many coins by `false`. -/
def extC {m : ℕ} (ω : Fin m → Bool) : ℕ → Bool := fun i => if h : i < m then ω ⟨i, h⟩ else false

theorem wt_nonneg (q : ℕ) {m : ℕ} (ω : Fin m → Bool) : 0 ≤ wt q ω := by
  unfold wt
  exact Finset.prod_nonneg fun i _ => by
    split_ifs
    · exact coefP_nonneg q
    · exact one_sub_coefP_nonneg q

theorem wt_cons (q : ℕ) {m : ℕ} (b : Bool) (ω : Fin m → Bool) :
    wt q (Fin.cons b ω : Fin (m + 1) → Bool) = (if b then coefP q else 1 - coefP q) * wt q ω := by
  simp [wt, Fin.prod_univ_succ]

theorem extC_cons {m : ℕ} (b : Bool) (ω : Fin m → Bool) :
    extC (Fin.cons b ω : Fin (m + 1) → Bool) 0 = b := by
  simp [extC]

theorem extC_cons_shift {m : ℕ} (b : Bool) (ω : Fin m → Bool) :
    (fun i => extC (Fin.cons b ω : Fin (m + 1) → Bool) (i + 1)) = extC ω := by
  funext i
  by_cases h : i < m
  · have h' : i + 1 < m + 1 := by omega
    simp only [extC, h, h', dite_true]
    exact Fin.cons_succ (α := fun _ => Bool) b ω ⟨i, h⟩
  · have h' : ¬ i + 1 < m + 1 := by omega
    simp [extC, h, h']

/-- Expectation as a sum over all coin patterns. -/
theorem ex_eq_sum (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ex q B V F = ∑ ω : Fin B.length → Bool, wt q ω * F (run B V (extC ω)) := by
  induction B generalizing V with
  | nil => simp [wt]
  | cons e B ih =>
    rw [ex_cons, ih, ih]
    show _ = ∑ ω : Fin (B.length + 1) → Bool, wt q ω * F (run (e :: B) V (extC ω))
    rw [← (Fin.consEquiv (fun _ : Fin (B.length + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    have key : ∀ b : Bool, ∑ ω : Fin B.length → Bool,
        wt q ((Fin.consEquiv (fun _ : Fin (B.length + 1) => Bool)) (b, ω)) *
          F (run (e :: B) V (extC ((Fin.consEquiv (fun _ : Fin (B.length + 1) => Bool)) (b, ω)))) =
        (if b then coefP q else 1 - coefP q) *
          ∑ ω : Fin B.length → Bool, wt q ω * F (run B (step V e b) (extC ω)) := by
      intro b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hc : (Fin.consEquiv (fun _ : Fin (B.length + 1) => Bool)) (b, ω) = Fin.cons b ω := rfl
      rw [hc, wt_cons, run_cons, extC_cons, extC_cons_shift]
      ring
    rw [key, key]
    simp

/-- Coin patterns that are `true` on `T`. -/
def cyl {m : ℕ} (T : Finset (Fin m)) : Finset (Fin m → Bool) :=
  Fintype.piFinset fun i => if i ∈ T then ({true} : Finset Bool) else Finset.univ

theorem mem_cyl {m : ℕ} {T : Finset (Fin m)} {ω : Fin m → Bool} :
    ω ∈ cyl T ↔ ∀ i ∈ T, ω i = true := by
  unfold cyl
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ T <;> simp [hi]

theorem sum_wt_cyl (q : ℕ) {m : ℕ} (T : Finset (Fin m)) :
    ∑ ω ∈ cyl T, wt q ω = coefP q ^ T.card := by
  unfold cyl wt
  rw [← Finset.prod_univ_sum (fun i => if i ∈ T then ({true} : Finset Bool) else Finset.univ)
    (fun i b => if b then coefP q else 1 - coefP q)]
  have : ∀ i : Fin m, (∑ b ∈ (if i ∈ T then ({true} : Finset Bool) else Finset.univ),
      if b then coefP q else 1 - coefP q) = if i ∈ T then coefP q else 1 := by
    intro i
    by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi]
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- If every run whose coins are `true` on the positions `T` ends in a set where `F ≥ c`, then
`ex q B V F ≥ p ^ |T| c`. -/
theorem ex_ge_pow (q : ℕ) (B : List (Edge n)) (V : Finset (Fin n)) {F : Finset (Fin n) → ℝ}
    (hF : ∀ D, 0 ≤ F D) {c : ℝ} (T : Finset (Fin B.length))
    (h : ∀ ω : Fin B.length → Bool, (∀ i ∈ T, ω i = true) → c ≤ F (run B V (extC ω))) :
    coefP q ^ T.card * c ≤ ex q B V F := by
  rw [ex_eq_sum, ← sum_wt_cyl, Finset.sum_mul]
  calc ∑ ω ∈ cyl T, wt q ω * c ≤ ∑ ω ∈ cyl T, wt q ω * F (run B V (extC ω)) :=
        Finset.sum_le_sum fun ω hω =>
          mul_le_mul_of_nonneg_left (h ω (mem_cyl.1 hω)) (wt_nonneg q ω)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun ω _ _ => mul_nonneg (wt_nonneg q ω) (hF _)

/-! ## Windows -/

theorem ex_flat {q : ℕ} {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    {P : List (Edge n) → Prop}
    (hW : ∀ (W : List (Edge n)) (V : Finset (Fin n)), ex q W V g ≤ g V)
    (hB : ∀ B, P B → ∀ V : Finset (Fin n), ex q B V g ≤ η * g V)
    (Z : List (List (Edge n) × List (Edge n))) (hZ : ∀ p ∈ Z, P p.1) (V : Finset (Fin n)) :
    ex q (flat Z) V g ≤ η ^ Z.length * g V := by
  induction Z generalizing V with
  | nil => simp [flat]
  | cons p Z ih =>
    have hZ' : ∀ p' ∈ Z, P p'.1 := fun p' hp' => hZ p' (List.mem_cons_of_mem _ hp')
    have hflat : flat (p :: Z) = p.1 ++ (p.2 ++ flat Z) := by simp [flat]
    rw [hflat, ex_append]
    have h1 : ∀ V', ex q (p.2 ++ flat Z) V' g ≤ η ^ Z.length * g V' := by
      intro V'
      rw [ex_append]
      calc ex q p.2 V' (fun V'' => ex q (flat Z) V'' g)
          ≤ ex q p.2 V' (fun V'' => η ^ Z.length * g V'') := ex_mono q _ _ fun D => ih hZ' D
        _ = η ^ Z.length * ex q p.2 V' g := ex_smul q _ _ _ _
        _ ≤ η ^ Z.length * g V' := mul_le_mul_of_nonneg_left (hW _ _) (pow_nonneg hη _)
    calc ex q p.1 V (fun V' => ex q (p.2 ++ flat Z) V' g)
        ≤ ex q p.1 V (fun V' => η ^ Z.length * g V') := ex_mono q _ _ h1
      _ = η ^ Z.length * ex q p.1 V g := ex_smul q _ _ _ _
      _ ≤ η ^ Z.length * (η * g V) := mul_le_mul_of_nonneg_left (hB _ (hZ p (by simp)) _) (pow_nonneg hη _)
      _ = η ^ (p :: Z).length * g V := by rw [List.length_cons]; ring

/-- A window decomposition turns a per-block contraction and non-expansive fillers into `η ^ R`. -/
theorem ex_windows {q L R : ℕ} {S : Fin L → Edge n} {P : List (Edge n) → Prop}
    (hS : HasWindows S R P) {g : Finset (Fin n) → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ (W : List (Edge n)) (V : Finset (Fin n)), ex q W V g ≤ g V)
    (hB : ∀ B, P B → ∀ V : Finset (Fin n), ex q B V g ≤ η * g V) (V : Finset (Fin n)) :
    ex q (List.ofFn S) V g ≤ η ^ R * g V := by
  obtain ⟨W, Bw, hP, hS⟩ := hS
  set Z : List (List (Edge n) × List (Edge n)) := List.ofFn fun k : Fin R => (Bw k, W k.succ) with hZ
  have hflat : (List.ofFn fun k : Fin R => Bw k ++ W k.succ).flatten = flat Z := by
    simp only [flat, hZ, List.map_ofFn]; rfl
  have hlen : Z.length = R := by simp [hZ]
  have hZP : ∀ p ∈ Z, P p.1 := by
    intro p hp
    simp only [hZ, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact hP k
  rw [hS, hflat, ex_append]
  calc ex q (W 0) V (fun V' => ex q (flat Z) V' g)
      ≤ ex q (W 0) V (fun V' => η ^ R * g V') :=
        ex_mono q _ _ fun D => by have := ex_flat hη hW hB Z hZP D; rwa [hlen] at this
    _ = η ^ R * ex q (W 0) V g := ex_smul q _ _ _ _
    _ ≤ η ^ R * g V := mul_le_mul_of_nonneg_left (hW _ _) (pow_nonneg hη _)

end StrongDesign.Coins
