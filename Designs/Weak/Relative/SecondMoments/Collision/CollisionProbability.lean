import Designs.Operational.Strong
import Designs.TwoCopies.VoterReduction.ConnectedBlocksBridge
import Designs.Weak.Relative.SecondMoments.ChannelComparison
import Designs.Weak.Relative.SecondMoments.Collision.Defs
import Results.Weak.Relative.Anticoncentration

/-!
# The mean collision probability and the label chain

For a circuit with the fixed layout `S`, the kernel `K` of its label chain, the number `u` of sites without a gate, and
every input `x`:

* `pow_mul_meanCollision`: `(2/(q + 1))^u` times the mean collision probability is `K(plus, plus) (2/(q + 1))^n`.
* `kernel_plus_le_meanCollision`: so `K(plus, plus) (2/(q + 1))^n` is at most the mean collision probability.
* `sectorWeight_plus_mul`: the Haar value of `K(plus, plus) (2/(q + 1))^n` is `2/(q^n + 1)`.
* `meanCollision_circuitLaw`: the mean collision probability is `((q + 1)/2)^u (1 + d) 2/(q^n + 1)`, where
  `d = relDev q S plus plus` is the relative deviation of the label chain at the labels that are all `plus`.

## Proof

* The collision probability is `diagL (schedMoment S Z)`, where `Z` is the product of the operators `sitePoint (x k)`
  (two copies of `|x⟩⟨x|`) and `diagL Y = ∑_y ⟨yy| Y |yy⟩` (`diagL_schedMoment_points`).
* `exists_sweep_eq`: replace the factors of `Z` one site after the other by their average `siteCE` over a unitary of the
  site. If the site has a gate, `schedMoment S` does not see the change (`schedMoment_siteE`). If it has none, the value
  gets the factor `2/(q + 1)`: a site without a gate enters only through `siteDiag` of its factor
  (`diagAt_schedMoment`).
* After all replacements the input is the combination of the `Q_τ` in `allSites_expansion`, and only the label `plus`
  contributes on either side (`diagL_sweep_univ`).
-/

open Matrix MeasureTheory

noncomputable section

namespace BlockEquilibration.Collision.Probability

open StrongDesign (Edge Reg gateList mem_untouched toGate toGateList touched_gateList untouched)

variable {n q : ℕ}

/-! ## The observable of collisions -/

/-- The index `(y, y)` of two equal copies. -/
def twin (y : Basis n q) : W n q := fun k => (y k, y k)

/-- `∑_y ⟨yy| Z |yy⟩`. -/
def diagL : Op n q →ₗ[ℂ] ℂ where
  toFun Z := ∑ y : Basis n q, Z (twin y) (twin y)
  map_add' Z Z' := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c Z := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

theorem diagL_apply (Z : Op n q) : diagL Z = ∑ y : Basis n q, Z (twin y) (twin y) := rfl

/-- `∑_a ⟨aa| X |aa⟩` for one site. -/
def siteDiag (X : SiteOp q) : ℂ := ∑ a : Fin q, X (a, a) (a, a)

theorem diagL_prodOp (X : Fin n → SiteOp q) : diagL (prodOp X) = ∏ k, siteDiag (X k) := by
  rw [diagL_apply]
  simp only [prodOp, siteDiag, twin]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem siteDiag_add (X Y : SiteOp q) : siteDiag (X + Y) = siteDiag X + siteDiag Y := by
  simp only [siteDiag, Matrix.add_apply, Finset.sum_add_distrib]

theorem siteDiag_smul (c : ℂ) (X : SiteOp q) : siteDiag (c • X) = c * siteDiag X := by
  simp only [siteDiag, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem siteSwap_entry (a b : Dbl q) : siteSwap q a b = if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0 := rfl

theorem siteDiag_one : siteDiag (1 : SiteOp q) = (q : ℂ) := by
  simp [siteDiag]

theorem siteDiag_siteSwap : siteDiag (siteSwap q) = (q : ℂ) := by
  simp [siteDiag, siteSwap_entry]

/-! ## The input `|aa⟩⟨aa|` on one site -/

/-- `|aa⟩⟨aa|`. -/
def sitePoint (a : Fin q) : SiteOp q := Matrix.of fun p p' => if p = (a, a) ∧ p' = (a, a) then 1 else 0

theorem sitePoint_apply (a : Fin q) (p p' : Dbl q) :
    sitePoint a p p' = if p = (a, a) ∧ p' = (a, a) then 1 else 0 := rfl

theorem trace_sitePoint (a : Fin q) : (sitePoint a).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, sitePoint_apply]
  rw [Finset.sum_eq_single ((a, a) : Dbl q)]
  · simp
  · intro p _ hp
    simp [hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem trace_siteSwap_sitePoint (a : Fin q) : (siteSwap q * sitePoint a).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sitePoint_apply, siteSwap_entry]
  rw [Finset.sum_eq_single ((a, a) : Dbl q)]
  · rw [Finset.sum_eq_single ((a, a) : Dbl q)]
    · simp
    · intro r _ hr
      simp [hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    exact Finset.sum_eq_zero fun r _ => by simp [hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem siteDiag_sitePoint (a : Fin q) : siteDiag (sitePoint a) = 1 := by
  simp only [siteDiag, sitePoint_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The average over a unitary of the site lowers the collision probability of the site from `1` to `2/(q + 1)`. -/
theorem siteDiag_siteCE_sitePoint (hq : 2 ≤ q) (a : Fin q) :
    siteDiag (siteCE q (sitePoint a)) = ((2 / ((q : ℝ) + 1) : ℝ) : ℂ) := by
  have h0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have h2 : (q : ℂ) - 1 ≠ 0 := by
    refine sub_ne_zero.2 ?_
    exact_mod_cast (by omega : q ≠ 1)
  have h3 : (q : ℂ) ^ 2 - 1 = ((q : ℂ) - 1) * ((q : ℂ) + 1) := by ring
  have e : ((q : ℂ) * 1 - 1) / ((q : ℂ) * (((q : ℂ) - 1) * ((q : ℂ) + 1))) * (q : ℂ) = 1 / ((q : ℂ) + 1) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h0 (mul_ne_zero h2 h1)) h1]
    ring
  rw [siteCE, siteDiag_add, siteDiag_smul, siteDiag_smul, siteDiag_one, siteDiag_siteSwap, trace_sitePoint,
    trace_siteSwap_sitePoint, h3, e]
  push_cast
  ring

/-! ## Sites without a gate -/

/-- On products, `L` depends on the factor of the site `k` only through its `siteDiag`, and linearly. -/
def DiagAt (k : Fin n) (L : Op n q →ₗ[ℂ] ℂ) : Prop :=
  ∀ (X : Fin n → SiteOp q) (Y Y' : SiteOp q),
    L (prodOp (Function.update X k Y)) * siteDiag Y' = L (prodOp (Function.update X k Y')) * siteDiag Y

theorem diagAt_diagL (k : Fin n) : DiagAt k (diagL : Op n q →ₗ[ℂ] ℂ) := by
  intro X Y Y'
  have h : ∀ Z : SiteOp q, diagL (prodOp (Function.update X k Z)) =
      siteDiag Z * ∏ j ∈ Finset.univ.erase k, siteDiag (X j) := by
    intro Z
    have hr : ∏ j ∈ Finset.univ.erase k, siteDiag (Function.update X k Z j) =
        ∏ j ∈ Finset.univ.erase k, siteDiag (X j) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [diagL_prodOp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hr, Function.update_self]
  rw [h Y, h Y']
  ring

theorem onPair_update_of_ne (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) {k : Fin n}
    (hk : k ≠ e.fst ∧ k ≠ e.snd) (Z : SiteOp q) :
    onPair e Y (Function.update X k Z) = Function.update (onPair e Y X) k Z := by
  have hk' : ¬(k = e.fst ∨ k = e.snd) := fun h => h.elim hk.1 hk.2
  funext j
  by_cases h : j = k
  · rw [h]
    simp only [onPair, hk', ite_false, Function.update_self]
  · by_cases h' : j = e.fst ∨ j = e.snd
    · simp only [onPair, h', ite_true, Function.update_of_ne h]
    · simp only [onPair, h', ite_false, Function.update_of_ne h]

theorem diagAt_gateMoment (hq : 2 ≤ q) (e : Gate n) {k : Fin n} (hk : k ≠ e.fst ∧ k ≠ e.snd)
    {L : Op n q →ₗ[ℂ] ℂ} (hL : DiagAt k L) : DiagAt k (L ∘ₗ gateMoment e) := by
  intro X Y Y'
  have h1 := hL (onPair e 1 X) Y Y'
  have h2 := hL (onPair e (siteSwap q) X) Y Y'
  obtain ⟨c, d, hG⟩ : ∃ c d : ℂ, ∀ Z : SiteOp q, (L ∘ₗ gateMoment e) (prodOp (Function.update X k Z)) =
      c * L (prodOp (Function.update (onPair e 1 X) k Z)) +
        d * L (prodOp (Function.update (onPair e (siteSwap q) X) k Z)) := by
    refine ⟨gateCoeffA ((X e.fst).trace * (X e.snd).trace)
        ((siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace) q,
      gateCoeffA ((siteSwap q * X e.fst).trace * (siteSwap q * X e.snd).trace)
        ((X e.fst).trace * (X e.snd).trace) q, fun Z => ?_⟩
    rw [LinearMap.comp_apply, gateMoment_prodOp hq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      onPair_update_of_ne e 1 X hk Z, onPair_update_of_ne e (siteSwap q) X hk Z,
      Function.update_of_ne hk.1.symm, Function.update_of_ne hk.2.symm]
  rw [hG Y, hG Y']
  linear_combination c * h1 + d * h2

theorem diagAt_schedMoment (hq : 2 ≤ q) {k : Fin n} (S : List (Gate n)) :
    ∀ L : Op n q →ₗ[ℂ] ℂ, (∀ e ∈ S, k ≠ e.fst ∧ k ≠ e.snd) → DiagAt k L → DiagAt k (L ∘ₗ schedMoment S) := by
  induction S with
  | nil =>
    intro L _ hL
    have h : L ∘ₗ schedMoment ([] : List (Gate n)) = L := LinearMap.ext fun _ => rfl
    rw [h]
    exact hL
  | cons e S ih =>
    intro L hS hL
    have h : L ∘ₗ schedMoment (e :: S) = (L ∘ₗ gateMoment e) ∘ₗ schedMoment S := LinearMap.ext fun _ => rfl
    rw [h]
    exact ih (L ∘ₗ gateMoment e) (fun e' he' => hS e' (List.mem_cons_of_mem _ he'))
      (diagAt_gateMoment hq e (hS e List.mem_cons_self) hL)

/-! ## Averaging the input site by site -/

/-- `siteE` on each site of a list. -/
def sweepE (l : List (Fin n)) : Op n q →ₗ[ℂ] Op n q := l.foldr (fun k L => siteE k ∘ₗ L) LinearMap.id

theorem sweepE_cons (a : Fin n) (l : List (Fin n)) (Z : Op n q) : sweepE (a :: l) Z = siteE a (sweepE l Z) := rfl

/-- The two orders of the gates of a schedule agree with each other. -/
theorem gateList_ofFn {T : ℕ} (S : Fin T → Edge n) : gateList (List.ofFn S) = toGateList S := by
  have h : List.map toGate (List.ofFn S) = List.ofFn fun k => toGate (S k) := by
    rw [List.map_ofFn]
    rfl
  exact congrArg List.reverse h

theorem ne_of_mem_untouched {S : List (Edge n)} {k : Fin n} (h : k ∈ untouched S) :
    ∀ e ∈ gateList S, k ≠ e.fst ∧ k ≠ e.snd := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
  have h' := mem_untouched.1 h e' he'
  exact ⟨fun hk => h'.1 hk.symm, fun hk => h'.2 hk.symm⟩

/-- Averaging the input over the sites of `l` multiplies the collision probability by `2/(q + 1)` for every site of `l`
that has no gate. -/
theorem exists_sweep_eq (hq : 2 ≤ q) (S : List (Edge n)) (x : Basis n q) (l : List (Fin n)) (hl : l.Nodup) :
    ∃ X : Fin n → SiteOp q,
      sweepE l (prodOp fun k => sitePoint (x k)) = prodOp X ∧
      (∀ k, k ∉ l → X k = sitePoint (x k)) ∧
      diagL (schedMoment (gateList S) (prodOp X)) =
        (((l.map fun k => if k ∈ untouched S then 2 / ((q : ℝ) + 1) else 1).prod : ℝ) : ℂ) *
          diagL (schedMoment (gateList S) (prodOp fun k => sitePoint (x k))) := by
  induction l with
  | nil =>
    refine ⟨fun k => sitePoint (x k), rfl, fun _ _ => rfl, ?_⟩
    rw [List.map_nil, List.prod_nil, Complex.ofReal_one, one_mul]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨X, hX, hoff, hD⟩ := ih hl'
    have hXa : X a = sitePoint (x a) := hoff a ha
    have hE : sweepE (a :: l) (prodOp fun k => sitePoint (x k)) =
        prodOp (Function.update X a (siteCE q (X a))) := by
      rw [sweepE_cons, hX, siteE_prodOp]
    have hoff' : ∀ k, k ∉ a :: l → Function.update X a (siteCE q (X a)) k = sitePoint (x k) := by
      intro k hk
      rw [List.mem_cons, not_or] at hk
      rw [Function.update_of_ne hk.1]
      exact hoff k hk.2
    refine ⟨Function.update X a (siteCE q (X a)), hE, hoff', ?_⟩
    rw [List.map_cons, List.prod_cons]
    by_cases ht : a ∈ untouched S
    · have hd : diagL (schedMoment (gateList S) (prodOp (Function.update X a (siteCE q (X a))))) *
            siteDiag (sitePoint (x a)) =
          diagL (schedMoment (gateList S) (prodOp (Function.update X a (sitePoint (x a))))) *
            siteDiag (siteCE q (X a)) :=
        diagAt_schedMoment hq (gateList S) diagL (ne_of_mem_untouched ht) (diagAt_diagL a) X (siteCE q (X a))
          (sitePoint (x a))
      have hupd : Function.update X a (sitePoint (x a)) = X := by
        rw [← hXa]
        exact Function.update_eq_self a X
      have hce : siteDiag (siteCE q (X a)) = ((2 / ((q : ℝ) + 1) : ℝ) : ℂ) := by
        rw [hXa]
        exact siteDiag_siteCE_sitePoint hq (x a)
      rw [hupd, hce, siteDiag_sitePoint, mul_one] at hd
      rw [hd, hD, ite_eq_left ht, Complex.ofReal_mul]
      ring
    · have hs : schedMoment (gateList S) (siteE a (prodOp X)) = schedMoment (gateList S) (prodOp X) :=
        LinearMap.congr_fun (schedMoment_siteE hq (touched_gateList ht)) (prodOp X)
      rw [← siteE_prodOp a X, hs, hD, ite_eq_right ht, one_mul]

/-! ## The averaged input -/

theorem siteDiag_siteProj_true : siteDiag (siteProj q true) = (q : ℂ) := by
  have hs : spin true = 1 := by simp [spin]
  rw [siteProj, siteDiag_smul, siteDiag_add, siteDiag_smul, siteDiag_one, siteDiag_siteSwap, hs, Complex.ofReal_one]
  ring

theorem siteDiag_siteProj_false : siteDiag (siteProj q false) = 0 := by
  have hs : spin false = -1 := by simp [spin]
  rw [siteProj, siteDiag_smul, siteDiag_add, siteDiag_smul, siteDiag_one, siteDiag_siteSwap, hs, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring

theorem exists_eq_false_of_ne_plus {τ : Config n} (h : τ ≠ plus) : ∃ k, τ k = false := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  exact ⟨k, Bool.eq_false_iff.2 hk⟩

/-- Only the label `plus` is seen by the observable of collisions. -/
theorem diagL_Qop (σ : Config n) : diagL (Qop (q := q) σ) = if σ = plus then (q : ℂ) ^ n else 0 := by
  rw [Qop, diagL_prodOp]
  by_cases hσ : σ = plus
  · rw [ite_eq_left hσ, hσ]
    have h : ∀ k : Fin n, siteDiag (siteProj q ((plus : Config n) k)) = (q : ℂ) := fun _ => siteDiag_siteProj_true
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hσ]
    obtain ⟨k, hk⟩ := exists_eq_false_of_ne_plus hσ
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    show siteDiag (siteProj q (σ k)) = 0
    rw [hk]
    exact siteDiag_siteProj_false

theorem trace_siteProj_sitePoint (b : Bool) (a : Fin q) :
    (siteProj q b * sitePoint a).trace = (1 + (spin b : ℂ)) / 2 := by
  simp only [siteProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, trace_sitePoint, trace_siteSwap_sitePoint]
  ring

/-- Only the label `plus` occurs in the input `|xx⟩⟨xx|`. -/
theorem trace_Qop_points (τ : Config n) (x : Basis n q) :
    (Qop (q := q) τ * (prodOp fun k => sitePoint (x k))).trace = if τ = plus then 1 else 0 := by
  rw [Qop, prodOp_mul, prodOp_trace]
  by_cases hτ : τ = plus
  · rw [ite_eq_left hτ, hτ]
    refine Finset.prod_eq_one fun k _ => ?_
    show (siteProj q true * sitePoint (x k)).trace = 1
    have hs : spin true = 1 := by simp [spin]
    rw [trace_siteProj_sitePoint, hs, Complex.ofReal_one]
    norm_num
  · rw [ite_eq_right hτ]
    obtain ⟨k, hk⟩ := exists_eq_false_of_ne_plus hτ
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    show (siteProj q (τ k) * sitePoint (x k)).trace = 0
    have hs : spin false = -1 := by simp [spin]
    rw [hk, trace_siteProj_sitePoint, hs, Complex.ofReal_neg, Complex.ofReal_one]
    norm_num

theorem piWeight_plus {r : ℝ} (hr : 1 < r) : piWeight r (plus : Config n) = ((r + 1) / (2 * r)) ^ n := by
  have h : ∀ i : Fin n, (1 + spin ((plus : Config n) i) / r) / 2 = (r + 1) / (2 * r) := fun _ => siteW_true hr
  rw [piWeight]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem ratio_mul {r : ℝ} (hr : 1 < r) : (r + 1) / (2 * r) * (2 / (r + 1)) = 1 / r := by
  have h0 : 0 < r := by linarith
  have h1 : 0 < r + 1 := by linarith
  rw [div_mul_div_comm, div_eq_div_iff (mul_pos (mul_pos two_pos h0) h1).ne' h0.ne']
  ring

/-- `q^{2n} π(plus) (2/(q + 1))^n = q^n`. -/
theorem trace_plus_mul (hq : 2 ≤ q) :
    (q : ℝ) ^ (2 * n) * piWeight (q : ℝ) (plus : Config n) * (2 / ((q : ℝ) + 1)) ^ n = (q : ℝ) ^ n := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (q : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < q).ne'
  have h1 : (1 : ℝ) < q := by linarith
  have e : (q : ℝ) ^ 2 * (((q : ℝ) + 1) / (2 * q)) * (2 / ((q : ℝ) + 1)) = q := by
    rw [mul_assoc, ratio_mul h1, mul_one_div, div_eq_iff h0]
    ring
  rw [piWeight_plus h1, pow_mul, ← mul_pow, ← mul_pow, e]

private theorem one_div_mul_of_eq {T A B : ℂ} (hT : T ≠ 0) (h : A = T * B) : 1 / T * A = B := by
  rw [h, ← mul_assoc, one_div, inv_mul_cancel₀ hT, one_mul]

/-- The value of the averaged input is the entry of the label chain at `plus`. -/
theorem diagL_sweep_univ (hq : 2 ≤ q) (S : List (Gate n)) (x : Basis n q) :
    diagL (schedMoment S (sweepE (List.finRange n) (prodOp fun k => sitePoint (x k)))) =
      ((schedKernel (q : ℝ) S plus plus * (2 / ((q : ℝ) + 1)) ^ n : ℝ) : ℂ) := by
  have h1 : sweepE (List.finRange n) (prodOp fun k => sitePoint (x k)) =
      ∑ τ : Config n, qCoeff τ (prodOp fun k => sitePoint (x k)) • Qop (q := q) τ := allSites_expansion hq _
  have h2 : ∑ τ : Config n, qCoeff τ (prodOp fun k => sitePoint (x k)) • Qop (q := q) τ =
      qCoeff plus (prodOp fun k => sitePoint (x k)) • Qop (q := q) plus := by
    refine Finset.sum_eq_single (plus : Config n) (fun τ _ hτ => ?_) fun h => absurd (Finset.mem_univ _) h
    rw [qCoeff, trace_Qop_points, ite_eq_right hτ, zero_div, zero_smul]
  have h3 : diagL (schedMoment S (Qop (q := q) (plus : Config n))) =
      ((schedKernel (q : ℝ) S plus plus : ℝ) : ℂ) * (q : ℂ) ^ n := by
    rw [schedMoment_Qop hq, map_sum, Finset.sum_eq_single (plus : Config n)]
    · rw [map_smul, diagL_Qop, ite_eq_left rfl, smul_eq_mul]
    · intro σ _ hσ
      rw [map_smul, diagL_Qop, ite_eq_right hσ, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : schedKernel (q : ℝ) S plus plus * (q : ℝ) ^ n =
      (q : ℝ) ^ (2 * n) * piWeight (q : ℝ) (plus : Config n) *
        (schedKernel (q : ℝ) S plus plus * (2 / ((q : ℝ) + 1)) ^ n) := by
    rw [← trace_plus_mul (n := n) hq]
    ring
  have hC : ((schedKernel (q : ℝ) S plus plus : ℝ) : ℂ) * (q : ℂ) ^ n =
      (Qop (q := q) (plus : Config n)).trace *
        ((schedKernel (q : ℝ) S plus plus * (2 / ((q : ℝ) + 1)) ^ n : ℝ) : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hR
    rw [Qop_trace]
    push_cast at h ⊢
    linear_combination h
  rw [h1, h2, map_smul, map_smul, h3, smul_eq_mul, qCoeff, trace_Qop_points, ite_eq_left rfl]
  exact one_div_mul_of_eq (Qop_trace_ne hq _) hC

/-! ## The mean collision probability -/

theorem prodOp_sitePoint (x : Basis n q) (f g : W n q) :
    prodOp (fun k => sitePoint (x k)) f g = if f = twin x ∧ g = twin x then 1 else 0 := by
  show ∏ k, sitePoint (x k) (f k) (g k) = _
  by_cases h : f = twin x ∧ g = twin x
  · rw [ite_eq_left h, h.1, h.2]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [sitePoint_apply]
    exact ite_eq_left ⟨rfl, rfl⟩
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ : ∃ k, ¬(f k = (x k, x k) ∧ g k = (x k, x k)) := by
      by_contra hc
      have hall : ∀ k, f k = (x k, x k) ∧ g k = (x k, x k) := fun k => by
        by_contra hk
        exact hc ⟨k, hk⟩
      exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [sitePoint_apply]
    exact ite_eq_right hk

private theorem mul_star_four (z : ℂ) : z * z * star (z * z) = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
  have h : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc z * z * star (z * z) = (z * star z) * (z * star z) := by
        rw [star_mul]
        ring
    _ = ((‖z‖ ^ 4 : ℝ) : ℂ) := by
        rw [h]
        push_cast
        ring

theorem conj_points_diag (C : Matrix (Basis n q) (Basis n q) ℂ) (x y : Basis n q) :
    (dbl C * (prodOp fun k => sitePoint (x k)) * (dbl C)ᴴ) (twin y) (twin y) = ((‖C y x‖ ^ 4 : ℝ) : ℂ) := by
  have h : ∀ f : W n q, (dbl C * (prodOp fun k => sitePoint (x k))) (twin y) f =
      if f = twin x then dbl C (twin y) (twin x) else 0 := by
    intro f
    rw [Matrix.mul_apply, Finset.sum_eq_single (twin x)]
    · rw [prodOp_sitePoint]
      by_cases hf : f = twin x
      · rw [ite_eq_left hf, ite_eq_left (show twin x = twin x ∧ f = twin x from ⟨rfl, hf⟩), mul_one]
      · rw [ite_eq_right hf, ite_eq_right (show ¬(twin x = twin x ∧ f = twin x) from fun hc => hf hc.2), mul_zero]
    · intro g _ hg
      rw [prodOp_sitePoint, ite_eq_right (show ¬(g = twin x ∧ f = twin x) from fun hc => hg hc.1), mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  have hC : dbl C (twin y) (twin x) = C y x * C y x := rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single (twin x)]
  · rw [h, ite_eq_left rfl, Matrix.conjTranspose_apply, hC]
    exact mul_star_four (C y x)
  · intro f _ hf
    rw [h, ite_eq_right hf, zero_mul]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- The mean collision probability as a two-copy moment. -/
theorem diagL_schedMoment_points {L : ℕ} (S : Fin L → StrongDesign.Edge n) (x : StrongDesign.Reg n q) :
    diagL (schedMoment (StrongDesign.toGateList S) (prodOp fun k => sitePoint (x k))) =
      ((ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x : ℝ) : ℂ) := by
  have hc : ∀ y : StrongDesign.Reg n q,
      Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => ‖U y x‖ ^ 4 := by
    intro y
    have hid : Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => U y x :=
      continuous_id.matrix_elem y x
    exact hid.norm.pow 4
  have hs : Continuous fun U : Matrix (StrongDesign.Reg n q) (StrongDesign.Reg n q) ℂ => ∑ y, ‖U y x‖ ^ 4 :=
    continuous_finsetSum _ fun y _ => hc y
  have hint : ∀ y ∈ (Finset.univ : Finset (StrongDesign.Reg n q)),
      Integrable (fun g : Fin L → StrongDesign.UG (Fin q × Fin q) => ‖StrongDesign.circuit S g y x‖ ^ 4)
        (StrongDesign.gateMeasure q L) := fun y _ =>
    StrongDesign.integrable_gate_of_continuous ((hc y).comp (StrongDesign.continuous_circuit S))
  have h1 : ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      ∫ g, ∑ y, ‖StrongDesign.circuit S g y x‖ ^ 4 ∂StrongDesign.gateMeasure q L :=
    ApproxDesign.integral_circuitLaw S hs
  have h2 : ∀ y : StrongDesign.Reg n q,
      schedMoment (StrongDesign.toGateList S) (prodOp fun k => sitePoint (x k)) (twin y) (twin y) =
        ((∫ g, ‖StrongDesign.circuit S g y x‖ ^ 4 ∂StrongDesign.gateMeasure q L : ℝ) : ℂ) := by
    intro y
    rw [← circuit_moment_eq]
    simp only [fun C => conj_points_diag (n := n) (q := q) C x y]
    rw [← integral_complex_ofReal]
    exact StrongDesign.integral_circuit_toGateList S fun C => ((‖C y x‖ ^ 4 : ℝ) : ℂ)
  rw [diagL_apply, h1, integral_finsetSum _ hint, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun y _ => h2 y

theorem meanCollision_nonneg {L : ℕ} (S : Fin L → StrongDesign.Edge n) (x : StrongDesign.Reg n q) :
    0 ≤ ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x := by
  unfold ApproxDesign.meanCollision
  exact integral_nonneg fun U => Finset.sum_nonneg fun y _ => pow_nonneg (norm_nonneg _) 4

/-- The collision probability times `(2/(q + 1))^u` is the entry of the label chain. -/
theorem pow_mul_meanCollision (hq : 2 ≤ q) {T : ℕ} (S : Fin T → Edge n) (x : Reg n q) :
    (2 / ((q : ℝ) + 1)) ^ (untouched (List.ofFn S)).card *
        ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      schedKernel (q : ℝ) (gateList (List.ofFn S)) plus plus * (2 / ((q : ℝ) + 1)) ^ n := by
  obtain ⟨X, hX, -, hD⟩ := exists_sweep_eq hq (List.ofFn S) x (List.finRange n) (List.nodup_finRange n)
  have h1 := diagL_sweep_univ hq (gateList (List.ofFn S)) x
  rw [← Fin.prod_univ_def, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hD
  rw [hX, hD, gateList_ofFn, diagL_schedMoment_points] at h1
  rw [gateList_ofFn]
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_mul]
  exact h1

/-- **The label chain bounds the mean collision probability from below**, for every circuit and every input. -/
theorem kernel_plus_le_meanCollision (hq : 2 ≤ q) {L : ℕ} (S : Fin L → StrongDesign.Edge n)
    (x : StrongDesign.Reg n q) :
    schedKernel (q : ℝ) (StrongDesign.toGateList S) plus plus * (2 / ((q : ℝ) + 1)) ^ n ≤
      ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) ≤ 2 / ((q : ℝ) + 1) := div_nonneg zero_le_two (by linarith)
  have h1 : (2 : ℝ) / ((q : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [← gateList_ofFn, ← pow_mul_meanCollision hq S x]
  exact mul_le_of_le_one_left (meanCollision_nonneg S x) (pow_le_one₀ h0 h1)

/-- The Haar value: `π_s(plus) (2/(q + 1))^n = 2/(q^n + 1)`. -/
theorem sectorWeight_plus_mul (hq : 2 ≤ q) :
    sectorWeight (q : ℝ) (plus : Config n) * (2 / ((q : ℝ) + 1)) ^ n = 2 / ((q : ℝ) ^ n + 1) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℝ) < q := by linarith
  have h1 : (1 : ℝ) < q := by linarith
  have hp : parity (plus : Config n) = 1 := Finset.prod_eq_one fun _ _ => by simp [plus, spin]
  have hw : piWeight (q : ℝ) (plus : Config n) * (2 / ((q : ℝ) + 1)) ^ n = 1 / (q : ℝ) ^ n := by
    rw [piWeight_plus h1, ← mul_pow, ratio_mul h1, _root_.one_div_pow]
  rw [sectorWeight, sector_sum hq, hp, div_mul_eq_mul_div, hw]
  have hQ : (0 : ℝ) < (q : ℝ) ^ n := pow_pos h0 n
  generalize (q : ℝ) ^ n = Q at hQ ⊢
  have h2 : (0 : ℝ) < (1 + 1 / Q) / 2 := by positivity
  have h3 : (0 : ℝ) < Q + 1 := by linarith
  have h4 : 1 / Q * Q = 1 := one_div_mul_cancel hQ.ne'
  rw [div_eq_div_iff h2.ne' h3.ne']
  linear_combination h4

/-- **Mean collision probability of a fixed layout**, with the factor `(q + 1)/2` for every untouched site. -/
theorem meanCollision_circuitLaw (hq : 2 ≤ q) {T : ℕ} (S : Fin T → Edge n) (x : Reg n q) :
    ApproxDesign.meanCollision (ApproxDesign.circuitLaw q S) x =
      (((q : ℝ) + 1) / 2) ^ (untouched (List.ofFn S)).card *
        (1 + relDev (q : ℝ) (gateList (List.ofFn S)) plus plus) * (2 / ((q : ℝ) ^ n + 1)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hw : 0 < sectorWeight (q : ℝ) (plus : Config n) := sectorWeight_pos (by linarith only [hq2]) _
  have h1 := pow_mul_meanCollision hq S x
  have hg : ((q : ℝ) + 1) / 2 * (2 / ((q : ℝ) + 1)) = 1 := by
    have h0 : (q : ℝ) + 1 ≠ 0 := by linarith only [hq2]
    rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero two_ne_zero h0)]
  have hK : schedKernel (q : ℝ) (gateList (List.ofFn S)) plus plus =
      (1 + relDev (q : ℝ) (gateList (List.ofFn S)) plus plus) * sectorWeight (q : ℝ) (plus : Config n) := by
    unfold relDev
    rw [add_sub_cancel, div_mul_cancel₀ _ hw.ne']
  rw [hK, mul_assoc, sectorWeight_plus_mul hq] at h1
  rw [mul_assoc, ← h1, ← mul_assoc, ← mul_pow, hg, one_pow, one_mul]

end BlockEquilibration.Collision.Probability

end
