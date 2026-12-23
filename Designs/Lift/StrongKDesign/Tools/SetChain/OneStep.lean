import StrongKDesign.Tools.SetChain.Resolvent

/-!
# The one-step inequality for `κ^|A| ∑_{x ∈ A} r x`

Lemma 5 of `Notes/13_12_single_log_middle_any_graph.tex`, Section 5. The averaged one-step operator on functions of
sets is
`Qe g A = (1 − |∂A|/E) g A + λ/(2E) ∑_{(x,y) ∈ ∂A} (g (A − x) + g (A + y))`.
For `r = res λ δ u` (or any nonnegative solution of `helm λ δ r = 𝟙_u`) and `g A = κ^|A| ∑_{x ∈ A} r x`,
if `1 ≤ κ`, `λκ ≤ 1`, `4 S κ δ ≤ 1 − λκ` and `μ ≤ (1 − λκ)/2`, then for `1 ≤ |A| ≤ S` with `|∂A| ≥ 1` and `E ≤ Es |∂A|` (`Es > 0` a time scale;
`Es = E` is the original statement)

  `g A − (1 + μ/Es) Qe g A ≥ 𝟙[u ∈ A] / E`.

## Main results

* `Qe`, `gk`: the averaged one-step operator and the potential `κ^|A| ∑_{x ∈ A} r x`.
* `onestep_alg`: the real-number inequality behind the lemma.
* `sum_helm_eq`: summing `helm λ δ r = 𝟙_u` over `A` gives
  `(λ/2) ∑_{∂A} r y = (λ/2) ∑_{∂A} r x + δ ∑_{x ∈ A} deg x · r x − 𝟙[u ∈ A]`.
* `onestep`: the lemma.
-/

noncomputable section

namespace StrongKDesign.SetChain

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The averaged one-step operator on functions of sets. -/
def Qe (lam E : ℝ) (g : Finset V → ℝ) (A : Finset V) : ℝ :=
  (1 - (bd G A).card / E) * g A + lam / (2 * E) * ∑ p ∈ bd G A, (g (A.erase p.1) + g (insert p.2 A))

omit [Fintype V] [DecidableEq V] in
/-- The potential `κ^|A| ∑_{x ∈ A} r x`. -/
def gk (κ : ℝ) (r : V → ℝ) (A : Finset V) : ℝ := κ ^ A.card * ∑ x ∈ A, r x

/-- The algebra of the one-step lemma. `K = κ^(|A|-1)`, `B = |∂A|`, `Sg = ∑_A r`, `P1 = ∑_{∂A} r x`,
`P2 = ∑_{∂A} r y`, `D1 = ∑_A deg · r`, `I = 𝟙[u ∈ A]`. -/
theorem onestep_alg {K κ lam mu E B Sg P1 P2 D1 δ I : ℝ} (hK : 1 ≤ K) (hκ : 1 ≤ κ) (hlam : 0 ≤ lam)
    (hlk : lam * κ ≤ 1) (hmu0 : 0 ≤ mu) (hE : 0 < E) (hB0 : 0 ≤ B) (hmuB : mu ≤ (1 - lam * κ) / 2 * B)
    (hS : 0 ≤ Sg) (hI : 0 ≤ I) (hP1 : P1 ≤ B * Sg) (hD1 : κ * δ * D1 ≤ (1 - lam * κ) / 2 * B * Sg)
    (hP2 : lam / 2 * P2 = lam / 2 * P1 + δ * D1 - I) :
    I / E ≤ K * κ * Sg - (1 + mu / E) * ((1 - B / E) * (K * κ * Sg)
      + lam / (2 * E) * (K * (B * Sg - P1) + K * κ ^ 2 * (B * Sg + P2))) := by
  have hrw : K * κ * Sg - (1 + mu / E) * ((1 - B / E) * (K * κ * Sg)
      + lam / (2 * E) * (K * (B * Sg - P1) + K * κ ^ 2 * (B * Sg + P2)))
      = K * (-(mu * κ * Sg) + (1 + mu / E) * (B * κ * Sg - lam / 2 * B * (1 + κ ^ 2) * Sg
        + lam / 2 * P1 - κ ^ 2 * (lam / 2 * P2))) / E := by
    ring
  rw [hrw, hP2]
  set Y := B * κ * Sg - lam / 2 * B * (1 + κ ^ 2) * Sg + lam / 2 * P1 - κ ^ 2 * (lam / 2 * P1 + δ * D1 - I)
    with hY
  have hκ2 : 0 ≤ κ ^ 2 - 1 := by nlinarith
  have h1 : 0 ≤ lam / 2 * (κ ^ 2 - 1) * (B * Sg - P1) :=
    mul_nonneg (mul_nonneg (by linarith) hκ2) (by linarith)
  have h2 : 0 ≤ κ * ((1 - lam * κ) / 2 * B * Sg - κ * δ * D1) := mul_nonneg (by linarith) (by linarith)
  have hY0 : κ / 2 * (1 - lam * κ) * B * Sg + κ ^ 2 * I ≤ Y := by
    rw [hY]; linarith [h1, h2]
  have hpos : 0 ≤ κ / 2 * (1 - lam * κ) * B * Sg :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hS
  have hκ2I : 0 ≤ κ ^ 2 * I := mul_nonneg (by positivity) hI
  have hom : 0 ≤ mu / E := div_nonneg hmu0 hE.le
  have hYom : Y ≤ (1 + mu / E) * Y := by
    have := mul_nonneg hom (by linarith : 0 ≤ Y)
    linarith
  have hmuS : mu * κ * Sg ≤ κ / 2 * (1 - lam * κ) * B * Sg := by
    have := mul_le_mul_of_nonneg_right hmuB (mul_nonneg (by linarith : (0 : ℝ) ≤ κ) hS)
    linarith
  have hX : κ ^ 2 * I ≤ -(mu * κ * Sg) + (1 + mu / E) * Y := by linarith
  have h5 : I ≤ κ ^ 2 * I := by
    have := mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ κ ^ 2) hI
    linarith
  have hfin : I ≤ K * (-(mu * κ * Sg) + (1 + mu / E) * Y) := by
    have := mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ -(mu * κ * Sg) + (1 + mu / E) * Y)
    linarith
  exact div_le_div_of_nonneg_right hfin hE.le

variable {G}

/-- Summing `helm λ δ r = 𝟙_u` over `A`: the pairs inside `A` cancel. -/
theorem sum_helm_eq {lam δ : ℝ} {r : V → ℝ} {u : V}
    (hhelm : helm G lam δ r = fun x => if x = u then 1 else 0) (A : Finset V) :
    lam / 2 * ∑ p ∈ bd G A, r p.2 = lam / 2 * ∑ p ∈ bd G A, r p.1
      + δ * ∑ x ∈ A, (deg G x : ℝ) * r x - (if u ∈ A then 1 else 0) := by
  have h : ∀ x, helm G lam δ r x = δ * deg G x * r x - lam / 2 * ∑ y ∈ nbr G x, (r y - r x) := by
    intro x
    simp only [helm, sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [deg]; ring
  have hsum : ∑ x ∈ A, helm G lam δ r x = if u ∈ A then 1 else 0 := by
    rw [hhelm]; simp [sum_ite_eq']
  have e : ∑ x ∈ A, δ * (deg G x : ℝ) * r x = δ * ∑ x ∈ A, (deg G x : ℝ) * r x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  rw [sum_congr rfl (fun x _ => h x), sum_sub_distrib, e, ← mul_sum, sum_nbr_sub_eq_bd,
    sum_sub_distrib] at hsum
  linarith

/-- **One step** (Lemma 5 of the note). -/
theorem onestep {lam δ κ mu E : ℝ} {S : ℕ} {u : V}
    (hlam : 0 ≤ lam) (hκ : 1 ≤ κ) (hlk : lam * κ ≤ 1) (hδ : 0 < δ)
    (hSδ : κ * δ * (4 * S) ≤ 1 - lam * κ) (hmu0 : 0 ≤ mu) (hmu : mu ≤ (1 - lam * κ) / 2) (hE : 0 < E)
    {Es : ℝ} (hEs : 0 < Es)
    {A : Finset V} (hA1 : 1 ≤ A.card) (hAS : A.card ≤ S) (hB : 1 ≤ (bd G A).card)
    (hBs : E ≤ Es * (bd G A).card)
    {r : V → ℝ} (hr : ∀ x, 0 ≤ r x) (hhelm : helm G lam δ r = fun x => if x = u then 1 else 0) :
    (if u ∈ A then 1 else 0) / E ≤ gk κ r A - (1 + mu / Es) * Qe G lam E (gk κ r) A := by
  set a := A.card with ha
  set K := κ ^ (a - 1) with hK
  set Sg := ∑ x ∈ A, r x with hSg
  set B : ℝ := ((bd G A).card : ℝ) with hBdef
  have hpowa : κ ^ a = K * κ := by rw [hK, ← pow_succ, Nat.sub_add_cancel hA1]
  have hgA : gk κ r A = K * κ * Sg := by rw [gk, ← ha, hpowa]
  have herase : ∀ p ∈ bd G A, gk κ r (A.erase p.1) = K * (Sg - r p.1) := by
    intro p hp
    have hp1 := (mem_bd.mp hp).1
    rw [gk, card_erase_of_mem hp1, sum_erase_eq_sub hp1]
  have hinsert : ∀ p ∈ bd G A, gk κ r (insert p.2 A) = K * κ ^ 2 * (Sg + r p.2) := by
    intro p hp
    have hp2 := (mem_bd.mp hp).2.1
    rw [gk, card_insert_of_notMem hp2, sum_insert hp2, ← ha, pow_succ, hpowa]
    ring
  have hsumQ : ∑ p ∈ bd G A, (gk κ r (A.erase p.1) + gk κ r (insert p.2 A)) =
      K * (B * Sg - ∑ p ∈ bd G A, r p.1) + K * κ ^ 2 * (B * Sg + ∑ p ∈ bd G A, r p.2) := by
    rw [sum_congr rfl fun p hp => by rw [herase p hp, hinsert p hp], sum_add_distrib, ← mul_sum,
      ← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hQe : Qe G lam E (gk κ r) A = (1 - B / E) * (K * κ * Sg)
      + lam / (2 * E) * (K * (B * Sg - ∑ p ∈ bd G A, r p.1) + K * κ ^ 2 * (B * Sg + ∑ p ∈ bd G A, r p.2)) := by
    rw [Qe, hsumQ, hgA]
  rw [hQe, hgA]
  have hBr : (1 : ℝ) ≤ B := by rw [hBdef]; exact_mod_cast hB
  have hSg0 : 0 ≤ Sg := sum_nonneg fun x _ => hr x
  have hP1 : ∑ p ∈ bd G A, r p.1 ≤ B * Sg := by
    calc ∑ p ∈ bd G A, r p.1 ≤ ∑ _p ∈ bd G A, Sg :=
          sum_le_sum fun p hp => single_le_sum (fun x _ => hr x) (mem_bd.mp hp).1
      _ = B * Sg := by rw [sum_const, nsmul_eq_mul]
  have hdegx : ∀ x ∈ A, κ * δ * (deg G x : ℝ) ≤ (1 - lam * κ) / 2 * B := by
    intro x hx
    have h1 : (deg G x : ℝ) ≤ S + B := by
      have := deg_le_card_add_bd G hx
      have h' : (deg G x : ℝ) ≤ (a : ℝ) + B := by rw [hBdef, ha]; exact_mod_cast this
      have : (a : ℝ) ≤ S := by exact_mod_cast hAS
      linarith
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hA1.trans hAS
    have hkd : 0 ≤ κ * δ := mul_nonneg (by linarith) hδ.le
    have h2 : (S : ℝ) + B ≤ 2 * S * B := by nlinarith
    calc κ * δ * (deg G x : ℝ) ≤ κ * δ * (2 * S * B) := mul_le_mul_of_nonneg_left (h1.trans h2) hkd
      _ = κ * δ * (4 * S) * B / 2 := by ring
      _ ≤ (1 - lam * κ) * B / 2 := by gcongr
      _ = (1 - lam * κ) / 2 * B := by ring
  have hD1 : κ * δ * ∑ x ∈ A, (deg G x : ℝ) * r x ≤ (1 - lam * κ) / 2 * B * Sg := by
    rw [mul_sum, hSg, mul_sum]
    exact sum_le_sum fun x hx => by
      have := mul_le_mul_of_nonneg_right (hdegx x hx) (hr x)
      linarith [this]
  have hK1 : 1 ≤ K := one_le_pow₀ hκ
  have hI : (0 : ℝ) ≤ if u ∈ A then 1 else 0 := by split_ifs <;> norm_num
  have hBs' : E ≤ Es * B := by rw [hBdef]; exact hBs
  have hmu' : mu * E / Es ≤ (1 - lam * κ) / 2 * B := by
    have h1 : E / Es ≤ B := by rw [div_le_iff₀ hEs]; linarith
    have h2 : mu * E / Es = mu * (E / Es) := by ring
    have h3 : mu * (E / Es) ≤ mu * B := mul_le_mul_of_nonneg_left h1 hmu0
    have h4 : mu * B ≤ (1 - lam * κ) / 2 * B := mul_le_mul_of_nonneg_right hmu (by linarith)
    linarith
  have key := onestep_alg (mu := mu * E / Es) hK1 hκ hlam hlk (by positivity) hE (by linarith) hmu'
    hSg0 hI hP1 hD1 (sum_helm_eq hhelm A)
  have e : mu * E / Es / E = mu / Es := by field_simp
  rw [e] at key
  exact key

end StrongKDesign.SetChain
