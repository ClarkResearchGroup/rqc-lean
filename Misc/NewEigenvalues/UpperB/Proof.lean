import Mathlib
import Misc.NewEigenvalues.UpperB.Statement

/-!
# Analytic lemmas of the proof of Theorem U(b): proofs

Proves the Props of `UpperB/Statement.lean`: `absorptionSup`, `absorptionStep`, `hDerivRatio`,
`quasiConvexH`, `assemblyPiece`.
-/

open Real

noncomputable section

namespace NewEigenvalues

theorem absorptionSup : AbsorptionSup := by
  intro a p ha hap
  have hp : 0 < p := lt_of_lt_of_le ha hap
  constructor
  · refine ⟨p / a - 1, ?_, ?_⟩
    · show 0 ≤ p / a - 1
      have : 1 ≤ p / a := (one_le_div ha).2 hap
      linarith
    · have h1 : -a * (p / a - 1) = a - p := by field_simp; ring
      have h2 : 1 + (p / a - 1) = p / a := by ring
      simp only [h1, h2]
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : (0 : ℝ) ≤ u := hu
    set x := (1 + u) * a / p with hx
    have hxpos : 0 < x := by positivity
    have h1 : (1 + u) = (p / a) * x := by rw [hx]; field_simp
    have h2 : (1 + u) ^ p = (p / a) ^ p * x ^ p := by
      rw [h1, Real.mul_rpow (by positivity) hxpos.le]
    have h3 : x ^ p ≤ exp (p * (x - 1)) := by
      rw [Real.rpow_def_of_pos hxpos]
      apply Real.exp_le_exp.2
      have := Real.log_le_sub_one_of_pos hxpos
      nlinarith only [this, hp]
    have h4 : p * (x - 1) = a * (1 + u) - p := by rw [hx]; field_simp
    show exp (-a * u) * (1 + u) ^ p ≤ _
    rw [h2]
    calc exp (-a * u) * ((p / a) ^ p * x ^ p)
        ≤ exp (-a * u) * ((p / a) ^ p * exp (p * (x - 1))) := by
          gcongr
      _ = exp (a - p) * (p / a) ^ p := by
          rw [h4]
          have : exp (-a * u) * exp (a * (1 + u) - p) = exp (a - p) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [← this]; ring

theorem absorptionStep : AbsorptionStep := by
  intro X θ κ k cε γ p hX hθ hκ hk hc hγ hγ1 hp hle
  set ε := cε / k with hε
  have hε0 : 0 < ε := by positivity
  set m := max (X - θ) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hA : 0 < m + ε := by linarith
  have hB : 0 < X + ε := by linarith
  set u := θ / ε with hu
  have hu0 : 0 ≤ u := by positivity
  have hBA : X + ε ≤ (m + ε) * (1 + u) := by
    have h1 : X - θ ≤ m := le_max_left _ _
    have h2 : θ ≤ (m + ε) * u := by
      have : (m + ε) * u = (m + ε) * θ / ε := by rw [hu]; ring
      rw [this, le_div_iff₀ hε0]
      nlinarith only [hm0, hε0, hθ]
    nlinarith only [h1, h2, hε0]
  set a := κ * cε * γ with ha
  have ha0 : 0 < a := by positivity
  have hE := (absorptionSup a p ha0 hle).2 ⟨u, hu0, rfl⟩
  have hexp : exp (-κ * k * θ) ≤ exp (-a * u) := by
    apply Real.exp_le_exp.2
    have : a * u = κ * γ * k * θ := by
      rw [ha, hu, hε]; field_simp
    have h2 : κ * γ * k * θ ≤ κ * k * θ := by
      have : 0 ≤ κ * k * θ := by positivity
      nlinarith only [this, hγ1, hκ, hk, hθ, mul_nonneg (mul_nonneg hκ.le hk.le) hθ]
    nlinarith only [this, h2]
  have hBp : (X + ε) ^ p ≤ (m + ε) ^ p * (1 + u) ^ p := by
    rw [← Real.mul_rpow hA.le (by linarith)]
    exact Real.rpow_le_rpow hB.le hBA hp.le
  have key : exp (-κ * k * θ) * (X + ε) ^ p ≤ (m + ε) ^ p * (exp (a - p) * (p / a) ^ p) := by
    calc exp (-κ * k * θ) * (X + ε) ^ p
        ≤ exp (-a * u) * ((m + ε) ^ p * (1 + u) ^ p) := by
          apply mul_le_mul hexp hBp (by positivity) (by positivity)
      _ = (m + ε) ^ p * (exp (-a * u) * (1 + u) ^ p) := by ring
      _ ≤ _ := by gcongr
  set E := exp (a - p) * (p / a) ^ p
  have hApos : 0 < (m + ε) ^ p := Real.rpow_pos_of_pos hA p
  have hBpos : 0 < (X + ε) ^ p := Real.rpow_pos_of_pos hB p
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [Real.rpow_neg hA.le, Real.rpow_neg hB.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hApos hBpos]
  linarith only [key, mul_comm E ((m + ε) ^ p)]

theorem hDerivRatio : HDerivRatio := by
  intro p c t hc ht
  have htc : 0 < t + c := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - p)) ((1 - p) * t ^ (1 - p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ => (x + c) ^ p) (1 * p * (t + c) ^ (p - 1)) t := by
    have := (hasDerivAt_id t).add_const c
    exact this.rpow_const (Or.inl htc.ne')
  have h3 := h1.mul h2
  show HasDerivAt (fun x : ℝ => x ^ (1 - p) * (x + c) ^ p) _ t
  refine h3.congr_deriv ?_
  rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one htc.ne', hQC]
  field_simp
  ring

private lemma hQC_pos {p c t : ℝ} (hc : 0 < c) (ht : 0 < t) : 0 < hQC p c t := by
  unfold hQC
  have : 0 < t + c := by linarith
  positivity

theorem quasiConvexH : QuasiConvexH := by
  intro p c a b hp hc ha hab t ht
  obtain ⟨hat, htb⟩ := ht
  have hder : ∀ s : ℝ, 0 < s → HasDerivAt (hQC p c) (hQC p c s * ((s - (p - 1) * c) / (s * (s + c)))) s :=
    fun s hs => hDerivRatio p c s hc hs
  have hcont : ContinuousOn (hQC p c) (Set.Ioi 0) :=
    fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (hQC p c) (Set.Ioi 0) :=
    fun s hs => (hder s hs).differentiableAt.differentiableWithinAt
  set m := (p - 1) * c with hm
  have hm0 : 0 < m := by rw [hm]; exact mul_pos (by linarith) hc
  have ht0 : 0 < t := lt_of_lt_of_le ha hat
  rcases le_total t m with h | h
  · -- antitone on (0, m]
    have hanti : AntitoneOn (hQC p c) (Set.Ioc 0 m) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 m)
      · exact hcont.mono (fun s hs => hs.1)
      · exact hdiff.mono (by rw [interior_Ioc]; exact fun s hs => hs.1)
      · intro s hs
        rw [interior_Ioc] at hs
        rw [(hder s hs.1).deriv]
        have := hQC_pos (p := p) hc hs.1
        have h2 : (s - m) / (s * (s + c)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (by have := hs.1; positivity)
        exact mul_nonpos_of_nonneg_of_nonpos this.le h2
    exact le_trans (hanti ⟨ha, le_trans hat h⟩ ⟨ht0, h⟩ hat) (le_max_left _ _)
  · have hmono : MonotoneOn (hQC p c) (Set.Ici m) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici m)
      · exact hcont.mono (fun s hs => lt_of_lt_of_le hm0 hs)
      · exact hdiff.mono (by rw [interior_Ici]; exact fun s hs => lt_trans hm0 hs)
      · intro s hs
        rw [interior_Ici] at hs
        have hs0 : 0 < s := lt_trans hm0 hs
        rw [(hder s hs0).deriv]
        have := hQC_pos (p := p) hc hs0
        have h2 : 0 ≤ (s - m) / (s * (s + c)) :=
          div_nonneg (sub_nonneg.2 (le_of_lt hs)) (by positivity)
        exact mul_nonneg this.le h2
    exact le_trans (hmono h (le_trans h htb) htb) (le_max_right _ _)

private lemma hQC_eq {p c t : ℝ} (ht : 0 < t) (hc : 0 < c) :
    hQC p c t = t * ((t + c) / t) ^ p := by
  unfold hQC
  rw [Real.div_rpow (by linarith) ht.le, Real.rpow_sub ht, Real.rpow_one]
  field_simp

theorem assemblyPiece : AssemblyPiece := by
  intro p c t₁ t k hp hc ht₁ ht hk hkt
  set A := (1 / 2 + c) ^ p
  set B := (2 * t₁) ^ (1 - p) * (t₁ + c) ^ p
  have hp1 : 1 - p < 0 := by linarith
  have h2p : 0 < (2 : ℝ) ^ (1 - p) := by positivity
  have hk0 : 0 < k := by linarith
  have hkp : k ^ (1 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk hp1.le
  have hmin1 : min 1 (t₁ / t) ≤ 1 := min_le_left _ _
  have hmin0 : 0 ≤ min 1 (t₁ / t) := le_min zero_le_one (by positivity)
  have htc : 0 ≤ (t + c) ^ p := by positivity
  rcases le_or_gt t (1 / 2) with h | h
  · have h1 : (t + c) ^ p ≤ A := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    calc k ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p ≤ 1 * 1 * A := by
          apply mul_le_mul (mul_le_mul hkp hmin1 hmin0 zero_le_one) h1 htc (by norm_num)
      _ ≤ max A B := by rw [one_mul, one_mul]; exact le_max_left _ _
  · have ht0 : 0 < t := by linarith
    have h2t : 0 < 2 * t := by linarith
    have hk2 : k ^ (1 - p) ≤ (2 * t) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos h2t hkt hp1.le
    have hmax : 2 ^ (1 - p) * hQC p c t₁ = B := by
      show _ = (2 * t₁) ^ (1 - p) * (t₁ + c) ^ p
      unfold hQC; rw [Real.mul_rpow (by norm_num) ht₁.le]; ring
    have hA : 2 ^ (1 - p) * hQC p c (1 / 2) = A := by
      show _ = (1 / 2 + c) ^ p
      unfold hQC
      have : (2 : ℝ) ^ (1 - p) * (1 / 2) ^ (1 - p) = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      calc (2 : ℝ) ^ (1 - p) * ((1 / 2) ^ (1 - p) * (1 / 2 + c) ^ p)
          = (2 ^ (1 - p) * (1 / 2) ^ (1 - p)) * (1 / 2 + c) ^ p := by ring
        _ = A := by rw [this, one_mul]
    have hbase : k ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p
        ≤ (2 * t) ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p := by
      gcongr
    have h2t' : (2 * t) ^ (1 - p) = 2 ^ (1 - p) * t ^ (1 - p) := Real.mul_rpow (by norm_num) ht0.le
    rcases le_or_gt t t₁ with h' | h'
    · have hh := quasiConvexH p c (1 / 2) t₁ hp hc (by norm_num) (by linarith) t ⟨h.le, h'⟩
      calc k ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p
          ≤ (2 * t) ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p := hbase
        _ ≤ (2 * t) ^ (1 - p) * 1 * (t + c) ^ p := by gcongr
        _ = 2 ^ (1 - p) * hQC p c t := by rw [h2t']; unfold hQC; ring
        _ ≤ 2 ^ (1 - p) * max (hQC p c (1 / 2)) (hQC p c t₁) := by gcongr
        _ = max A B := by
          rw [mul_max_of_nonneg _ _ h2p.le, hA, hmax]
    · have hmin : min 1 (t₁ / t) ≤ t₁ / t := min_le_right _ _
      have hle : t₁ * ((t + c) / t) ^ p ≤ t₁ * ((t₁ + c) / t₁) ^ p := by
        apply mul_le_mul_of_nonneg_left _ ht₁.le
        apply Real.rpow_le_rpow (by positivity) _ (by linarith)
        rw [add_div, add_div, div_self ht0.ne', div_self ht₁.ne']
        have : c / t ≤ c / t₁ := div_le_div_of_nonneg_left hc.le ht₁ h'.le
        linarith
      calc k ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p
          ≤ (2 * t) ^ (1 - p) * min 1 (t₁ / t) * (t + c) ^ p := hbase
        _ ≤ (2 * t) ^ (1 - p) * (t₁ / t) * (t + c) ^ p := by gcongr
        _ = 2 ^ (1 - p) * (t₁ * ((t + c) / t) ^ p) := by
            rw [h2t', Real.div_rpow (by linarith) ht0.le, Real.rpow_sub ht0, Real.rpow_one]
            field_simp
        _ ≤ 2 ^ (1 - p) * (t₁ * ((t₁ + c) / t₁) ^ p) := by gcongr
        _ = 2 ^ (1 - p) * hQC p c t₁ := by
            rw [hQC_eq ht₁ hc]
        _ = B := hmax
        _ ≤ max A B := le_max_right _ _

end NewEigenvalues
