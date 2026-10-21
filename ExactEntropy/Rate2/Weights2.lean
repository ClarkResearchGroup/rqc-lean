import ExactEntropy.Rate2.Master2
import RqcLean.Analysis.EulerMaclaurin
import RqcLean.Spectral.Alternant
import RqcLean.Spectral.Labels
import RqcLean.Spectral.Psi

/-!
# Rate note 2, §3: the weights at `n = 1` (`lem:weights2`, l. 218–241)

For `d = k + 3` (0-indexed; the note's `m` is Lean's `m + 1`), with `D = d` as a real number:

| label | value `c(1)` | derivative `c′(1)` |
|---|---|---|
| `c2 d 0` (`μ=(2)`, `m=1`) | `n_{(3)}` | `n_{(3)}(H_{d+2} − 11/6)` |
| `c2 d 1` (`μ=(2)`, `m=2`) | `n_{(2,1)}` | `n_{(2,1)}(H_{d−1} − 3/2)` |
| `c2 d (i+2)` (`m = i+3 ≥ 3`) | `0` | `w2 d (i+3)` |
| `c11 d 0` (`μ=(1,1)`, `m=1`) | `n_{(2,1)}` | `n_{(2,1)}(H_{d+1} − 4/3)` |
| `c11 d 1` (`m=2`) | `0` | `−n_{(1,1)} d/2` |
| `c11 d 2` (`m=3`) | `n_{(1³)}` | `n_{(1³)}(H_{d−2} − 5/2)` |
| `c11 d (i+3)` (`m = i+4 ≥ 4`) | `0` | `w11 d (i+4)` |

Proof pattern (l. 231–239): with `β = δ + μ`, `c^μ_m(n) = n_μ ∏_{j≠m} (β_m + n − β_j)/(β_m − β_j)`
(`Rqc.Spherical.vand_shift_div`); logarithmic derivatives are harmonic sums; at a zero value the factor
`j = m − 1` is `(n − 1)/(−1)` and the rest telescopes. Templates: `Rate.c1_zero_one`,
`Rate.hasDerivAt_c1_zero`, `Rate.c1_ss_one`, `Rate.hasDerivAt_c1_ss` (Master1 l. 200–330),
`Rqc.Spherical.cm_succ_hasDerivAt`, `Rqc.Spherical.cOne_hasDerivAt`. Checked numerically in
`notes/rate_note2/formal_checks/check_weights2.py` (Lean 0-indexed form).
-/

open Rqc.Spherical (staircase shift vand)

noncomputable section

namespace Rate2

variable {k : ℕ}

/-! ## Helpers: products of affine factors, harmonic sums, the labels -/

/-- `P_a^K(n) = ∏_{p<K} (n + p + a)/(p + a)` -/
private def w2Pa (K a : ℕ) (n : ℝ) : ℝ := ∏ p : Fin K, (n + (p : ℝ) + a) / ((p : ℝ) + a)

private theorem w2Pa_one (K a : ℕ) (ha : 1 ≤ a) : w2Pa K a 1 = ((K : ℝ) + a) / a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold w2Pa
  induction K with
  | zero => simp; field_simp
  | succ K ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    have h1 : (a : ℝ) ≠ 0 := by positivity
    have h2 : (K : ℝ) + a ≠ 0 := by positivity
    field_simp
    ring

private theorem w2_harm (K a : ℕ) :
    ∑ p : Fin K, 1 / ((p : ℝ) + a + 1) = Rqc.EulerMaclaurin.H (K + a) - Rqc.EulerMaclaurin.H a := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show K + 1 + a = (K + a) + 1 by ring, Walk.Moments_H_succ]
    push_cast
    ring

/-- logarithmic derivative of a finite product -/
private theorem w2_hasDerivAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) x) (hne : ∀ j ∈ s, f j x ≠ 0) :
    HasDerivAt (fun n => ∏ j ∈ s, f j n) ((∏ j ∈ s, f j x) * ∑ j ∈ s, f' j / f j x) x := by
  refine (HasDerivAt.fun_finsetProd hf).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_eq_mul, ← Finset.mul_prod_erase s (fun i => f i x) hj]
  field_simp [hne j hj]

private theorem w2Pa_hasDerivAt (K a : ℕ) (ha : 1 ≤ a) :
    HasDerivAt (w2Pa K a)
      (((K : ℝ) + a) / a * (Rqc.EulerMaclaurin.H (K + a) - Rqc.EulerMaclaurin.H a)) 1 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hf : ∀ p ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun n : ℝ => (n + (p : ℝ) + a) / ((p : ℝ) + a)) (1 / ((p : ℝ) + a)) 1 :=
    fun p _ => (((hasDerivAt_id' (x := (1 : ℝ))).add_const _).add_const _).div_const _
  have hne : ∀ p ∈ (Finset.univ : Finset (Fin K)),
      (fun n : ℝ => (n + (p : ℝ) + a) / ((p : ℝ) + a)) 1 ≠ 0 := by
    intro p _
    have : (0 : ℝ) ≤ p := by positivity
    simp only
    exact div_ne_zero (by linarith) (by linarith)
  have h := w2_hasDerivAt_prod _ _ _ 1 hf hne
  have hfun : w2Pa K a = fun n => ∏ p : Fin K, (n + (p : ℝ) + a) / ((p : ℝ) + a) := rfl
  rw [hfun]
  convert h using 1
  have hv : ∏ p : Fin K, (1 + (p : ℝ) + a) / ((p : ℝ) + a) = ((K : ℝ) + a) / a := w2Pa_one K a ha
  rw [hv, ← w2_harm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have : (0 : ℝ) ≤ p := by positivity
  have h1 : (p : ℝ) + a ≠ 0 := by linarith
  have h2 : 1 + (p : ℝ) + a ≠ 0 := by linarith
  field_simp
  ring

private theorem w2_prod_erase_ite {n : ℕ} (g : Fin n → ℝ) (m : Fin n) :
    ∏ j ∈ Finset.univ.erase m, g j = ∏ j, (if j = m then 1 else g j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = m then 1 else g j) (Finset.mem_univ m),
    ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm

private theorem w2_H1 : Rqc.EulerMaclaurin.H 1 = 1 := by
  simp [Rqc.EulerMaclaurin.H]

private theorem w2_H2 : Rqc.EulerMaclaurin.H 2 = 3 / 2 := by
  have h := Walk.Moments_H_succ 1
  rw [w2_H1] at h; norm_num at h; linarith

private theorem w2_H3 : Rqc.EulerMaclaurin.H 3 = 11 / 6 := by
  have h := Walk.Moments_H_succ 2
  rw [w2_H2] at h; norm_num at h; linarith

/-! label values, `d = k + 3` -/

private theorem w2_lab2_zero : lab2 (k + 3) 0 = (k : ℝ) + 4 := by
  simp [lab2, Rqc.partLabel, staircase]; ring

private theorem w2_lab2_succ (j : Fin (k + 2)) : lab2 (k + 3) j.succ = (k : ℝ) + 1 - j := by
  simp [lab2, Rqc.partLabel, staircase, Fin.val_succ]; ring

private theorem w2_lab11_zero : lab11 (k + 3) 0 = (k : ℝ) + 3 := by
  simp [lab11, Rqc.partLabel, staircase]

private theorem w2_lab11_one : lab11 (k + 3) 1 = (k : ℝ) + 2 := by
  simp [lab11, Rqc.partLabel, staircase]; ring

private theorem w2_lab11_ss (j : Fin (k + 1)) : lab11 (k + 3) j.succ.succ = (k : ℝ) - j := by
  simp [lab11, Rqc.partLabel, staircase, Fin.val_succ]; ring


private theorem w2_lab2_one : lab2 (k + 3) 1 = (k : ℝ) + 1 := by
  simp [lab2, Rqc.partLabel, staircase]; ring

private theorem w2_lab2_ss (j : Fin (k + 1)) : lab2 (k + 3) j.succ.succ = (k : ℝ) - j := by
  rw [w2_lab2_succ, Fin.val_succ]; push_cast; ring

private theorem w2_two_eq : (2 : Fin (k + 3)) = (0 : Fin (k + 1)).succ.succ := by
  ext; simp [Nat.mod_eq_of_lt (show 2 < k + 3 by omega)]

private theorem w2_lab2_inj : Function.Injective (lab2 (k + 3)) := by
  intro a b h
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp only [w2_lab2_zero, w2_lab2_succ] at h
  · rfl
  · rename_i j; have : (0 : ℝ) ≤ j := by positivity
    linarith
  · rename_i j; have : (0 : ℝ) ≤ j := by positivity
    linarith
  · rename_i i j
    have : (i : ℝ) = j := by linarith
    rw [Fin.succ_inj]; exact Fin.ext (by exact_mod_cast this)

private theorem w2_lab11_s1 : lab11 (k + 3) (1 : Fin (k + 2)).succ = (k : ℝ) := by
  rw [← Fin.succ_zero_eq_one, w2_lab11_ss]; simp

private theorem w2_lab11_inj : Function.Injective (lab11 (k + 3)) := by
  intro a b h
  have key : ∀ x : Fin (k + 3), (x = 0 ∧ lab11 (k + 3) x = (k : ℝ) + 3)
      ∨ (x = 1 ∧ lab11 (k + 3) x = (k : ℝ) + 2)
      ∨ (∃ p : Fin (k + 1), x = p.succ.succ ∧ lab11 (k + 3) x = (k : ℝ) - p) := by
    intro x
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · exact Or.inl ⟨rfl, w2_lab11_zero⟩
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨p, rfl⟩
    · exact Or.inr (Or.inl ⟨Fin.succ_zero_eq_one, by rw [Fin.succ_zero_eq_one]; exact w2_lab11_one⟩)
    · exact Or.inr (Or.inr ⟨p, rfl, w2_lab11_ss p⟩)
  rcases key a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨p, rfl, ha⟩ <;>
    rcases key b with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨q, rfl, hb⟩ <;> have h2 := ha.symm.trans (h.trans hb)
  all_goals first
    | rfl
    | (exfalso; linarith)
    | rw [show p = q from Fin.ext (by exact_mod_cast (show (p : ℝ) = q by linarith))]

private theorem w2_negdiv {x y a b : ℝ} (h1 : x = -a) (h2 : y = -b) : x / y = a / b := by
  rw [h1, h2, neg_div_neg_eq]

/-! ## General-`n` closed forms -/

private theorem w2_c2_eq (m : Fin (k + 3)) (n : ℝ) :
    c2 (k + 3) m n = nW2 ((k + 3 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase m,
      (lab2 (k + 3) m + n - lab2 (k + 3) j) / (lab2 (k + 3) m - lab2 (k + 3) j) := by
  have hN : vand (lab2 (k + 3)) / vand (staircase (k + 3))
      = (((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 3) / 2 := Rqc.Spectral.n_two (k := k + 1)
  have hv : vand (lab2 (k + 3)) ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr w2_lab2_inj
  have hδ : vand (staircase (k + 3)) ≠ 0 := Rqc.Spherical.vand_staircase_ne_zero
  unfold c2 labM2
  rw [← Rqc.Spherical.vand_shift_div _ w2_lab2_inj]
  have e : nW2 ((k + 3 : ℕ) : ℝ) = vand (lab2 (k + 3)) / vand (staircase (k + 3)) := by
    rw [hN]; unfold nW2; push_cast; ring
  rw [e]
  field_simp

private theorem w2_c11_eq (m : Fin (k + 3)) (n : ℝ) :
    c11 (k + 3) m n = nW11 ((k + 3 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase m,
      (lab11 (k + 3) m + n - lab11 (k + 3) j) / (lab11 (k + 3) m - lab11 (k + 3) j) := by
  have hN : vand (lab11 (k + 3)) / vand (staircase (k + 3))
      = (((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 1) / 2 := Rqc.Spectral.n_one_one (k := k + 1)
  have hv : vand (lab11 (k + 3)) ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr w2_lab11_inj
  have hδ : vand (staircase (k + 3)) ≠ 0 := Rqc.Spherical.vand_staircase_ne_zero
  unfold c11 labM11
  rw [← Rqc.Spherical.vand_shift_div _ w2_lab11_inj]
  have e : nW11 ((k + 3 : ℕ) : ℝ) = vand (lab11 (k + 3)) / vand (staircase (k + 3)) := by
    rw [hN]; unfold nW11; push_cast; ring
  rw [e]
  field_simp

private theorem w2_c2_zero_eq (n : ℝ) :
    c2 (k + 3) 0 n = nW2 ((k + 3 : ℕ) : ℝ) * w2Pa (k + 2) 3 n := by
  rw [w2_c2_eq, Rqc.Spherical.prod_erase_zero]
  congr 1
  unfold w2Pa
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [w2_lab2_zero, w2_lab2_succ]
  push_cast
  congr 1 <;> ring

private theorem w2_c2_one_eq (n : ℝ) :
    c2 (k + 3) 1 n = nW2 ((k + 3 : ℕ) : ℝ) * ((3 - n) / 3 * w2Pa (k + 1) 1 n) := by
  rw [w2_c2_eq, w2_prod_erase_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
  congr 1
  simp only [Fin.succ_zero_eq_one, ite_true, one_mul, Fin.succ_succ_ne_one, ite_false,
    show ((0 : Fin (k + 3)) = 1) = False from by simp, w2_lab2_one, w2_lab2_zero, w2_lab2_ss]
  congr 1
  · exact w2_negdiv (by ring) (by ring)
  · unfold w2Pa
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast
    congr 1 <;> ring

private theorem w2_c2_ss_eq (i : Fin (k + 1)) (n : ℝ) :
    c2 (k + 3) i.succ.succ n
      = nW2 ((k + 3 : ℕ) : ℝ) * (((i : ℝ) + 4 - n) / ((i : ℝ) + 4) * Rqc.Spherical.cm (k + 2) i.succ n) := by
  rw [w2_c2_eq, w2_prod_erase_ite, Fin.prod_univ_succ]
  unfold Rqc.Spherical.cm
  rw [Rqc.Spherical.vand_shift_div _ Rqc.Spherical.staircase_injective, w2_prod_erase_ite]
  congr 1
  congr 1
  · rw [ite_eq_right (Fin.succ_ne_zero _).symm, w2_lab2_zero, w2_lab2_ss]
    exact w2_negdiv (by ring) (by ring)
  · refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p = i.succ
    · subst hp; simp
    · rw [ite_eq_right (fun h => hp (Fin.succ_injective _ h)), ite_eq_right hp, w2_lab2_ss, w2_lab2_succ]
      simp only [staircase, Fin.val_succ]
      push_cast
      congr 1 <;> ring

private theorem w2_c11_zero_eq (n : ℝ) :
    c11 (k + 3) 0 n = nW11 ((k + 3 : ℕ) : ℝ) * ((n + 1) * w2Pa (k + 1) 3 n) := by
  rw [w2_c11_eq, Rqc.Spherical.prod_erase_zero, Fin.prod_univ_succ]
  congr 1
  simp only [Fin.succ_zero_eq_one, w2_lab11_one, w2_lab11_zero, w2_lab11_ss]
  congr 1
  · field_simp; ring
  · unfold w2Pa
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast
    congr 1 <;> ring

private theorem w2_c11_one_eq (n : ℝ) :
    c11 (k + 3) 1 n = nW11 ((k + 3 : ℕ) : ℝ) * ((1 - n) * w2Pa (k + 1) 2 n) := by
  rw [w2_c11_eq, w2_prod_erase_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
  congr 1
  simp only [Fin.succ_zero_eq_one, ite_true, one_mul, Fin.succ_succ_ne_one, ite_false,
    show ((0 : Fin (k + 3)) = 1) = False from by simp, w2_lab11_one, w2_lab11_zero, w2_lab11_ss]
  congr 1
  · field_simp; ring
  · unfold w2Pa
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast
    congr 1 <;> ring

private theorem w2_c11_two_eq (n : ℝ) :
    c11 (k + 3) 2 n
      = nW11 ((k + 3 : ℕ) : ℝ) * ((3 - n) / 3 * ((2 - n) / 2 * w2Pa k 1 n)) := by
  rw [w2_c11_eq, w2_two_eq, w2_prod_erase_ite, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  congr 1
  simp only [Fin.succ_inj, (Fin.succ_ne_zero _).symm, ite_true, ite_false, one_mul,
    Fin.succ_succ_ne_one, w2_lab11_zero, Fin.succ_zero_eq_one, w2_lab11_one, w2_lab11_ss,
    w2_lab11_s1, Fin.val_succ]
  congr 1
  · exact w2_negdiv (by ring) (by ring)
  congr 1
  · exact w2_negdiv (by ring) (by ring)
  · unfold w2Pa
    refine Finset.prod_congr rfl fun p _ => ?_
    push_cast
    congr 1 <;> ring

private theorem w2_c11_sss_eq (i : Fin k) (n : ℝ) :
    c11 (k + 3) i.succ.succ.succ n
      = nW11 ((k + 3 : ℕ) : ℝ) * (((i : ℝ) + 4 - n) / ((i : ℝ) + 4)
          * (((i : ℝ) + 3 - n) / ((i : ℝ) + 3) * Rqc.Spherical.cm (k + 1) i.succ n)) := by
  rw [w2_c11_eq, w2_prod_erase_ite, Fin.prod_univ_succ, Fin.prod_univ_succ]
  unfold Rqc.Spherical.cm
  rw [Rqc.Spherical.vand_shift_div _ Rqc.Spherical.staircase_injective, w2_prod_erase_ite]
  have e0 : ((0 : Fin (k + 3)) = i.succ.succ.succ) = False := by simp [Fin.ext_iff]
  simp only [e0, ite_false, Fin.succ_zero_eq_one, w2_lab11_zero, w2_lab11_one, w2_lab11_ss]
  congr 1
  congr 1
  · exact w2_negdiv (by simp only [Fin.val_succ]; push_cast; ring) (by simp only [Fin.val_succ]; push_cast; ring)
  congr 1
  · exact w2_negdiv (by simp only [Fin.val_succ]; push_cast; ring) (by simp only [Fin.val_succ]; push_cast; ring)
  · refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p = i.succ
    · subst hp; simp
    · rw [ite_eq_right (fun h => hp (Fin.succ_injective _ (Fin.succ_injective _ h))), ite_eq_right hp]
      simp only [staircase, Fin.val_succ]
      push_cast
      congr 1 <;> ring

/-! ## `μ = (2)` -/

theorem c2_zero_one : c2 (k + 3) 0 1 = nW3 ((k + 3 : ℕ) : ℝ) := by
  rw [w2_c2_zero_eq, w2Pa_one _ _ (by norm_num)]
  unfold nW2 nW3
  push_cast
  field_simp
  ring

theorem hasDerivAt_c2_zero :
    HasDerivAt (c2 (k + 3) 0)
      (nW3 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 + 2) - 11 / 6)) 1 := by
  rw [show c2 (k + 3) 0 = fun n => nW2 ((k + 3 : ℕ) : ℝ) * w2Pa (k + 2) 3 n from
    funext w2_c2_zero_eq]
  convert (w2Pa_hasDerivAt (k + 2) 3 (by norm_num)).const_mul (nW2 ((k + 3 : ℕ) : ℝ)) using 1
  rw [w2_H3, show k + 2 + 3 = k + 3 + 2 by ring]
  unfold nW2 nW3
  push_cast
  field_simp
  ring

theorem c2_one_one : c2 (k + 3) 1 1 = nW21 ((k + 3 : ℕ) : ℝ) := by
  rw [w2_c2_one_eq, w2Pa_one _ _ le_rfl]
  unfold nW2 nW21
  push_cast
  ring

theorem hasDerivAt_c2_one :
    HasDerivAt (c2 (k + 3) 1)
      (nW21 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 - 1) - 3 / 2)) 1 := by
  rw [show c2 (k + 3) 1 = fun n => nW2 ((k + 3 : ℕ) : ℝ) * ((3 - n) / 3 * w2Pa (k + 1) 1 n) from
    funext w2_c2_one_eq]
  have hA : HasDerivAt (fun n : ℝ => (3 - n) / 3) (-1 / 3) 1 :=
    ((hasDerivAt_id' (x := (1 : ℝ))).const_sub 3).div_const 3
  convert (hA.mul (w2Pa_hasDerivAt (k + 1) 1 le_rfl)).const_mul (nW2 ((k + 3 : ℕ) : ℝ)) using 1
  rw [w2Pa_one _ _ le_rfl, w2_H1, show k + 3 - 1 = k + 1 + 1 by omega]
  unfold nW2 nW21
  push_cast
  ring

/-- bulk `μ = (2)`, note's `m = i + 3 ≥ 3`: value `0` (the factor `j = m − 1` is `1 − n`) -/
theorem c2_ss_one (i : Fin (k + 1)) : c2 (k + 3) i.succ.succ 1 = 0 := by
  rw [w2_c2_ss_eq, show Rqc.Spherical.cm (k + 2) i.succ 1 = 0 from Walk.Moments_cm_succ_one i]
  ring

theorem hasDerivAt_c2_ss (i : Fin (k + 1)) :
    HasDerivAt (c2 (k + 3) i.succ.succ) (w2 (k + 3) ((i : ℕ) + 3)) 1 := by
  rw [show c2 (k + 3) i.succ.succ = fun n => nW2 ((k + 3 : ℕ) : ℝ)
      * (((i : ℝ) + 4 - n) / ((i : ℝ) + 4) * Rqc.Spherical.cm (k + 2) i.succ n) from
    funext (w2_c2_ss_eq i)]
  have hA : HasDerivAt (fun n : ℝ => ((i : ℝ) + 4 - n) / ((i : ℝ) + 4)) (-1 / ((i : ℝ) + 4)) 1 :=
    ((hasDerivAt_id' (x := (1 : ℝ))).const_sub _).div_const _
  have hcm : HasDerivAt (Rqc.Spherical.cm (k + 2) i.succ) (-(Rqc.Spherical.Rfac (k + 1) i 1)) 1 :=
    Rqc.Spherical.cm_succ_hasDerivAt i
  convert (hA.mul hcm).const_mul (nW2 ((k + 3 : ℕ) : ℝ)) using 1
  rw [show Rqc.Spherical.cm (k + 2) i.succ 1 = 0 from Walk.Moments_cm_succ_one i, Rqc.Spherical.Rfac_one']
  unfold w2 nW2
  push_cast
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (i : ℝ) + 4 ≠ 0 := by positivity
  have h3 : (i : ℝ) + 3 + 1 ≠ 0 := by positivity
  have h2 : (i : ℝ) + 3 - 2 ≠ 0 := by
    rw [show (i : ℝ) + 3 - 2 = (i : ℝ) + 1 by ring]; exact h1
  field_simp
  ring

/-! ## `μ = (1,1)` -/

theorem c11_zero_one : c11 (k + 3) 0 1 = nW21 ((k + 3 : ℕ) : ℝ) := by
  rw [w2_c11_zero_eq, w2Pa_one _ _ (by norm_num)]
  unfold nW11 nW21
  push_cast
  field_simp
  ring

theorem hasDerivAt_c11_zero :
    HasDerivAt (c11 (k + 3) 0)
      (nW21 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 + 1) - 4 / 3)) 1 := by
  rw [show c11 (k + 3) 0 = fun n => nW11 ((k + 3 : ℕ) : ℝ) * ((n + 1) * w2Pa (k + 1) 3 n) from
    funext w2_c11_zero_eq]
  have hA : HasDerivAt (fun n : ℝ => n + 1) 1 1 := (hasDerivAt_id' (x := (1 : ℝ))).add_const 1
  convert (hA.mul (w2Pa_hasDerivAt (k + 1) 3 (by norm_num))).const_mul
    (nW11 ((k + 3 : ℕ) : ℝ)) using 1
  rw [w2Pa_one _ _ (by norm_num), w2_H3, show k + 1 + 3 = k + 3 + 1 by ring]
  unfold nW11 nW21
  push_cast
  field_simp
  ring

/-- `δ + (1,2)` repeats an entry: value `0` -/
theorem c11_one_one : c11 (k + 3) 1 1 = 0 := by
  rw [w2_c11_one_eq]
  ring

theorem hasDerivAt_c11_one :
    HasDerivAt (c11 (k + 3) 1) (-(nW11 ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) / 2))) 1 := by
  rw [show c11 (k + 3) 1 = fun n => nW11 ((k + 3 : ℕ) : ℝ) * ((1 - n) * w2Pa (k + 1) 2 n) from
    funext w2_c11_one_eq]
  have hA : HasDerivAt (fun n : ℝ => 1 - n) (-1) 1 := (hasDerivAt_id' (x := (1 : ℝ))).const_sub 1
  convert (hA.mul (w2Pa_hasDerivAt (k + 1) 2 (by norm_num))).const_mul
    (nW11 ((k + 3 : ℕ) : ℝ)) using 1
  rw [w2Pa_one _ _ (by norm_num)]
  push_cast
  ring

theorem c11_two_one : c11 (k + 3) 2 1 = nW111 ((k + 3 : ℕ) : ℝ) := by
  rw [w2_c11_two_eq, w2Pa_one _ _ le_rfl]
  unfold nW11 nW111
  push_cast
  ring

theorem hasDerivAt_c11_two :
    HasDerivAt (c11 (k + 3) 2)
      (nW111 ((k + 3 : ℕ) : ℝ) * (Rqc.EulerMaclaurin.H (k + 3 - 2) - 5 / 2)) 1 := by
  rw [show c11 (k + 3) 2 = fun n => nW11 ((k + 3 : ℕ) : ℝ)
      * ((3 - n) / 3 * ((2 - n) / 2 * w2Pa k 1 n)) from funext w2_c11_two_eq]
  have hA3 : HasDerivAt (fun n : ℝ => (3 - n) / 3) (-1 / 3) 1 :=
    ((hasDerivAt_id' (x := (1 : ℝ))).const_sub 3).div_const 3
  have hA2 : HasDerivAt (fun n : ℝ => (2 - n) / 2) (-1 / 2) 1 :=
    ((hasDerivAt_id' (x := (1 : ℝ))).const_sub 2).div_const 2
  convert (hA3.mul (hA2.mul (w2Pa_hasDerivAt k 1 le_rfl))).const_mul
    (nW11 ((k + 3 : ℕ) : ℝ)) using 1
  simp only [Pi.mul_apply]
  rw [w2Pa_one _ _ le_rfl, w2_H1, show k + 3 - 2 = k + 1 by omega]
  unfold nW11 nW111
  push_cast
  ring

/-- bulk `μ = (1,1)`, note's `m = i + 4 ≥ 4`: value `0` -/
theorem c11_sss_one (i : Fin k) : c11 (k + 3) i.succ.succ.succ 1 = 0 := by
  rw [w2_c11_sss_eq, Walk.Moments_cm_succ_one]
  ring

theorem hasDerivAt_c11_sss (i : Fin k) :
    HasDerivAt (c11 (k + 3) i.succ.succ.succ) (w11 (k + 3) ((i : ℕ) + 4)) 1 := by
  rw [show c11 (k + 3) i.succ.succ.succ = fun n => nW11 ((k + 3 : ℕ) : ℝ)
      * (((i : ℝ) + 4 - n) / ((i : ℝ) + 4)
        * (((i : ℝ) + 3 - n) / ((i : ℝ) + 3) * Rqc.Spherical.cm (k + 1) i.succ n)) from
    funext (w2_c11_sss_eq i)]
  have hA4 : HasDerivAt (fun n : ℝ => ((i : ℝ) + 4 - n) / ((i : ℝ) + 4)) (-1 / ((i : ℝ) + 4)) 1 :=
    ((hasDerivAt_id' (x := (1 : ℝ))).const_sub _).div_const _
  have hA3 : HasDerivAt (fun n : ℝ => ((i : ℝ) + 3 - n) / ((i : ℝ) + 3)) (-1 / ((i : ℝ) + 3)) 1 :=
    ((hasDerivAt_id' (x := (1 : ℝ))).const_sub _).div_const _
  convert (hA4.mul (hA3.mul (Rqc.Spherical.cm_succ_hasDerivAt i))).const_mul
    (nW11 ((k + 3 : ℕ) : ℝ)) using 1
  simp only [Pi.mul_apply]
  rw [Walk.Moments_cm_succ_one, Rqc.Spherical.Rfac_one']
  unfold w11 nW11
  push_cast
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (i : ℝ) + 3 ≠ 0 := by positivity
  have h4 : (i : ℝ) + 4 ≠ 0 := by positivity
  have h2 : (i : ℝ) + 4 - 3 ≠ 0 := by
    rw [show (i : ℝ) + 4 - 3 = (i : ℝ) + 1 by ring]; exact h1
  field_simp
  ring

end Rate2
