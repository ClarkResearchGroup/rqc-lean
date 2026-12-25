import Designs.Strong.Additive.SecondMoments.Matchings.Sharp.OppositeLayer
import Misc.Designs.Sharpenings.MatchingsHoles.Gates

/-!
# One layer of a random perfect matching as an operator on functions of the support

`layerOp q F V` is the mean of `F` after one layer of gates on a uniformly random perfect matching, for the support
chain that starts from `V`. `PsiLip L F` says that `|F V - F W| ≤ L (ψ |V| - ψ |W|)` for nonempty `V ⊆ W`, where
`ψ(w) = 1/(w - 2/3)`.

## Main results

* `matchAvg_suppEx_eq_iterate`: `T` layers are the `T`-th iterate of `layerOp`.
* `PsiLip.layerOp`: a layer reduces the constant `L` by the factor `(1 + 128/n)/(2 - u)`, `u = 2/(q² + 1)`.
* `psiLip_of_mem_unit`: every function with values in `[0, 1]` has the constant `n²`.
* `psiLip_layerOp_card`: after one layer a bounded function of the size has the constant `3 q n^(3/2)`.

The factor `1 + 128/n` comes from the average over the matching: `ψ` of the number `o` of pairs that meet `V` is
compared with `ψ |V|`. The part `1/w` of `ψ` satisfies the comparison without loss (`PairCount.invOcc_sub_le`), and for the
rest the mean of `|V| - o ≤ |V|²/(n - 1)` is enough.
-/

open Finset

noncomputable section

namespace StrongDesign

open Graphical StrongKDesign LayerGates PairCount

variable {n q : ℕ}

/-! ## The potential -/

theorem psi_sub_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    psi a - psi b = ((b : ℝ) - a) / (((a : ℝ) - 2 / 3) * ((b : ℝ) - 2 / 3)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : (a : ℝ) - 2 / 3 ≠ 0 := by intro h; linarith only [ha', h]
  have h2 : (b : ℝ) - 2 / 3 ≠ 0 := by intro h; linarith only [hb', h]
  rw [psi, psi, div_sub_div _ _ h1 h2]
  ring

/-- Differences of `ψ` are at least those of `1/w`. -/
theorem sub_div_le_psi_sub {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : ((b : ℝ) - a) / (a * b) ≤ psi a - psi b := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a : ℝ) ≤ b := by exact_mod_cast h
  rw [psi_sub_eq ha (ha.trans h)]
  have h1 : 0 < (a : ℝ) - 2 / 3 := by linarith only [ha']
  have h2 : 0 < (b : ℝ) - 2 / 3 := by linarith only [ha', hb']
  exact div_le_div_of_nonneg_left (sub_nonneg.2 hb') (mul_pos h1 h2)
    (mul_le_mul (by linarith only) (by linarith only) h2.le (by linarith only [ha']))

theorem psi_anti {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b) : psi b ≤ psi a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a : ℝ) ≤ b := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by linarith only [ha']) (by linarith only [hb'])

theorem psi_pos {a : ℕ} (ha : 1 ≤ a) : 0 < psi a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  exact one_div_pos.2 (by linarith only [ha'])

theorem inv_le_psi {a : ℕ} (ha : 1 ≤ a) : 1 / (a : ℝ) ≤ psi a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  exact one_div_le_one_div_of_le (by linarith only [ha']) (by linarith only)

theorem psi_le {a : ℕ} (ha : 1 ≤ a) : psi a ≤ 3 / a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  rw [psi, div_le_div_iff₀ (by linarith only [ha']) (by linarith only [ha'])]
  linarith only [ha']

/-- The part of `ψ(j) - ψ(j + 1)` that is not in `1/j - 1/(j + 1)`. -/
def psiExtra (j : ℕ) : ℝ := (psi j - psi (j + 1)) - (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))

theorem psiExtra_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ psiExtra j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h := sub_div_le_psi_sub hj (Nat.le_succ j)
  have e : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = (((j + 1 : ℕ) : ℝ) - j) / (j * (j + 1 : ℕ)) := by
    push_cast
    field_simp
  unfold psiExtra
  rw [e]
  linarith only [h]

theorem psiExtra_sub_succ_le {j : ℕ} (hj : 1 ≤ j) : psiExtra j - psiExtra (j + 1) ≤ 4 / (j : ℝ) ^ 4 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have e : 4 / ((i + 1 : ℕ) : ℝ) ^ 4 - (psiExtra (i + 1) - psiExtra (i + 1 + 1)) =
      (288 * (i : ℝ) ^ 4 + 1604 * i ^ 3 + 3052 * i ^ 2 + 2204 * i + 404) /
        (((i : ℝ) + 1) ^ 4 * (i + 2) * (i + 3) * (3 * i + 1) * (3 * i + 4) * (3 * i + 7)) := by
    have p1 : ((i + 1 : ℕ) : ℝ) - 2 / 3 = (3 * i + 1) / 3 := by push_cast; ring
    have p2 : ((i + 1 + 1 : ℕ) : ℝ) - 2 / 3 = (3 * i + 4) / 3 := by push_cast; ring
    have p3 : ((i + 1 + 1 + 1 : ℕ) : ℝ) - 2 / 3 = (3 * i + 7) / 3 := by push_cast; ring
    unfold psiExtra psi
    rw [p1, p2, p3]
    push_cast
    have h2 : (i : ℝ) + 1 + 1 = i + 2 := by ring
    have h3 : (i : ℝ) + 2 + 1 = i + 3 := by ring
    rw [h2, h3]
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

theorem psiExtra_sub_le {o v : ℕ} (ho : 1 ≤ o) (h : o ≤ v) (hv : v ≤ 2 * o) :
    psiExtra o ≤ psiExtra v + 64 / (v : ℝ) ^ 4 * ((v : ℝ) - o) := by
  have ho' : (1 : ℝ) ≤ o := by exact_mod_cast ho
  have h1 : ∀ w, o ≤ w → psiExtra o ≤ psiExtra w + 4 / (o : ℝ) ^ 4 * ((w : ℝ) - o) := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base => simp
    | succ w hw ih =>
      have h2 := psiExtra_sub_succ_le (ho.trans hw)
      have hw' : (o : ℝ) ≤ w := by exact_mod_cast hw
      have h3 : 4 / (w : ℝ) ^ 4 ≤ 4 / (o : ℝ) ^ 4 := by gcongr
      push_cast
      linarith only [ih, h2, h3]
  refine (h1 v h).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ ?_))
  · have hv' : (v : ℝ) ≤ 2 * o := by exact_mod_cast hv
    have hv0 : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    have h4 : (v : ℝ) ^ 4 ≤ (2 * o) ^ 4 := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h4, show (2 * (o : ℝ)) ^ 4 = 16 * o ^ 4 by ring]
  · have : (o : ℝ) ≤ v := by exact_mod_cast h
    linarith only [this]

/-! ## Two sites in the same pair -/

/-- Two given sites are matched with probability at most `1/(n - 1)`. -/
theorem permAvg_matched_le (hn : 2 ≤ n) {x y : Fin n} (hxy : y ≠ x) :
    permAvg n (fun σ => if half (σ.symm x) = half (σ.symm y) then 1 else 0) ≤ 1 / ((n : ℝ) - 1) := by
  have hn' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [this]
  set P : Fin n → ℝ := fun y => permAvg n fun σ => if half (σ.symm x) = half (σ.symm y) then 1 else 0 with hP
  have hsame : ∀ z ∈ univ.erase x, P z = P y := by
    intro z hz
    have hzx : z ≠ x := (mem_erase.1 hz).1
    simp only [hP, permAvg]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap z y)) _ _ fun σ => ?_
    have h1 : (Equiv.mulLeft (Equiv.swap z y) σ).symm x = σ.symm x := by
      change σ.symm ((Equiv.swap z y).symm x) = _
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hzx.symm hxy.symm]
    have h2 : (Equiv.mulLeft (Equiv.swap z y) σ).symm y = σ.symm z := by
      change σ.symm ((Equiv.swap z y).symm y) = _
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    rw [h1, h2]
  have hsum : ∑ z ∈ univ.erase x, P z ≤ 1 := by
    rw [← permAvg_sum]
    refine (permAvg_mono fun σ => ?_).trans_eq (permAvg_const (n := n) 1)
    rw [sum_boole]
    have : #{z ∈ univ.erase x | half (σ.symm x) = half (σ.symm z)} ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      simp only [mem_filter, mem_erase, mem_univ, and_true] at ha hb
      have h1 : (σ.symm a).val ≠ (σ.symm x).val := fun h => ha.1 (σ.symm.injective (Fin.ext h))
      have h2 : (σ.symm b).val ≠ (σ.symm x).val := fun h => hb.1 (σ.symm.injective (Fin.ext h))
      refine σ.symm.injective (Fin.ext ?_)
      have h3 := ha.2
      have h4 := hb.2
      unfold half at h3 h4
      omega
    exact_mod_cast this
  rw [sum_congr rfl hsame, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one] at hsum
  rw [le_div_iff₀ hn', mul_comm]
  exact hsum

/-! ## The number of pairs that meet a set -/

theorem meetCount_eq_card_image (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    meetCount V (matchLayer σ) = (V.image fun x => half (σ.symm x)).card := by
  rw [meetCount_matchLayer hn, map_eq_image, image_image]
  rfl

theorem meetCount_pos (hn : Even n) (σ : Equiv.Perm (Fin n)) {V : Finset (Fin n)} (hV : V.Nonempty) :
    1 ≤ meetCount V (matchLayer σ) := by
  rw [meetCount_eq_card_image hn]
  exact card_pos.2 (hV.image _)

theorem meetCount_mono (hn : Even n) (σ : Equiv.Perm (Fin n)) {V W : Finset (Fin n)} (h : V ⊆ W) :
    meetCount V (matchLayer σ) ≤ meetCount W (matchLayer σ) := by
  rw [meetCount_eq_card_image hn, meetCount_eq_card_image hn]
  exact card_le_card (image_subset_image h)

theorem meetCount_le (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    meetCount V (matchLayer σ) ≤ V.card := by
  rw [meetCount_eq_card_image hn]
  exact card_image_le

/-- Larger sets meet at most `|W| - |V|` more pairs. -/
theorem meetCount_le_add (hn : Even n) (σ : Equiv.Perm (Fin n)) {V W : Finset (Fin n)} (h : V ⊆ W) :
    meetCount W (matchLayer σ) + V.card ≤ meetCount V (matchLayer σ) + W.card := by
  rw [meetCount_eq_card_image hn, meetCount_eq_card_image hn]
  have h1 := card_sdiff_add_card_eq_card h
  have h2 : (W.image fun x => half (σ.symm x)).card ≤
      (V.image fun x => half (σ.symm x)).card + (W \ V).card := by
    conv_lhs => rw [← union_sdiff_of_subset h, image_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  omega

theorem card_le_two_mul_meetCount (hn : Even n) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    V.card ≤ 2 * meetCount V (matchLayer σ) := by
  rw [meetCount_eq_card_image hn]
  refine card_le_mul_card_image V 2 fun j _ => ?_
  by_contra hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 hcon)
  have h1 : ∀ {x y : Fin n}, x ≠ y → (σ.symm x).val ≠ (σ.symm y).val := fun hxy h => hxy (σ.symm.injective (Fin.ext h))
  have h2 := h1 hab
  have h3 := h1 hac
  have h4 := h1 hbc
  have ha' := (mem_filter.1 ha).2
  have hb' := (mem_filter.1 hb).2
  have hc' := (mem_filter.1 hc).2
  unfold half at ha' hb' hc'
  omega

/-- The number of sites of `V` minus the number of pairs that meet `V`, in the mean. -/
theorem permAvg_card_sub_meetCount_le (hn : Even n) (h2 : 2 ≤ n) (V : Finset (Fin n)) :
    permAvg n (fun σ => (V.card : ℝ) - meetCount V (matchLayer σ)) ≤ 2 * (V.card : ℝ) ^ 2 / n := by
  classical
  have hpt : ∀ σ : Equiv.Perm (Fin n), (V.card : ℝ) - meetCount V (matchLayer σ) ≤
      ∑ x ∈ V, ∑ y ∈ V.erase x, if half (σ.symm x) = half (σ.symm y) then (1 : ℝ) else 0 := by
    intro σ
    rw [meetCount_eq_card_image hn]
    set f : Fin n → ℕ := fun x => half (σ.symm x)
    have h1 : #{x ∈ V | ∀ y ∈ V.erase x, f x ≠ f y} ≤ (V.image f).card := by
      rw [← card_image_of_injOn (f := f)]
      · exact card_le_card (image_subset_image (filter_subset _ _))
      · intro a ha b hb hab
        by_contra hne
        have ha' := (mem_filter.1 (mem_coe.1 ha)).2 b
          (mem_erase.2 ⟨fun h => hne h.symm, (mem_filter.1 (mem_coe.1 hb)).1⟩)
        exact ha' hab
    have h3 : (#{x ∈ V | ¬∀ y ∈ V.erase x, f x ≠ f y} : ℝ) ≤
        ∑ x ∈ V, ∑ y ∈ V.erase x, if f x = f y then (1 : ℝ) else 0 := by
      rw [← sum_boole]
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · exact sum_nonneg fun y _ => by split_ifs <;> norm_num
      · push Not at h
        obtain ⟨y, hy, hxy⟩ := h
        refine le_trans ?_ (single_le_sum (f := fun y => if f x = f y then (1 : ℝ) else 0)
          (fun y _ => by split_ifs <;> norm_num) hy)
        simp [hxy]
    have h4 := card_filter_add_card_filter_not (s := V) fun x => ∀ y ∈ V.erase x, f x ≠ f y
    have h1' : (#{x ∈ V | ∀ y ∈ V.erase x, f x ≠ f y} : ℝ) ≤ (V.image f).card := by exact_mod_cast h1
    have h4' : (#{x ∈ V | ∀ y ∈ V.erase x, f x ≠ f y} : ℝ) + #{x ∈ V | ¬∀ y ∈ V.erase x, f x ≠ f y} = V.card := by
      exact_mod_cast h4
    linarith only [h1', h3, h4']
  refine (permAvg_mono hpt).trans ?_
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
  simp only [permAvg_sum]
  have h5 : ∀ x ∈ V, ∑ y ∈ V.erase x, permAvg n (fun σ => if half (σ.symm x) = half (σ.symm y) then (1 : ℝ) else 0) ≤
      V.card * (2 / n) := by
    intro x _
    refine (sum_le_card_nsmul _ _ (2 / (n : ℝ)) fun y hy => ?_).trans ?_
    · refine (permAvg_matched_le h2 (mem_erase.1 hy).1).trans ?_
      rw [div_le_div_iff₀ (by linarith only [hn']) (by linarith only [hn'])]
      linarith only [hn']
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast card_le_card (erase_subset x V)
  refine (sum_le_card_nsmul _ _ _ h5).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

/-- The mean of `ψ` of the number of pairs that meet a set, for two nested sets. -/
theorem permAvg_psi_meetCount_le (hn : Even n) (h2 : 2 ≤ n) {V W : Finset (Fin n)} (hV : V.Nonempty) (h : V ⊆ W) :
    permAvg n (fun σ => psi (meetCount V (matchLayer σ)) - psi (meetCount W (matchLayer σ))) ≤
      (1 + 128 / n) * (psi V.card - psi W.card) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- one more site
  have hstep : ∀ (A : Finset (Fin n)) (x : Fin n), A.Nonempty → x ∉ A →
      permAvg n (fun σ => psi (meetCount A (matchLayer σ)) - psi (meetCount (insert x A) (matchLayer σ))) ≤
        (1 + 128 / n) * (psi A.card - psi (A.card + 1)) := by
    intro A x hA hx
    have hv : 1 ≤ A.card := card_pos.2 hA
    have hv' : (1 : ℝ) ≤ A.card := by exact_mod_cast hv
    have hc : (insert x A).card = A.card + 1 := card_insert_of_notMem hx
    have hsub : A ⊆ insert x A := subset_insert x A
    have hpt : ∀ σ : Equiv.Perm (Fin n),
        psi (meetCount A (matchLayer σ)) - psi (meetCount (insert x A) (matchLayer σ)) ≤
          (1 / (meetCount A (matchLayer σ) : ℝ) - 1 / (meetCount (insert x A) (matchLayer σ) : ℝ)) +
            (psiExtra A.card + 64 / (A.card : ℝ) ^ 4 * ((A.card : ℝ) - meetCount A (matchLayer σ))) := by
      intro σ
      have h1 := meetCount_pos hn σ hA
      have h3 := meetCount_mono hn σ hsub
      have h4 := meetCount_le_add hn σ hsub
      have h5 := psiExtra_sub_le h1 (meetCount_le hn σ A) (card_le_two_mul_meetCount hn σ A)
      have h6 := psiExtra_nonneg h1
      rw [hc] at h4
      obtain h7 | h7 : meetCount (insert x A) (matchLayer σ) = meetCount A (matchLayer σ) ∨
          meetCount (insert x A) (matchLayer σ) = meetCount A (matchLayer σ) + 1 := by omega
      · rw [h7]
        linarith only [h5, h6]
      · rw [h7]
        have h8 : psi (meetCount A (matchLayer σ)) - psi (meetCount A (matchLayer σ) + 1) =
          (1 / (meetCount A (matchLayer σ) : ℝ) - 1 / ((meetCount A (matchLayer σ) : ℝ) + 1)) +
            psiExtra (meetCount A (matchLayer σ)) := by
          unfold psiExtra
          ring
        rw [h8]
        push_cast
        linarith only [h5]
    refine (permAvg_mono hpt).trans ?_
    rw [permAvg_add, permAvg_sub, permAvg_inv_meetCount hn hA, permAvg_inv_meetCount hn (hA.mono hsub), permAvg_add,
      permAvg_const, permAvg_const_mul]
    have h1 := invOcc_sub_le hv (card_le_card hsub) (m := n / 2) (by
      rw [Nat.two_mul_div_two_of_even hn]
      simpa using card_le_univ (insert x A))
    have h3 := mul_le_mul_of_nonneg_left (permAvg_card_sub_meetCount_le hn h2 A)
      (show (0 : ℝ) ≤ 64 / (A.card : ℝ) ^ 4 by positivity)
    have h4 : 1 / (A.card : ℝ) ^ 2 ≤ psi A.card - psi (A.card + 1) := by
      rw [psi_sub_eq hv (by omega)]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith only [hv']) (by linarith only [hv']))]
      nlinarith only [hv']
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 128 / n by positivity)
    have h6 : 64 / (A.card : ℝ) ^ 4 * (2 * (A.card : ℝ) ^ 2 / n) = 128 / n * (1 / (A.card : ℝ) ^ 2) := by
      field_simp
      ring
    rw [hc] at h1 ⊢
    push_cast at h1
    unfold psiExtra
    linarith only [h1, h3, h5, h6]
  -- add the sites one by one
  have hall : ∀ D : Finset (Fin n),
      permAvg n (fun σ => psi (meetCount V (matchLayer σ)) - psi (meetCount (V ∪ D) (matchLayer σ))) ≤
        (1 + 128 / n) * (psi V.card - psi (V ∪ D).card) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp [permAvg]
    | insert x D _ ih =>
      rw [union_insert]
      by_cases hx : x ∈ V ∪ D
      · rw [insert_eq_of_mem hx]
        exact ih
      · have h1 := hstep (V ∪ D) x (hV.mono subset_union_left) hx
        rw [← card_insert_of_notMem hx] at h1
        rw [permAvg_sub] at h1 ih ⊢
        linarith only [h1, ih]
  have := hall W
  rwa [union_eq_right.2 h] at this

/-! ## The layer as an operator -/

/-- The mean of `F` after one layer of gates on a uniformly random perfect matching. -/
def layerOp (q : ℕ) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) : ℝ :=
  permAvg n fun σ => suppEx q (matchLayer σ) fun φ => F (φ V)

/-- `T` layers. -/
theorem matchAvg_suppEx_eq_iterate (q T : ℕ) (F : Finset (Fin n) → ℝ) (V : Finset (Fin n)) :
    matchAvg n T (fun l => suppEx q l fun φ => F (φ V)) = (layerOp q)^[T] F V := by
  induction T generalizing V with
  | zero =>
    rw [matchAvg_zero, suppEx_nil]
    rfl
  | succ T ih =>
    rw [matchAvg_succ_right, Function.iterate_succ_apply', layerOp]
    simp only [← ih, suppEx_append, Function.comp_apply]
    simp only [permAvg, suppEx, markEx, matchAvg_const_mul, matchAvg_sum]

theorem abs_permAvg_le (f : Equiv.Perm (Fin n) → ℝ) : |permAvg n f| ≤ permAvg n fun σ => |f σ| := by
  unfold permAvg
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem abs_suppEx_le (hq : 1 ≤ q) (S : List (Edge n)) (F : (Finset (Fin n) → Finset (Fin n)) → ℝ) :
    |suppEx q S F| ≤ suppEx q S fun φ => |F φ| := by
  refine abs_le.2 ⟨?_, markEx_mono hq fun m => le_abs_self _⟩
  have h := suppEx_const_mul q S (-1) fun φ => |F φ|
  have h1 : suppEx q S (fun φ => -1 * |F φ|) ≤ suppEx q S F :=
    markEx_mono hq fun m => by linarith only [neg_abs_le (F (suppMap S.get m))]
  linarith only [h, h1]

theorem layerOp_sub (F : Finset (Fin n) → ℝ) (V W : Finset (Fin n)) :
    layerOp q F V - layerOp q F W = permAvg n fun σ => suppEx q (matchLayer σ) fun φ => F (φ V) - F (φ W) := by
  simp only [suppEx_sub, permAvg_sub]
  rfl

theorem abs_layerOp_sub_le (hq : 1 ≤ q) (F : Finset (Fin n) → ℝ) (V W : Finset (Fin n)) :
    |layerOp q F V - layerOp q F W| ≤
      permAvg n fun σ => suppEx q (matchLayer σ) fun φ => |F (φ V) - F (φ W)| := by
  rw [layerOp_sub]
  exact (abs_permAvg_le _).trans (permAvg_mono fun σ => abs_suppEx_le hq _ _)

/-- The size after a layer. -/
theorem suppEx_matchLayer_card (hn : Even n) (q : ℕ) (σ : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (h : ℕ → ℝ) :
    suppEx q (matchLayer σ) (fun φ => h (φ V).card) = sizeEx (oneSiteProb q) (meetCount V (matchLayer σ)) h := by
  have := suppEx_card q (matchLayer σ) (matchLayer_pairwise σ) V h
  rw [freeSites_matchLayer hn, card_empty] at this
  exact this

theorem oneSiteProb_le (hq : 2 ≤ q) : oneSiteProb q ≤ 2 / 5 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold oneSiteProb
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hq']

/-- The factor of one layer, `(1 + 128/n)/(2 - u)`. -/
def layerRate (n q : ℕ) : ℝ := (1 + 128 / n) / (2 - oneSiteProb q)

theorem layerRate_pos (hq : 2 ≤ q) : 0 < layerRate n q :=
  div_pos (by positivity) (by linarith only [oneSiteProb_le hq])

/-- `F` changes by at most `L` times the change of `ψ` when the set grows. -/
def PsiLip (L : ℝ) (F : Finset (Fin n) → ℝ) : Prop :=
  ∀ V W : Finset (Fin n), V.Nonempty → V ⊆ W → |F V - F W| ≤ L * (psi V.card - psi W.card)

/-- The mean of `ψ` after a layer, for two nested sets. -/
theorem permAvg_suppEx_psi_sub_le (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {V W : Finset (Fin n)} (hV : V.Nonempty)
    (h : V ⊆ W) : permAvg n (fun σ => suppEx q (matchLayer σ) fun φ => psi (φ V).card - psi (φ W).card) ≤
      layerRate n q * (psi V.card - psi W.card) := by
  have hu := oneSiteProb_le hq
  have hm : 0 < 2 - oneSiteProb q := by linarith only [hu]
  have hpt : ∀ σ : Equiv.Perm (Fin n), suppEx q (matchLayer σ) (fun φ => psi (φ V).card - psi (φ W).card) ≤
      1 / (2 - oneSiteProb q) * (psi (meetCount V (matchLayer σ)) - psi (meetCount W (matchLayer σ))) := by
    intro σ
    rw [suppEx_sub, suppEx_matchLayer_card hn, suppEx_matchLayer_card hn]
    exact sizeEx_psi_sub_le (oneSiteProb_pos q) hu (meetCount_pos hn σ hV) (meetCount_mono hn σ h)
  refine (permAvg_mono hpt).trans ?_
  rw [permAvg_const_mul]
  refine (mul_le_mul_of_nonneg_left (permAvg_psi_meetCount_le hn h2 hV h) (one_div_pos.2 hm).le).trans_eq ?_
  unfold layerRate
  ring

/-- **One layer.** -/
theorem PsiLip.layerOp (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L) {F : Finset (Fin n) → ℝ}
    (hF : PsiLip L F) : PsiLip (layerRate n q * L) (layerOp q F) := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  intro V W hV h
  refine (abs_layerOp_sub_le hq1 F V W).trans ?_
  refine (permAvg_mono fun σ => suppEx_mono_nested hq1 (matchLayer σ)
    (G := fun φ => L * (psi (φ V).card - psi (φ W).card)) fun φ hmono hne => hF _ _ (hne V hV) (hmono h)).trans ?_
  simp only [suppEx_const_mul, permAvg_const_mul]
  refine (mul_le_mul_of_nonneg_left (permAvg_suppEx_psi_sub_le hq hn h2 hV h) hL).trans_eq ?_
  ring

theorem PsiLip.iterate (hq : 2 ≤ q) (hn : Even n) (h2 : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L) {F : Finset (Fin n) → ℝ}
    (hF : PsiLip L F) (T : ℕ) : PsiLip (layerRate n q ^ T * L) ((StrongDesign.layerOp q)^[T] F) := by
  induction T with
  | zero => simpa using hF
  | succ T ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact ih.layerOp hq hn h2 (mul_nonneg (pow_nonneg (layerRate_pos hq).le T) hL)

/-- Every function with values in `[0, 1]`. -/
theorem psiLip_of_mem_unit {F : Finset (Fin n) → ℝ} (hF : ∀ A, 0 ≤ F A ∧ F A ≤ 1) : PsiLip ((n : ℝ) ^ 2) F := by
  intro V W hV h
  rcases h.eq_or_ssubset with rfl | hlt
  · simp
  have h1 : 1 ≤ V.card := card_pos.2 hV
  have h2 : V.card + 1 ≤ W.card := card_lt_card hlt
  have h3 : W.card ≤ n := by simpa using card_le_univ W
  have h1' : (1 : ℝ) ≤ V.card := by exact_mod_cast h1
  have h2' : (V.card : ℝ) + 1 ≤ W.card := by exact_mod_cast h2
  have h3' : (W.card : ℝ) ≤ n := by exact_mod_cast h3
  have h4 : |F V - F W| ≤ 1 :=
    abs_le.2 ⟨by linarith only [(hF V).1, (hF W).2], by linarith only [(hF V).2, (hF W).1]⟩
  refine h4.trans ?_
  have h5 := sub_div_le_psi_sub h1 (by omega : V.card ≤ W.card)
  have h6 : 1 ≤ (n : ℝ) ^ 2 * (((W.card : ℝ) - V.card) / (V.card * W.card)) := by
    rw [mul_div_assoc', le_div_iff₀ (by nlinarith only [h1', h2'])]
    have h7 : (V.card : ℝ) * W.card ≤ n ^ 2 * 1 := by nlinarith only [h1', h2', h3']
    have h8 : (n : ℝ) ^ 2 * 1 ≤ n ^ 2 * ((W.card : ℝ) - V.card) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2']) (sq_nonneg _)
    linarith only [h7, h8]
  exact h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))

theorem oneSiteProb_mul_ge (hq : 2 ≤ q) : 8 / (9 * (q : ℝ) ^ 2) ≤ oneSiteProb q * (1 - oneSiteProb q) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h4 : 4 ≤ (q : ℝ) ^ 2 := by nlinarith only [hq']
  have e : oneSiteProb q * (1 - oneSiteProb q) = 2 * ((q : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 + 1) ^ 2 := by
    unfold oneSiteProb
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h4]

/-- **Smoothing.** After one layer a bounded function of the size of the support varies slowly. -/
theorem psiLip_layerOp_card (hq : 2 ≤ q) (hn : Even n) {h : ℕ → ℝ} (hh : ∀ w, |h w| ≤ 1) :
    PsiLip (3 * q * (n * √n)) (layerOp q fun A : Finset (Fin n) => h A.card) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  intro V W hV hVW
  have hv : 1 ≤ V.card := card_pos.2 hV
  have hvw : V.card ≤ W.card := card_le_card hVW
  have hwn : W.card ≤ n := by simpa using card_le_univ W
  have hv' : (1 : ℝ) ≤ V.card := by exact_mod_cast hv
  have hvw' : (V.card : ℝ) ≤ W.card := by exact_mod_cast hvw
  have hwn' : (W.card : ℝ) ≤ n := by exact_mod_cast hwn
  have hsv : 0 < √(V.card : ℝ) := Real.sqrt_pos.2 (by linarith only [hv'])
  have hssv := Real.mul_self_sqrt (show (0 : ℝ) ≤ V.card by linarith only [hv'])
  have hsn : √(V.card : ℝ) ≤ √n := Real.sqrt_le_sqrt (hvw'.trans hwn')
  have hpt : ∀ σ : Equiv.Perm (Fin n), |suppEx q (matchLayer σ) (fun φ => h (φ V).card) -
      suppEx q (matchLayer σ) (fun φ => h (φ W).card)| ≤ ((W.card : ℝ) - V.card) * (3 * q / √(V.card : ℝ)) := by
    intro σ
    rw [suppEx_matchLayer_card hn, suppEx_matchLayer_card hn]
    have h1 := abs_sizeEx_sub_le (oneSiteProb_pos q) (by linarith only [oneSiteProb_le hq])
      (meetCount_mono hn σ hVW) hh
    have h2 : (meetCount W (matchLayer σ) : ℝ) + V.card ≤ meetCount V (matchLayer σ) + W.card := by
      exact_mod_cast meetCount_le_add hn σ hVW
    have h3 : (V.card : ℝ) ≤ 2 * meetCount V (matchLayer σ) := by
      exact_mod_cast card_le_two_mul_meetCount hn σ V
    refine h1.trans (mul_le_mul (by linarith only [h2]) ?_ (by positivity) (by linarith only [hvw']))
    have h4 : 2 * √(V.card : ℝ) / (3 * q) ≤
        √(((meetCount V (matchLayer σ) : ℝ) + 1) * (oneSiteProb q * (1 - oneSiteProb q))) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h5 : (2 * √(V.card : ℝ) / (3 * q)) ^ 2 = V.card / 2 * (8 / (9 * (q : ℝ) ^ 2)) := by
        rw [div_pow, mul_pow, sq (√(V.card : ℝ)), hssv]
        field_simp
        ring
      rw [h5]
      exact mul_le_mul (by linarith only [h3]) (oneSiteProb_mul_ge hq) (by positivity) (by positivity)
    refine (div_le_div_of_nonneg_left zero_le_two (by positivity) h4).trans_eq ?_
    field_simp
  have h6 : |layerOp q (fun A : Finset (Fin n) => h A.card) V - layerOp q (fun A : Finset (Fin n) => h A.card) W| ≤
      ((W.card : ℝ) - V.card) * (3 * q / √(V.card : ℝ)) := by
    unfold layerOp
    rw [← permAvg_sub]
    exact (abs_permAvg_le _).trans ((permAvg_mono hpt).trans_eq (permAvg_const _))
  refine h6.trans ?_
  have h7 := mul_le_mul_of_nonneg_left (sub_div_le_psi_sub hv hvw) (show 0 ≤ 3 * (q : ℝ) * (n * √n) by positivity)
  refine le_trans ?_ h7
  have h8 : (W.card : ℝ) * √(V.card : ℝ) ≤ n * √n := mul_le_mul hwn' hsn hsv.le (by positivity)
  have hw0 : (0 : ℝ) < W.card := by linarith only [hv', hvw']
  have h9 : ((W.card : ℝ) - V.card) * (3 * q / √(V.card : ℝ)) =
      3 * q * (W.card * √(V.card : ℝ)) * (((W.card : ℝ) - V.card) / (V.card * W.card)) := by
    have h10 : ∀ s v w Q : ℝ, s * s = v → s ≠ 0 → w ≠ 0 →
        (w - v) * (3 * Q / s) = 3 * Q * (w * s) * ((w - v) / (v * w)) := by
      rintro s v w Q rfl hs hw
      field_simp
    exact h10 _ _ _ _ hssv hsv.ne' hw0.ne'
  rw [h9]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 (by positivity)) ?_
  exact div_nonneg (by linarith only [hvw']) (by positivity)

end StrongDesign

end
