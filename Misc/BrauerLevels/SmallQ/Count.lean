import Mathlib
import Misc.BrauerLevels.SmallQ.Site

/-!
# Proposition site (c): the counting input (note §5, L347, L361–364)

Proofs for `Misc/BrauerLevels/SmallQ/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.

Main results:

* `siteDimLtF3 : SiteDimLtF3` (`d_{t+1} < (t+1) d_t` under the (F3)+Schensted hypothesis);
* `avoidCountLt : AvoidCountLt` (the fibre argument, L363–364): deleting the largest letter from the
  one-line word, `σ ↦ (σ⁻¹(t), σ with t deleted)`, injects the `(q+1)`-avoiding permutations of `S_{t+1}`
  into `[t+1] × {(q+1)-avoiding permutations of S_t}`, and misses `(0, w₀)` with
  `w₀ = (q, q-1, …, 1, q+1, …, t)` (written 0-based: `SmallQ.revPerm`);
* `siteNoAdaptedF3 : SiteNoAdaptedF3`: by `siteDimLtF3`,
  `siteNoAdapted` applies;
* `catalanIneq : CatalanIneq`: `Cat_{n+1} < (n+1) Cat_n ↔ n (n-1) > 0`, from
  `(n+2) Cat_{n+1} = 2 (2n+1) Cat_n`.
-/

open Equiv

noncomputable section

namespace BrauerLevels

namespace SmallQ

variable {t : ℕ}

theorem perm_inv_apply {α : Type*} (σ : Perm α) (x : α) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem perm_apply_inv {α : Type*} (σ : Perm α) (x : α) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

/-! ### Deleting the largest letter -/

theorem ne_last_of_succAbove (σ : Perm (Fin (t + 1))) (i : Fin t) :
    σ ((σ⁻¹ (Fin.last t)).succAbove i) ≠ Fin.last t := by
  intro h
  have := congrArg (⇑σ⁻¹) h
  rw [perm_inv_apply] at this
  exact Fin.succAbove_ne _ i this

/-- The one-line word of `σ` with the letter `t` (the value `Fin.last t`) deleted. -/
def dropMax (σ : Perm (Fin (t + 1))) : Perm (Fin t) :=
  Equiv.ofBijective (fun i => (σ ((σ⁻¹ (Fin.last t)).succAbove i)).castPred (ne_last_of_succAbove σ i))
    (Finite.injective_iff_bijective.1 fun i j h => by
      have := congrArg Fin.castSucc h
      simp only [Fin.castSucc_castPred] at this
      exact Fin.succAbove_right_injective (σ.injective this))

theorem castSucc_dropMax (σ : Perm (Fin (t + 1))) (i : Fin t) :
    Fin.castSucc (dropMax σ i) = σ ((σ⁻¹ (Fin.last t)).succAbove i) := by
  simp [dropMax]

theorem dropMax_injective :
    Function.Injective fun σ : Perm (Fin (t + 1)) => (σ⁻¹ (Fin.last t), dropMax σ) := by
  intro σ τ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hp, hd⟩ := h
  ext1 x
  rcases eq_or_ne x (σ⁻¹ (Fin.last t)) with rfl | hx
  · rw [perm_apply_inv, hp, perm_apply_inv]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    rw [← castSucc_dropMax, hd, castSucc_dropMax, hp]

theorem not_hasDecSubseq_dropMax {σ : Perm (Fin (t + 1))} {k : ℕ} (h : ¬ HasDecSubseq σ k) :
    ¬ HasDecSubseq (dropMax σ) k := by
  rintro ⟨f, hf, hanti⟩
  refine h ⟨(σ⁻¹ (Fin.last t)).succAbove ∘ f, (Fin.strictMono_succAbove _).comp hf, ?_⟩
  have : σ ∘ ((σ⁻¹ (Fin.last t)).succAbove ∘ f) = Fin.castSucc ∘ (dropMax σ ∘ f) := by
    funext k; simp [castSucc_dropMax]
  rw [this]
  exact Fin.strictMono_castSucc.comp_strictAnti hanti

/-! ### The missed point `(0, w₀)` -/

/-- `w₀`: reverse the first `q` letters (0-based `i ↦ q - 1 - i` for `i < q`), fix the rest. -/
def revFun (q : ℕ) (hq : q ≤ t) (i : Fin t) : Fin t :=
  if h : (i : ℕ) < q then ⟨q - 1 - i, by omega⟩ else i

theorem revFun_involutive (q : ℕ) (hq : q ≤ t) : Function.Involutive (revFun q hq) := by
  intro i
  unfold revFun
  split_ifs with h1 h2 <;> apply Fin.ext <;> simp at * <;> omega

/-- `w₀ = (q, q-1, …, 1, q+1, …, t)` (L364), 0-based. -/
def revPerm (q : ℕ) (hq : q ≤ t) : Perm (Fin t) := (revFun_involutive q hq).toPerm

theorem revPerm_val (q : ℕ) (hq : q ≤ t) (i : Fin t) :
    (revPerm q hq i : ℕ) = if (i : ℕ) < q then q - 1 - i else i := by
  simp only [revPerm, Function.Involutive.coe_toPerm, revFun]
  split_ifs <;> rfl

theorem le_strictMono {n m : ℕ} {f : Fin (n + 1) → Fin m} (hf : StrictMono f) :
    ∀ k (hk : k < n + 1), k ≤ (f ⟨k, hk⟩ : ℕ) := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.2 (by omega))
    rw [Fin.lt_def] at h2
    omega

/-- `w₀` has no decreasing subsequence of length `q + 1`. -/
theorem not_hasDecSubseq_revPerm (q : ℕ) (hq1 : 1 ≤ q) (hq : q ≤ t) :
    ¬ HasDecSubseq (revPerm q hq) (q + 1) := by
  rintro ⟨f, hf, hanti⟩
  have hb := le_strictMono hf q (by omega)
  have hab : f ⟨q - 1, by omega⟩ < f ⟨q, by omega⟩ := hf (Fin.mk_lt_mk.2 (by omega))
  have hdec := hanti (show (⟨q - 1, by omega⟩ : Fin (q + 1)) < ⟨q, by omega⟩ from
    Fin.mk_lt_mk.2 (by omega))
  simp only [Function.comp_apply, Fin.lt_def, revPerm_val] at hdec hab
  split_ifs at hdec <;> omega

/-- A permutation of `S_{t+1}` with `σ 0 = t` and `dropMax σ = w₀` has a decreasing subsequence of length
`q + 1` (`t, q-1, …, 0` in 0-based values). -/
theorem hasDecSubseq_of_dropMax_eq (q : ℕ) (hq : q ≤ t) {σ : Perm (Fin (t + 1))}
    (h0 : σ⁻¹ (Fin.last t) = 0) (hd : dropMax σ = revPerm q hq) : HasDecSubseq σ (q + 1) := by
  have hσ0 : σ 0 = Fin.last t := by rw [← h0, perm_apply_inv]
  have hσs : ∀ i : Fin t, σ i.succ = Fin.castSucc (revPerm q hq i) := fun i => by
    rw [← hd, castSucc_dropMax, h0, Fin.succAbove_zero]
  refine ⟨fun k => ⟨k, by omega⟩, fun a b hab => hab, fun a b hab => ?_⟩
  simp only [Function.comp_apply]
  have hval : ∀ k : Fin (q + 1), (σ ⟨k, by omega⟩ : ℕ) = if (k : ℕ) = 0 then t else q - k := by
    intro k
    split_ifs with hk
    · rw [show (⟨k, by omega⟩ : Fin (t + 1)) = 0 from Fin.ext hk, hσ0]; rfl
    · have : (⟨k, by omega⟩ : Fin (t + 1)) = (⟨k - 1, by omega⟩ : Fin t).succ :=
        Fin.ext (by simp; omega)
      rw [this, hσs, Fin.val_castSucc, revPerm_val]
      simp only [show (k : ℕ) - 1 < q by omega, ↓reduceIte]
      omega
  rw [Fin.lt_def, hval, hval]
  rw [Fin.lt_def] at hab
  split_ifs <;> omega

end SmallQ

open SmallQ

/-- **Prop. site (c)**, the fibre argument (L363–364). -/
theorem avoidCountLt : AvoidCountLt := by
  classical
  intro q t hq1 hq
  let A : (n : ℕ) → Finset (Perm (Fin n)) := fun n => Finset.univ.filter fun σ => ¬ HasDecSubseq σ (q + 1)
  have hA : ∀ n, avoidCount n (q + 1) = (A n).card := fun n => by
    rw [avoidCount, Fintype.card_subtype]
  let Φ : Perm (Fin (t + 1)) → Fin (t + 1) × Perm (Fin t) := fun σ => (σ⁻¹ (Fin.last t), dropMax σ)
  have hsub : (A (t + 1)).image Φ ⊂ (Finset.univ : Finset (Fin (t + 1))) ×ˢ A t := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(0, revPerm q hq), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, not_hasDecSubseq_revPerm q hq1 hq⟩⟩, ?_⟩
      rintro hmem
      obtain ⟨σ, hσ, hΦ⟩ := Finset.mem_image.1 hmem
      simp only [Φ, Prod.mk.injEq] at hΦ
      exact (Finset.mem_filter.1 hσ).2 (hasDecSubseq_of_dropMax_eq q hq hΦ.1 hΦ.2)
    · intro x hx
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        not_hasDecSubseq_dropMax (Finset.mem_filter.1 hσ).2⟩⟩
  have := Finset.card_lt_card hsub
  rw [Finset.card_image_of_injective _ dropMax_injective, Finset.card_product, Finset.card_univ,
    Fintype.card_fin] at this
  rw [hA, hA]
  exact this

/-- **Prop. site (c)** (L347, L361–364): `d_{t+1} < (t+1) d_t`, modulo (F3) and Schensted's theorem
(explicit hypothesis). -/
theorem siteDimLtF3 : SiteDimLtF3 := by
  intro q t hq hqt hF3
  rw [hF3 t (by simp), hF3 (t + 1) (by simp)]
  exact avoidCountLt q t hq (by omega)

/-- **Prop. site (c)** (L347, L361), modulo (F3) and Schensted's theorem (explicit hypothesis). -/
theorem siteNoAdaptedF3 : SiteNoAdaptedF3 :=
  fun q t hq hqt hF3 => siteNoAdapted q t hq (siteDimLtF3 q t (by omega) hqt hF3)

/-- **Prop. site (c)** (L347): `Cat_{n+1} < (n+1) Cat_n ↔ n (n-1) > 0`. -/
theorem catalanIneq : CatalanIneq := by
  intro n
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := Nat.succ_mul_centralBinom_succ n
  have h3 := succ_mul_catalan_eq_centralBinom n
  have hrec : (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
    have : (n + 1) * ((n + 2) * catalan (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalan n) := by
      rw [h1, h2, ← h3]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hpos : 0 < catalan n := by
    have := Nat.centralBinom_pos n
    rw [← h3] at this
    exact Nat.pos_of_mul_pos_left this
  constructor
  · intro h
    by_contra hn
    have hn' : n ≤ 1 := by
      by_contra h'
      exact hn (Nat.mul_pos (by omega) (by omega))
    interval_cases n <;> simp [catalan_one, catalan_two] at h
  · intro hn
    have hn2 : 2 ≤ n := by
      by_contra h'
      interval_cases n <;> simp at hn
    refine Nat.lt_of_mul_lt_mul_left (a := n + 2) ?_
    rw [hrec]
    have : 2 * (2 * n + 1) < (n + 2) * (n + 1) := by nlinarith
    calc 2 * (2 * n + 1) * catalan n < (n + 2) * (n + 1) * catalan n :=
          Nat.mul_lt_mul_of_pos_right this hpos
      _ = (n + 2) * ((n + 1) * catalan n) := by ring

end BrauerLevels
