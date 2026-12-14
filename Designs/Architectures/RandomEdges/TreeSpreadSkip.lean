import RqcLean.Probability.IIDSkip
import RqcLean.Probability.IIDTail

/-!
# Tools for the spread lemma: long class words, joint law of skip blocks, first hitting times

Generic lemmas used by `Architectures/RandomEdges/TreeSpread.lean`.

## Main definitions (namespace `StrongDesign`)

* `spreadTrunc L hL γ`: the class words `γ i` of length `N ≥ L`, cut to their first `L` letters.
* `spreadHit x P K`: the first step `s ≤ K` with `x ∈ P s`, and `K` if there is none.

## Main results

* `sum_trunc_spread`: under independent i.i.d. class words, a function of the first `L` letters of class words of
  length `L + ℓ` has the expectation of the same function of class words of length `L`.
* `rtWord_eq_ilv_spread`: the real-time word of long class words is the interleaving of their truncations.
* `sum_skipBlock_joint_spread`: the joint law of the skip blocks (`Rqc.skipBlock`) selected at stopping rules is
  the product of the i.i.d. laws, for every function of the blocks (not only products).
* `spreadHit_le`, `spreadHit_mem`, `spreadHit_congr` (the first hitting time is determined by
  the path up to it).
-/

open Finset

noncomputable section

namespace StrongDesign

/-! ## Long class words -/

section Trunc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]

/-- Class words cut to their first `L` letters. -/
def spreadTrunc {N : ℕ} (L : ℕ) (hL : L ≤ N) (γ : ∀ i, Fin N → β i) : ∀ i, Fin L → β i :=
  fun i t => γ i (Fin.castLE hL t)

/-- **Truncation.** A function of the first `L` letters of independent i.i.d. class words of length `N ≥ L` has
the expectation of the same function of class words of length `L`. -/
theorem sum_trunc_spread (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1) {L N : ℕ} (hL : L ≤ N)
    (F : (∀ i, Fin L → β i) → ℝ) :
    ∑ γ : (∀ i, Fin N → β i), (∏ i, ∏ t, σ i (γ i t)) * F (spreadTrunc L hL γ) =
      ∑ γ : (∀ i, Fin L → β i), (∏ i, ∏ t, σ i (γ i t)) * F γ := by
  classical
  have hcurry : ∀ (K : ℕ) (G : (∀ i, Fin K → β i) → ℝ),
      ∑ γ : (∀ i, Fin K → β i), (∏ i, ∏ t, σ i (γ i t)) * G γ =
        ∑ γ' : (∀ p : (_ : ι) × Fin K, β p.1), (∏ p, σ p.1 (γ' p)) *
          G ((Equiv.piCurry fun (i : ι) (_ : Fin K) => β i) γ') := by
    intro K G
    rw [← (Equiv.piCurry fun (i : ι) (_ : Fin K) => β i).sum_comp]
    exact sum_congr rfl fun γ' _ =>
      congrArg₂ (· * ·) (Fintype.prod_sigma (fun p : (_ : ι) × Fin K => σ p.1 (γ' p))).symm rfl
  rw [hcurry N, hcurry L]
  let e : (_ : ι) × Fin L → (_ : ι) × Fin N := fun p => ⟨p.1, Fin.castLE hL p.2⟩
  have he : Function.Injective e := by
    rintro ⟨i, s⟩ ⟨i', s'⟩ h
    simp only [e, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h2⟩ := h
    have h3 : s = s' := Fin.castLE_injective hL (eq_of_heq h2)
    rw [h3]
  exact Rqc.sum_prod_comp_injective (β := fun p : (_ : ι) × Fin N => β p.1) (fun p => σ p.1)
    (fun p => hσ p.1) he (fun η => F ((Equiv.piCurry fun (i : ι) (_ : Fin L) => β i) η))

omit [Fintype ι] [∀ i, Fintype (β i)] in
/-- The real-time word of long class words is the interleaving of their truncations. -/
theorem rtWord_eq_ilv_spread {L N : ℕ} (c : Fin L → ι) (hL : L ≤ N)
    (hN : ∀ i, Rqc.classCount c i ≤ N) (γ : ∀ i, Fin N → β i) :
    Rqc.rtWord (N := fun _ => N) c hN γ = Rqc.ilv c (spreadTrunc L hL γ) :=
  rfl

end Trunc

/-! ## Joint law of the skip blocks -/

section Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)] {N : ι → ℕ}

/-- The expectation of the indicator of one word is its weight. -/
theorem wordEx_ite_eq_spread {α : Type*} [Fintype α] [DecidableEq α] (π : α → ℝ) (ℓ : ℕ) (x : Fin ℓ → α) :
    Rqc.wordEx π ℓ (fun b => if b = x then 1 else 0) = Rqc.wordW π x := by
  unfold Rqc.wordEx
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ x]
  simp

/-- **Joint law of the skip blocks.** In the setting of `Rqc.sum_prod_skipBlock` (stopping rules `τ i` of the
real-time word), the blocks have the product law: for every function `G` of all blocks,
`E G(blocks) = ∑ x, (∏ i, wordW (σ i) (x i)) * G x`. -/
theorem sum_skipBlock_joint_spread (σ : ∀ i, β i → ℝ) (hσ : ∀ i, ∑ x, σ i x = 1)
    {L : ℕ} (c : Fin L → ι) (ℓ : ι → ℕ) (hN : ∀ i, Rqc.classCount c i + ℓ i ≤ N i)
    (τ : ι → (∀ i, Fin (N i) → β i) → ℕ)
    (hτ : ∀ i γ γ', (∀ t : Fin L, (t : ℕ) < τ i γ →
      Rqc.rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ t =
        Rqc.rtWord c (fun j => (Nat.le_add_right _ _).trans (hN j)) γ' t) → τ i γ' = τ i γ)
    (G : (∀ i, Fin (ℓ i) → β i) → ℝ) :
    ∑ γ : (∀ i, Fin (N i) → β i), (∏ i, ∏ t, σ i (γ i t)) *
        G (fun i => Rqc.skipBlock c hN i (τ i γ) (γ i)) =
      ∑ x : (∀ i, Fin (ℓ i) → β i), (∏ i, Rqc.wordW (σ i) (x i)) * G x := by
  classical
  have hexp : ∀ b : (∀ i, Fin (ℓ i) → β i),
      G b = ∑ x : (∀ i, Fin (ℓ i) → β i), G x * ∏ i, (if b i = x i then (1 : ℝ) else 0) := by
    intro b
    have hp : ∀ x : (∀ i, Fin (ℓ i) → β i),
        (∏ i, (if b i = x i then (1 : ℝ) else 0)) = if b = x then 1 else 0 := by
      intro x
      rw [prod_boole]
      congr 1
      exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => h ▸ rfl⟩
    simp only [hp, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq univ b]
    simp
  calc _ = ∑ γ : (∀ i, Fin (N i) → β i), ∑ x : (∀ i, Fin (ℓ i) → β i),
        G x * ((∏ i, ∏ t, σ i (γ i t)) *
          ∏ i, (fun b => if b = x i then (1 : ℝ) else 0) (Rqc.skipBlock c hN i (τ i γ) (γ i))) := by
        refine sum_congr rfl fun γ _ => ?_
        rw [hexp (fun i => Rqc.skipBlock c hN i (τ i γ) (γ i)), mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ x : (∀ i, Fin (ℓ i) → β i), G x * ∏ i,
        Rqc.wordEx (σ i) (ℓ i) (fun b => if b = x i then (1 : ℝ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum]
        congr 1
        exact Rqc.sum_prod_skipBlock σ hσ c ℓ hN τ hτ (fun i b => if b = x i then (1 : ℝ) else 0)
    _ = _ := by
        refine sum_congr rfl fun x _ => ?_
        simp only [wordEx_ite_eq_spread]
        ring

end Joint

/-! ## First hitting times -/

section Hit

variable {n : ℕ}

/-- The first step `s ≤ K` with `x ∈ P s`; `K` if there is none. -/
def spreadHit (x : Fin n) (P : ℕ → Finset (Fin n)) (K : ℕ) : ℕ :=
  Nat.find (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ x ∈ P s)

theorem spreadHit_le (x : Fin n) (P : ℕ → Finset (Fin n)) (K : ℕ) : spreadHit x P K ≤ K :=
  Nat.find_min' _ (Or.inl rfl)

theorem spreadHit_mem {x : Fin n} {P : ℕ → Finset (Fin n)} {K : ℕ} (h : ∃ s ≤ K, x ∈ P s) :
    x ∈ P (spreadHit x P K) := by
  obtain ⟨s, hsK, hs⟩ := h
  have hspec := Nat.find_spec (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ x ∈ P s)
  have hmin : spreadHit x P K ≤ s := Nat.find_min' _ (Or.inr hs)
  rcases hspec with h1 | h1
  · have h2 : spreadHit x P K = K := h1
    have h3 : s = K := by omega
    rw [h2, ← h3]
    exact hs
  · exact h1

/-- **Stopping property.** The first hitting time is determined by the path up to it. -/
theorem spreadHit_congr {x : Fin n} {P P' : ℕ → Finset (Fin n)} {K : ℕ}
    (h : ∀ s ≤ spreadHit x P K, P' s = P s) : spreadHit x P' K = spreadHit x P K := by
  have hτ : spreadHit x P K = Nat.find (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ x ∈ P s) := rfl
  show Nat.find (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ x ∈ P' s) = spreadHit x P K
  rw [Nat.find_eq_iff]
  refine ⟨?_, fun m hm => ?_⟩
  · rw [h _ le_rfl, hτ]
    exact Nat.find_spec (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ x ∈ P s)
  · rw [h m hm.le]
    rw [hτ] at hm
    exact Nat.find_min (⟨K, Or.inl rfl⟩ : ∃ s, s = K ∨ x ∈ P s) hm

end Hit

end StrongDesign
