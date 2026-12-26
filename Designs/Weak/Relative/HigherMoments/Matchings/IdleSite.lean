import Designs.Strong.Relative.MatchingNorm
import Designs.Weak.Relative.HigherMoments.Matchings.Step
import Designs.Weak.Relative.HigherMoments.RandomEdges.UntouchedSites

/-!
# Random matchings: the site that is idle in a layer

If `n` is odd, one site is idle in each layer, so the averaged channel of the layers does not
contain the twirls of all single sites. The idle site is the last one in the random order, hence
uniformly random. A site is idle in all of the last `m` layers with probability `n ^ (-m)`, and
leaving out its twirl costs at most a factor `q ^ (2 k)` in the squared norm.

## Main results

* `untouchedBy F l`: the sites of `F` that no gate of `l` touches.
* `eq_last_of_mem_untouchedBy`: a site that a matching layer does not touch is the last one in its
  order.
* **`hsN_matchOut_succ_le`**: after `m + 1` layers the squared norm of a PSD matrix `V` is at most
  `1 + q ^ (2 k) / n ^ m` times that of `V` after the twirls of all single sites. This holds for
  every `n ≥ 1`.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Sites that a gate list does not touch -/

/-- The sites of `F` that no gate of the list touches. -/
def untouchedBy (F : Finset (Fin n)) : List (Edge n) → Finset (Fin n)
  | [] => F
  | e :: l => ((untouchedBy F l).erase e.1.1).erase e.1.2

theorem mem_untouchedBy {F : Finset (Fin n)} {x : Fin n} {l : List (Edge n)}
    (hx : x ∈ untouchedBy F l) :
    x ∈ F ∧ ∀ e ∈ l, x ≠ e.1.1 ∧ x ≠ e.1.2 := by
  induction l with
  | nil => exact ⟨hx, fun e he => by simp at he⟩
  | cons e l ih =>
    have hx' : x ∈ ((untouchedBy F l).erase e.1.1).erase e.1.2 := hx
    obtain ⟨h2, h3⟩ := mem_erase.1 hx'
    obtain ⟨h1, h0⟩ := mem_erase.1 h3
    obtain ⟨hF, hl⟩ := ih h0
    refine ⟨hF, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with h | h
    · rw [h]
      exact ⟨h1, h2⟩
    · exact hl f h

theorem untouchedBy_empty (l : List (Edge n)) : untouchedBy (∅ : Finset (Fin n)) l = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    have h := (mem_untouchedBy hx).1
    simp at h

/-- **A site that a matching layer does not touch** is the last one in the order of the layer. -/
theorem eq_last_of_mem_untouchedBy (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) {F : Finset (Fin n)}
    {x : Fin n}
    (hx : x ∈ untouchedBy F (matchLayer σ)) : x = σ ⟨n - 1, by omega⟩ := by
  by_contra hne
  have hi : (σ.symm x).val < n := (σ.symm x).isLt
  have hval : (σ.symm x).val ≠ n - 1 := fun h => hne ((Equiv.symm_apply_eq σ).1 (Fin.ext h))
  have hj : (σ.symm x).val / 2 < n / 2 := by omega
  obtain ⟨h1, h2⟩ := (mem_untouchedBy hx).2 _ (matchGate_mem_matchLayer σ ⟨(σ.symm x).val / 2, hj⟩)
  rcases Nat.mod_two_eq_zero_or_one (σ.symm x).val with h | h
  · have e : σ.symm x = ⟨2 * ((σ.symm x).val / 2), by omega⟩ := Fin.ext (by
      show (σ.symm x).val = 2 * ((σ.symm x).val / 2)
      omega)
    have e' := (Equiv.symm_apply_eq σ).1 e
    exact h1 e'
  · have e : σ.symm x = ⟨2 * ((σ.symm x).val / 2) + 1, by omega⟩ := Fin.ext (by
      show (σ.symm x).val = 2 * ((σ.symm x).val / 2) + 1
      omega)
    have e' := (Equiv.symm_apply_eq σ).1 e
    exact h2 e'

/-- The average over the order of a layer of a quantity that is larger by `B` if the site `x` is at
the position `i`. -/
theorem sum_perm_add_ite_mul (i x : Fin n) (A B : ℝ) :
    ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) * (A + (if σ i = x then (1 : ℝ) else 0) * B) =
        A + B / n := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h1 := Rqc.sum_perm_apply_eq i x
  have h2 : ∑ σ : Equiv.Perm (Fin n), (A + (if σ i = x then (1 : ℝ) else 0) * B) =
      n.factorial * A + (∑ σ : Equiv.Perm (Fin n), (if σ i = x then (1 : ℝ) else 0)) * B := by
    rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
  rw [← mul_sum, h2]
  generalize (∑ σ : Equiv.Perm (Fin n), (if σ i = x then (1 : ℝ) else 0)) = S at h1 ⊢
  have h3 : S / (n.factorial : ℝ) = 1 / n :=
    (div_eq_div_iff hfac.ne' hn0.ne').2 (by linarith only [h1])
  calc 1 / (n.factorial : ℝ) * (n.factorial * A + S * B) =
        (n.factorial : ℝ) / n.factorial * A + S / n.factorial * B := by ring
    _ = A + B / n := by
        rw [div_self hfac.ne', h3]
        ring

/-! ## The twirls of the single sites -/

section Op

variable (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The twirls of all sites outside `F` after a gate list: only the sites of `F` that no gate
touches matter. -/
theorem hsN_partCE_offP_chanList_le (F : Finset (Fin n)) (l : List (Edge n))
    (X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ) :
    hsN (partCE t α (offP F) (chanList t 0 α l X)) ≤
        hsN (partCE t α (offP (untouchedBy F l)) X) := by
  induction l generalizing X with
  | nil => exact le_rfl
  | cons e l ih =>
    rw [chanList_cons]
    exact (ih _).trans (hsN_partCE_offP_gateCE_le t α (untouchedBy F l) e X)

/-- Random matching layers do not increase the squared norm after the twirls of all single sites. -/
theorem hsN_partCE_offP_empty_matchOut_le (V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ)
    (m : ℕ) :
    hsN (partCE t α (offP (∅ : Finset (Fin n))) (matchOut t 0 α n m V)) ≤
      hsN (partCE t α (offP (∅ : Finset (Fin n))) V) := by
  induction m with
  | zero => exact le_of_eq (by rw [matchOut_zero])
  | succ m ih =>
    rw [matchOut_succ]
    calc _ ≤ (matchingBlock n).mean fun S =>
            hsN (partCE t α (offP (∅ : Finset (Fin n)))
                (chanList t 0 α S (matchOut t 0 α n m V))) :=
          hsN_map_layerAvg_le t α (partCE t α (offP (∅ : Finset (Fin n)))) _
      _ ≤ (matchingBlock n).mean fun _ => hsN (partCE t α (offP (∅ : Finset (Fin n))) V) :=
          (matchingBlock n).mean_mono fun S => by
            have h := hsN_partCE_offP_chanList_le t α ∅ S (matchOut t 0 α n m V)
            rw [untouchedBy_empty] at h
            exact h.trans ih
      _ = _ := (matchingBlock n).mean_const _

/-- **One site without a twirl.** After `m` layers, leaving out the twirl of one site costs a factor
of at most `1 + q ^ (2 k) / n ^ m`: the twirl is missing only if the site was idle in all `m`
layers. -/
theorem hsN_partCE_offP_singleton_matchOut_le {k : ℕ} (hq : 1 ≤ q) (ht : t ≤ k) (hn : 1 ≤ n)
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hV : V.PosSemidef) (x : Fin n) (m : ℕ) :
    hsN (partCE t α (offP {x}) (matchOut t 0 α n m V)) ≤
      (1 + (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m) * hsN (partCE t α (offP (∅ : Finset (Fin n))) V) := by
  have hJ0 := hsN_nonneg (partCE t α (offP (∅ : Finset (Fin n))) V)
  induction m with
  | zero =>
    have h := hsN_partCE_offP_le t α hq ht hV {x}
    rw [card_singleton, pow_one, ← offP_empty] at h
    rw [matchOut_zero, pow_zero, div_one]
    linarith only [h, hJ0]
  | succ m ih =>
    have h0 := hsN_partCE_offP_empty_matchOut_le t α V m
    have hR : 0 ≤ (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m := by positivity
    have hlayer : ∀ σ : Equiv.Perm (Fin n),
        hsN (partCE t α (offP {x}) (chanList t 0 α (matchLayer σ) (matchOut t 0 α n m V))) ≤
          hsN (partCE t α (offP (∅ : Finset (Fin n))) V) +
              (if σ ⟨n - 1, by omega⟩ = x then (1 : ℝ) else 0) *
            ((q : ℝ) ^ (2 * k) / (n : ℝ) ^ m * hsN (partCE t α (offP (∅ : Finset (Fin n))) V)) := by
      intro σ
      refine (hsN_partCE_offP_chanList_le t α {x} (matchLayer σ) _).trans ?_
      have hsub : untouchedBy {x} (matchLayer σ) ⊆ {x} := fun y hy => (mem_untouchedBy hy).1
      rcases Finset.subset_singleton_iff.1 hsub with h | h
      · rw [h]
        refine h0.trans (le_add_of_nonneg_right (mul_nonneg ?_ (mul_nonneg hR hJ0)))
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · have hx : x ∈ untouchedBy {x} (matchLayer σ) := by
          rw [h]
          exact mem_singleton_self x
        have hlast := (eq_last_of_mem_untouchedBy hn σ hx).symm
        rw [h, ite_eq_left hlast, one_mul]
        exact ih.trans_eq (by ring)
    rw [matchOut_succ]
    refine (hsN_map_layerAvg_le t α (partCE t α (offP {x})) _).trans ?_
    have hs : ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) *
        hsN (partCE t α (offP {x}) (chanList t 0 α (matchLayer σ) (matchOut t 0 α n m V))) ≤
        ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) *
          (hsN (partCE t α (offP (∅ : Finset (Fin n))) V) +
              (if σ ⟨n - 1, by omega⟩ = x then (1 : ℝ) else 0) *
            ((q : ℝ) ^ (2 * k) / (n : ℝ) ^ m * hsN (partCE t α (offP (∅ : Finset (Fin n))) V))) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hlayer σ) (by positivity)
    refine hs.trans_eq ?_
    rw [sum_perm_add_ite_mul, pow_succ, ← div_div]
    ring

/-- **All twirls of the single sites from the layers.** After `m + 1` random matching layers the
squared norm of a PSD matrix is at most `1 + q ^ (2 k) / n ^ m` times the squared norm after the
twirls of all single sites. -/
theorem hsN_matchOut_succ_le {k : ℕ} (hq : 1 ≤ q) (ht : t ≤ k) (hn : 1 ≤ n)
    {V : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ} (hV : V.PosSemidef) (m : ℕ) :
    hsN (matchOut t 0 α n (m + 1) V) ≤
      (1 + (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m) * hsN (partCE t α (singlesP n) V) := by
  have hJ0 := hsN_nonneg (partCE t α (offP (∅ : Finset (Fin n))) V)
  have hR : 0 ≤ (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m := by positivity
  have huniv : ∀ X : Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ,
      partCE t α (offP (univ : Finset (Fin n))) X = X := fun X => by
    rw [offP_univ]
    rfl
  have hlayer : ∀ σ : Equiv.Perm (Fin n),
      hsN (partCE t α (offP univ) (chanList t 0 α (matchLayer σ) (matchOut t 0 α n m V))) ≤
        (1 + (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m) * hsN (partCE t α (offP (∅ : Finset (Fin n))) V) := by
    intro σ
    refine (hsN_partCE_offP_chanList_le t α univ (matchLayer σ) _).trans ?_
    have hsub : untouchedBy univ (matchLayer σ) ⊆ {σ ⟨n - 1, by omega⟩} := fun y hy =>
      mem_singleton.2 (eq_last_of_mem_untouchedBy hn σ hy)
    rcases Finset.subset_singleton_iff.1 hsub with h | h
    · rw [h]
      refine (hsN_partCE_offP_empty_matchOut_le t α V m).trans ?_
      linarith only [mul_nonneg hR hJ0]
    · rw [h]
      exact hsN_partCE_offP_singleton_matchOut_le t α hq ht hn hV _ m
  have hw1 : ∑ _σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) = 1 := (matchingBlock n).sum_prob
  have h :=
      hsN_map_layerAvg_le t α (partCE t α (offP (univ : Finset (Fin n)))) (matchOut t 0 α n m V)
  rw [huniv] at h
  rw [matchOut_succ, ← offP_empty]
  refine h.trans ?_
  have hs : ∑ σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) *
      hsN (partCE t α (offP univ) (chanList t 0 α (matchLayer σ) (matchOut t 0 α n m V))) ≤
      ∑ _σ : Equiv.Perm (Fin n), 1 / (n.factorial : ℝ) *
        ((1 + (q : ℝ) ^ (2 * k) / (n : ℝ) ^ m) * hsN (partCE t α (offP (∅ : Finset (Fin n))) V)) :=
    sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hlayer σ) (by positivity)
  refine hs.trans_eq ?_
  rw [← sum_mul, hw1, one_mul]

end Op

end StrongKDesign

end
