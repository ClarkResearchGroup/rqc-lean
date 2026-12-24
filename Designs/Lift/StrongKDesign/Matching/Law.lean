import StrongKDesign.Matching.Statement
import StrongKDesign.Bridge2

/-!
# Independent random matchings: the averaged law

Basic facts about `matchAvg`, the average over `T` independent uniform matching layers, and about `matchLaw`.

## Main results

* `matchAvg_append`: the first `a` and the last `b` layers are independent.
* `matchAvg_reverse`: the gate list and its reverse have the same law.
* `matchLawSelfInverse : MatchLawSelfInverse`: `matchLaw` is its own inverse law.
* `parErrLe_matchLaw_of_forall`, `sErrLe_matchLaw_of_forall`: an error bound `δ(W)` for every schedule `W` gives the
  error `matchAvg δ` for the averaged law.
-/

open Matrix MeasureTheory

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q T : ℕ}

/-! ## The layers -/

/-- Gate `i` of the matching layer of `σ`: the pair `(σ (2i), σ (2i + 1))`. -/
def matchGate (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) : Edge n :=
  ⟨(σ ⟨2 * i.val, by omega⟩, σ ⟨2 * i.val + 1, by omega⟩), fun h => by
    have := congrArg Fin.val (σ.injective h)
    simp at this⟩

theorem matchLayer_eq_ofFn (σ : Equiv.Perm (Fin n)) : matchLayer σ = List.ofFn (matchGate σ) := by
  rw [List.ofFn_eq_map]
  rfl

theorem matchSched_zero (σ : Fin 0 → Equiv.Perm (Fin n)) : matchSched σ = [] := by
  simp [matchSched]

theorem matchSched_succ (σ : Fin (T + 1) → Equiv.Perm (Fin n)) :
    matchSched σ = matchLayer (σ 0) ++ matchSched (fun t => σ t.succ) := by
  simp [matchSched, List.ofFn_succ]

theorem matchSched_append {a b : ℕ} (σ : Fin a → Equiv.Perm (Fin n)) (τ : Fin b → Equiv.Perm (Fin n)) :
    matchSched (Fin.append σ τ) = matchSched σ ++ matchSched τ := by
  have h : (fun t => matchLayer (Fin.append σ τ t)) =
      Fin.append (fun t => matchLayer (σ t)) (fun t => matchLayer (τ t)) := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  unfold matchSched
  rw [h, List.ofFn_fin_append, List.flatten_append]

/-! ## Reversal -/

/-- The position map that reverses the order of the pairs `(2i, 2i + 1)`, `i < n/2`, keeping each pair. -/
def revBlocksFun (n : ℕ) (x : Fin n) : Fin n :=
  if h : x.val < 2 * (n / 2) then ⟨2 * (n / 2 - 1 - x.val / 2) + x.val % 2, by omega⟩ else x

theorem revBlocksFun_involutive (n : ℕ) : Function.Involutive (revBlocksFun n) := by
  intro x
  apply Fin.ext
  by_cases h : x.val < 2 * (n / 2)
  · have h' : 2 * (n / 2 - 1 - x.val / 2) + x.val % 2 < 2 * (n / 2) := by omega
    simp only [revBlocksFun, h, h', dite_eq_left]
    omega
  · simp only [revBlocksFun, h, dite_eq_right, not_false_eq_true]

/-- `revBlocksFun` as a permutation. -/
def revBlocks (n : ℕ) : Equiv.Perm (Fin n) := (revBlocksFun_involutive n).toPerm _

theorem matchGate_revBlocks (σ : Equiv.Perm (Fin n)) (i : Fin (n / 2)) :
    matchGate (σ * revBlocks n) i = matchGate σ i.rev := by
  have hi := i.isLt
  have h0 : revBlocks n ⟨2 * i.val, by omega⟩ = ⟨2 * i.rev.val, by have := i.rev.isLt; omega⟩ := by
    apply Fin.ext
    have h : 2 * i.val < 2 * (n / 2) := by omega
    simp only [revBlocks, Function.Involutive.coe_toPerm, revBlocksFun, h, dite_eq_left, Fin.val_rev]
    omega
  have h1 : revBlocks n ⟨2 * i.val + 1, by omega⟩ = ⟨2 * i.rev.val + 1, by have := i.rev.isLt; omega⟩ := by
    apply Fin.ext
    have h : 2 * i.val + 1 < 2 * (n / 2) := by omega
    simp only [revBlocks, Function.Involutive.coe_toPerm, revBlocksFun, h, dite_eq_left, Fin.val_rev]
    omega
  apply Subtype.ext
  show ((σ * revBlocks n) _, (σ * revBlocks n) _) = (σ _, σ _)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h0, h1]

theorem reverse_ofFn {β : Type*} {m : ℕ} (f : Fin m → β) : (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn, Fin.val_rev]
  omega

theorem matchLayer_reverse (σ : Equiv.Perm (Fin n)) : (matchLayer σ).reverse = matchLayer (σ * revBlocks n) := by
  rw [matchLayer_eq_ofFn, matchLayer_eq_ofFn, reverse_ofFn]
  congr 1
  funext i
  rw [matchGate_revBlocks]

/-- The permutations whose gate list is the reverse of that of `σ`. -/
def revSched (σ : Fin T → Equiv.Perm (Fin n)) : Fin T → Equiv.Perm (Fin n) := fun t => σ t.rev * revBlocks n

theorem revSched_involutive : Function.Involutive (revSched (n := n) (T := T)) := by
  intro σ
  funext t
  have h : revBlocks n * revBlocks n = 1 := by
    refine Equiv.ext fun x => ?_
    exact revBlocksFun_involutive n x
  simp [revSched, mul_assoc, h]

theorem reverse_matchSched (σ : Fin T → Equiv.Perm (Fin n)) : (matchSched σ).reverse = matchSched (revSched σ) := by
  unfold matchSched revSched
  rw [List.reverse_flatten, List.map_ofFn, reverse_ofFn]
  congr 2
  funext t
  exact matchLayer_reverse _

/-! ## The average over the layers -/

theorem card_matchIdx_pos : (0 : ℝ) < Fintype.card (Fin T → Equiv.Perm (Fin n)) := by
  exact_mod_cast Fintype.card_pos

theorem matchAvg_const (c : ℝ) : matchAvg n T (fun _ => c) = c := by
  unfold matchAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (card_matchIdx_pos (n := n) (T := T)).ne', one_mul]

theorem matchAvg_add (F G : List (Edge n) → ℝ) :
    matchAvg n T (fun l => F l + G l) = matchAvg n T F + matchAvg n T G := by
  unfold matchAvg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

theorem matchAvg_sub (F G : List (Edge n) → ℝ) :
    matchAvg n T (fun l => F l - G l) = matchAvg n T F - matchAvg n T G := by
  unfold matchAvg
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _

theorem matchAvg_const_mul (c : ℝ) (F : List (Edge n) → ℝ) :
    matchAvg n T (fun l => c * F l) = c * matchAvg n T F := by
  unfold matchAvg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matchAvg_sum {ι : Type*} (s : Finset ι) (F : ι → List (Edge n) → ℝ) :
    matchAvg n T (fun l => ∑ i ∈ s, F i l) = ∑ i ∈ s, matchAvg n T (F i) := by
  unfold matchAvg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _

theorem matchAvg_mono {F G : List (Edge n) → ℝ}
    (h : ∀ σ : Fin T → Equiv.Perm (Fin n), F (matchSched σ) ≤ G (matchSched σ)) :
    matchAvg n T F ≤ matchAvg n T G := by
  unfold matchAvg
  exact Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (inv_nonneg.2 (card_matchIdx_pos).le)

theorem matchAvg_congr {F G : List (Edge n) → ℝ}
    (h : ∀ σ : Fin T → Equiv.Perm (Fin n), F (matchSched σ) = G (matchSched σ)) :
    matchAvg n T F = matchAvg n T G := by
  unfold matchAvg
  exact Finset.sum_congr rfl fun σ _ => by rw [h]

theorem matchAvg_nonneg {F : List (Edge n) → ℝ} (h : ∀ l, 0 ≤ F l) : 0 ≤ matchAvg n T F := by
  unfold matchAvg
  exact Finset.sum_nonneg fun σ _ => mul_nonneg (inv_nonneg.2 (card_matchIdx_pos).le) (h _)

theorem abs_matchAvg_le (F : List (Edge n) → ℝ) : |matchAvg n T F| ≤ matchAvg n T fun l => |F l| := by
  unfold matchAvg
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (card_matchIdx_pos).le)]

/-- The first `a` and the last `b` layers are independent. -/
theorem matchAvg_append (a b : ℕ) (F : List (Edge n) → ℝ) :
    matchAvg n (a + b) F = matchAvg n a fun l => matchAvg n b fun l' => F (l ++ l') := by
  unfold matchAvg
  have hc : (Fintype.card (Fin (a + b) → Equiv.Perm (Fin n)) : ℝ) =
      Fintype.card (Fin a → Equiv.Perm (Fin n)) * Fintype.card (Fin b → Equiv.Perm (Fin n)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [pow_add]
  rw [← (Fin.appendEquiv a b).sum_comp, Fintype.sum_prod_type, hc, mul_inv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have e : (Fin.appendEquiv a b) (σ, τ) = Fin.append σ τ := rfl
  rw [e, matchSched_append, mul_assoc]

/-- The gate list of `T` matching layers and its reverse have the same law. -/
theorem matchAvg_reverse (F : List (Edge n) → ℝ) : matchAvg n T (fun l => F l.reverse) = matchAvg n T F := by
  unfold matchAvg
  refine Fintype.sum_equiv (revSched_involutive.toPerm _) _ _ fun σ => ?_
  beta_reduce
  rw [reverse_matchSched]
  rfl

/-! ## Laws of gate lists -/

theorem lawAvg_comp_cast {L L' : ℕ} (h : L = L') (S : Fin L' → Edge n) :
    lawAvg (q := q) (S ∘ Fin.cast h) = lawAvg S := by
  subst h
  rfl

theorem lawAvg_get_ofFn {L : ℕ} (S : Fin L → Edge n) : lawAvg (q := q) (List.ofFn S).get = lawAvg S := by
  have h : (List.ofFn S).get = S ∘ Fin.cast (List.length_ofFn) := by
    funext i
    exact List.get_ofFn _ _
  rw [h, lawAvg_comp_cast]

theorem lawInvAvg_get (l : List (Edge n)) : lawInvAvg (q := q) l.get = lawAvg l.reverse.get := by
  have h : List.ofFn (StrongDesign.rev l.get) = l.reverse := by
    show List.ofFn (fun i => l.get i.rev) = _
    rw [← reverse_ofFn, List.ofFn_get]
  rw [lawInvAvg_eq_lawAvg_rev, ← h, lawAvg_get_ofFn]

/-- **`matchLaw` is its own inverse law.** -/
theorem matchLawSelfInverse : MatchLawSelfInverse := by
  intro n q T
  funext f
  unfold matchInvLaw matchLaw
  simp_rw [lawInvAvg_get]
  exact matchAvg_reverse fun l => lawAvg (q := q) l.get f

theorem matchInvLaw_eq (n q T : ℕ) : matchInvLaw n q T = matchLaw n q T := matchLawSelfInverse n q T

/-! ## Errors of the averaged law from errors of the schedules -/

/-- The total variation distance is convex under `matchAvg`. -/
theorem tv_matchAvg_le {Ω : Type*} [Fintype Ω] (P : List (Edge n) → Ω → ℝ) (H : Ω → ℝ) :
    tv (fun o => matchAvg n T fun l => P l o) H ≤ matchAvg n T fun l => tv (P l) H := by
  unfold tv
  rw [matchAvg_const_mul, matchAvg_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ => ?_) (by norm_num)
  have h : (matchAvg n T fun l => P l o) - H o = matchAvg n T fun l => P l o - H o := by
    rw [matchAvg_sub, matchAvg_const]
  rw [h]
  exact abs_matchAvg_le _

theorem parErrLe_matchLaw_of_forall {p p' : ℕ} {ε : ℝ} (δ : List (Edge n) → ℝ)
    (h : ∀ σ : Fin T → Equiv.Perm (Fin n),
      ParErrLe (lawAvg (q := q) (matchSched σ).get) p p' (δ (matchSched σ)))
    (hδ : matchAvg n T δ ≤ ε) : ParErrLe (matchLaw n q T) p p' ε := by
  intro α Ω _ _ _ t
  refine le_trans ?_ hδ
  unfold parErr matchLaw
  refine (tv_matchAvg_le (fun l o => lawAvg (q := q) l.get fun U => parProb t U o) _).trans ?_
  exact matchAvg_mono fun σ => h σ α Ω t

theorem sErrLe_matchLaw_of_forall {k : ℕ} {ε : ℝ} (δ : List (Edge n) → ℝ)
    (h : ∀ σ : Fin T → Equiv.Perm (Fin n), SErrLe (lawAvg (q := q) (matchSched σ).get) k (δ (matchSched σ)))
    (hδ : matchAvg n T δ ≤ ε) : SErrLe (matchLaw n q T) k ε := by
  intro r hr w α κ Ω _ _ _ _ _ c
  refine le_trans ?_ hδ
  unfold wordErr matchLaw
  refine (tv_matchAvg_le (fun l o => lawAvg (q := q) l.get fun U => kProb w c U o) _).trans ?_
  exact matchAvg_mono fun σ => h σ r hr w α κ Ω c

end StrongKDesign

end
