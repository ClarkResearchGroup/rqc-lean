import Designs.Weak.Relative.SecondMoments.Collision.RandomEdges.Step
import Designs.Weak.Relative.SecondMoments.Collision.SmallBlocks.Tracked

/-!
# Labels forget the start: random edges

The edges are independent with a law `w`, and every set of sites that is neither empty nor full is left by a random edge
with probability at least `lam`. On average over the edges, the labels forget their start as they do after connected
words.

* `schedSum w t F`: the mean of `F` over the gate lists of `t` independent edges. `schedSum_succ` splits off the first
  edge.
* `avgGate q w`, `meanOp q w t`: one random edge and `t` random edges acting on densities. `schedSum_act`: this is the
  mean of the action of the gate lists. `sum_mul_meanOp`: the averaged action is its own adjoint.
* `forget_step`: if each set costs `1 + G` after a random edge, the mean cost is at most that of `1 + (1 - lam m/4) G`
  per set before it, where `m = r^{-2}` and `r = (q + 1)/(q - 1)`. The reason is that an edge leaves at most two of
  the disjoint sets, so that some set is left with probability at least `lam/2` times the number of sets.
* `good_mean` (Lemma 1 of `r4_labels.md` for random edges): after `t` random edges, from every start, the value at the
  start labels is `Good` with `K = 1 + r` and every `ε ≥ r (1 - lam m/4) ^ t`.
-/

open Finset

noncomputable section

namespace BlockEquilibration.Collision.LooseMean

open StrongDesign StrongKDesign

variable {n : ℕ} {q : ℝ} {w : Edge n → ℝ}

/-! ## Averages over independent edges -/

/-- The gates of a list of edges, the first edge first. -/
def gates {t : ℕ} (γ : Fin t → Edge n) : List (Gate n) := (List.ofFn γ).map toGate

theorem gates_zero (γ : Fin 0 → Edge n) : gates γ = [] := by
  have h : List.ofFn γ = [] := List.ofFn_zero
  exact congrArg (List.map toGate) h

theorem gates_cons {t : ℕ} (e : Edge n) (γ : Fin t → Edge n) :
    gates (Fin.cons e γ : Fin (t + 1) → Edge n) = toGate e :: gates γ := by
  simp only [gates, List.ofFn_succ, List.map_cons, Fin.cons_zero, Fin.cons_succ]

theorem schedWeight_zero (w : Edge n → ℝ) (γ : Fin 0 → Edge n) : schedWeight w γ = 1 := by
  simp [schedWeight]

theorem schedWeight_cons (w : Edge n → ℝ) {t : ℕ} (e : Edge n) (γ : Fin t → Edge n) :
    schedWeight w (Fin.cons e γ : Fin (t + 1) → Edge n) = w e * schedWeight w γ := by
  unfold schedWeight
  rw [Fin.prod_univ_succ]
  simp

theorem weight_nonneg (hw0 : ∀ e, 0 ≤ w e) {t : ℕ} (γ : Fin t → Edge n) : 0 ≤ schedWeight w γ :=
  Finset.prod_nonneg fun i _ => hw0 (γ i)

/-- The mean of `F` over the gate lists of `t` independent edges of law `w`. -/
def schedSum (w : Edge n → ℝ) (t : ℕ) (F : List (Gate n) → ℝ) : ℝ :=
  ∑ γ : Fin t → Edge n, schedWeight w γ * F (gates γ)

theorem schedSum_zero (w : Edge n → ℝ) (F : List (Gate n) → ℝ) : schedSum w 0 F = F [] := by
  have h : ∀ γ : Fin 0 → Edge n, schedWeight w γ * F (gates γ) = F [] := by
    intro γ
    rw [schedWeight_zero, gates_zero, one_mul]
  exact (Fintype.sum_unique fun γ : Fin 0 → Edge n => schedWeight w γ * F (gates γ)).trans (h _)

theorem schedSum_succ (w : Edge n → ℝ) (t : ℕ) (F : List (Gate n) → ℝ) :
    schedSum w (t + 1) F = ∑ e, w e * schedSum w t fun W => F (toGate e :: W) := by
  unfold schedSum
  rw [← (Fin.consEquiv fun _ : Fin (t + 1) => Edge n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have h1 : (Fin.consEquiv fun _ : Fin (t + 1) => Edge n) (e, γ) = Fin.cons e γ := rfl
  rw [h1, schedWeight_cons, gates_cons, mul_assoc]

theorem schedSum_mono (hw0 : ∀ e, 0 ≤ w e) (t : ℕ) {F G : List (Gate n) → ℝ} (h : ∀ W, F W ≤ G W) :
    schedSum w t F ≤ schedSum w t G :=
  Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (h (gates γ)) (weight_nonneg hw0 γ)

theorem schedSum_congr (w : Edge n → ℝ) (t : ℕ) {F G : List (Gate n) → ℝ} (h : ∀ W, F W = G W) :
    schedSum w t F = schedSum w t G := congrArg (schedSum w t) (funext h)

theorem schedSum_eq_zero (w : Edge n → ℝ) (t : ℕ) {F : List (Gate n) → ℝ} (h : ∀ W, F W = 0) : schedSum w t F = 0 :=
  Finset.sum_eq_zero fun γ _ => by rw [h (gates γ), mul_zero]

theorem schedSum_const_mul (w : Edge n → ℝ) (t : ℕ) (c : ℝ) (F : List (Gate n) → ℝ) :
    schedSum w t (fun W => c * F W) = c * schedSum w t F := by
  unfold schedSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => mul_left_comm _ _ _

theorem schedSum_sum {ι : Type*} [Fintype ι] (w : Edge n → ℝ) (t : ℕ) (F : ι → List (Gate n) → ℝ) :
    schedSum w t (fun W => ∑ i, F i W) = ∑ i, schedSum w t (F i) := by
  have h : ∀ γ : Fin t → Edge n, schedWeight w γ * ∑ i, F i (gates γ) = ∑ i, schedWeight w γ * F i (gates γ) :=
    fun γ => Finset.mul_sum _ _ _
  unfold schedSum
  exact (Finset.sum_congr rfl fun γ _ => h γ).trans Finset.sum_comm

/-! ## One random edge and many random edges on densities -/

/-- One random edge of law `w` acting on a density. -/
def avgGate (q : ℝ) (w : Edge n → ℝ) : (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ) where
  toFun f := fun x => ∑ e, w e * gateAvg q (toGate e) f x
  map_add' f g := funext fun x => by
    have h : ∀ e, w e * gateAvg q (toGate e) (f + g) x =
        w e * gateAvg q (toGate e) f x + w e * gateAvg q (toGate e) g x := by
      intro e
      rw [map_add]
      exact mul_add (w e) (gateAvg q (toGate e) f x) (gateAvg q (toGate e) g x)
    show ∑ e, w e * gateAvg q (toGate e) (f + g) x =
      ∑ e, w e * gateAvg q (toGate e) f x + ∑ e, w e * gateAvg q (toGate e) g x
    rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_add_distrib]
  map_smul' c f := funext fun x => by
    have h : ∀ e, w e * gateAvg q (toGate e) (c • f) x = c * (w e * gateAvg q (toGate e) f x) := by
      intro e
      rw [map_smul]
      exact mul_left_comm (w e) c (gateAvg q (toGate e) f x)
    show ∑ e, w e * gateAvg q (toGate e) (c • f) x = c * ∑ e, w e * gateAvg q (toGate e) f x
    rw [Finset.sum_congr rfl fun e _ => h e, Finset.mul_sum]

theorem avgGate_apply (q : ℝ) (w : Edge n → ℝ) (f : Config n → ℝ) (x : Config n) :
    avgGate q w f x = ∑ e, w e * gateAvg q (toGate e) f x := rfl

/-- A linear functional of the averaged action is the average of its values. -/
theorem map_avgGate (Λ : (Config n → ℝ) →ₗ[ℝ] ℝ) (q : ℝ) (w : Edge n → ℝ) (f : Config n → ℝ) :
    Λ (avgGate q w f) = ∑ e, w e * Λ (gateAvg q (toGate e) f) := by
  have h : avgGate q w f = ∑ e, w e • gateAvg q (toGate e) f := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul]

/-- `t` independent random edges acting on a density. -/
def meanOp (q : ℝ) (w : Edge n → ℝ) : ℕ → (Config n → ℝ) →ₗ[ℝ] (Config n → ℝ)
  | 0 => LinearMap.id
  | t + 1 => meanOp q w t ∘ₗ avgGate q w

theorem meanOp_zero (q : ℝ) (w : Edge n → ℝ) (f : Config n → ℝ) : meanOp q w 0 f = f := rfl

theorem meanOp_succ (q : ℝ) (w : Edge n → ℝ) (t : ℕ) (f : Config n → ℝ) :
    meanOp q w (t + 1) f = meanOp q w t (avgGate q w f) := rfl

/-- The mean over the gate lists of their actions. -/
theorem schedSum_act (q : ℝ) (w : Edge n → ℝ) (t : ℕ) (x : Config n) :
    ∀ f : Config n → ℝ, schedSum w t (fun W => act q W f x) = meanOp q w t f x := by
  induction t with
  | zero =>
    intro f
    exact (schedSum_zero w fun W => act q W f x).trans rfl
  | succ t ih =>
    intro f
    have h1 : ∀ e : Edge n, schedSum w t (fun W => act q (toGate e :: W) f x) =
        meanOp q w t (gateAvg q (toGate e) f) x := fun e => ih (gateAvg q (toGate e) f)
    have h2 := map_avgGate ((LinearMap.proj x : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ meanOp q w t) q w f
    calc schedSum w (t + 1) (fun W => act q W f x)
        = ∑ e, w e * schedSum w t (fun W => act q (toGate e :: W) f x) := schedSum_succ w t _
      _ = ∑ e, w e * meanOp q w t (gateAvg q (toGate e) f) x :=
          Finset.sum_congr rfl fun e _ => congrArg (fun z : ℝ => w e * z) (h1 e)
      _ = meanOp q w (t + 1) f x := h2.symm

theorem avgGate_meanOp (q : ℝ) (w : Edge n → ℝ) (t : ℕ) :
    ∀ f : Config n → ℝ, avgGate q w (meanOp q w t f) = meanOp q w t (avgGate q w f) := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih => exact fun f => ih (avgGate q w f)

theorem meanOp_add (q : ℝ) (w : Edge n → ℝ) (s t : ℕ) :
    ∀ f : Config n → ℝ, meanOp q w (s + t) f = meanOp q w t (meanOp q w s f) := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro f
    have e : s + (t + 1) = s + t + 1 := (Nat.add_assoc s t 1).symm
    have h1 : meanOp q w (s + (t + 1)) f = meanOp q w (s + t) (avgGate q w f) := by rw [e, meanOp_succ]
    have h2 : meanOp q w (t + 1) (meanOp q w s f) = meanOp q w t (avgGate q w (meanOp q w s f)) :=
      meanOp_succ q w t (meanOp q w s f)
    rw [h1, h2, ih, avgGate_meanOp]

theorem avgGate_nonneg (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) {f : Config n → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Config n) :
    0 ≤ avgGate q w f x :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hw0 e) (gateAvg_nonneg hq (toGate e) hf x)

theorem meanOp_nonneg (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) (t : ℕ) :
    ∀ f : Config n → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ meanOp q w t f x := by
  induction t with
  | zero => exact fun _ hf => hf
  | succ t ih => exact fun f hf => ih (avgGate q w f) (avgGate_nonneg hq hw0 hf)

theorem avgGate_one (hq : 1 < q) (hw1 : ∑ e, w e = 1) : avgGate q w (fun _ => 1) = fun _ => 1 := by
  funext x
  have h : ∀ e : Edge n, w e * gateAvg q (toGate e) (fun _ => 1) x = w e := fun e =>
    (congrArg (fun z : ℝ => w e * z) (congrFun (gateAvg_one hq (toGate e)) x)).trans (mul_one (w e))
  show ∑ e, w e * gateAvg q (toGate e) (fun _ => 1) x = 1
  rw [Finset.sum_congr rfl fun e _ => h e]
  exact hw1

theorem meanOp_one (hq : 1 < q) (hw1 : ∑ e, w e = 1) (t : ℕ) : meanOp q w t (fun _ => 1) = fun _ => 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [meanOp_succ, avgGate_one hq hw1, ih]

theorem sum_mul_avgGate (q : ℝ) (w : Edge n → ℝ) (f g : Config n → ℝ) :
    ∑ x, piWeight q x * (f x * avgGate q w g x) = ∑ x, piWeight q x * (avgGate q w f x * g x) := by
  have h1 : ∀ x, piWeight q x * (f x * avgGate q w g x) =
      ∑ e, w e * (piWeight q x * (f x * gateAvg q (toGate e) g x)) := by
    intro x
    rw [avgGate_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have h2 : ∀ x, piWeight q x * (avgGate q w f x * g x) =
      ∑ e, w e * (piWeight q x * (gateAvg q (toGate e) f x * g x)) := by
    intro x
    rw [avgGate_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have h3 : ∑ x, piWeight q x * (f x * avgGate q w g x) =
      ∑ e, w e * ∑ x, piWeight q x * (f x * gateAvg q (toGate e) g x) := by
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
  have h4 : ∑ x, piWeight q x * (avgGate q w f x * g x) =
      ∑ e, w e * ∑ x, piWeight q x * (gateAvg q (toGate e) f x * g x) := by
    rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
  rw [h3, h4]
  exact Finset.sum_congr rfl fun e _ => congrArg (fun z : ℝ => w e * z) (sum_mul_gateAvg q (toGate e) f g)

/-- The averaged action is its own adjoint. -/
theorem sum_mul_meanOp (q : ℝ) (w : Edge n → ℝ) (t : ℕ) : ∀ f g : Config n → ℝ,
    ∑ x, piWeight q x * (f x * meanOp q w t g x) = ∑ x, piWeight q x * (meanOp q w t f x * g x) := by
  induction t with
  | zero => exact fun _ _ => rfl
  | succ t ih =>
    intro f g
    have h1 : ∑ x, piWeight q x * (f x * meanOp q w (t + 1) g x) =
        ∑ x, piWeight q x * (meanOp q w t f x * avgGate q w g x) := ih f (avgGate q w g)
    have h2 : ∑ x, piWeight q x * (avgGate q w (meanOp q w t f) x * g x) =
        ∑ x, piWeight q x * (meanOp q w (t + 1) f x * g x) :=
      congrArg (fun h : Config n → ℝ => ∑ x, piWeight q x * (h x * g x)) (avgGate_meanOp q w t f)
    exact h1.trans ((sum_mul_avgGate q w (meanOp q w t f) g).trans h2)

/-! ## How many sets an edge leaves -/

theorem splits_toGate (e : Edge n) (P : Finset (Fin n)) : Splits (toGate e) P ↔ IsConflict P e := by
  constructor
  · intro h
    exact splits_cases h
  · intro hc
    have h1 : (e.1.1 ∈ P ∧ e.1.2 ∉ P) ∨ (e.1.1 ∉ P ∧ e.1.2 ∈ P) := hc
    intro h
    have h2 : e.1.1 ∈ P ↔ e.1.2 ∈ P := h
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact h4 (h2.1 h3)
    · exact h3 (h2.2 h4)

/-- `1` if the gate splits the set and `0` otherwise. -/
def cutInd (e : Gate n) (P : Finset (Fin n)) : ℕ := if Splits e P then 1 else 0

theorem cutInd_of {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) : cutInd e P = 1 := ite_eq_left h

theorem cutInd_of_not {e : Gate n} {P : Finset (Fin n)} (h : ¬Splits e P) : cutInd e P = 0 := ite_eq_right h

/-- `1` if the site lies in the set and `0` otherwise. -/
def memInd (i : Fin n) (P : Finset (Fin n)) : ℕ := if i ∈ P then 1 else 0

theorem memInd_of {i : Fin n} {P : Finset (Fin n)} (h : i ∈ P) : memInd i P = 1 := ite_eq_left h

theorem memInd_of_not {i : Fin n} {P : Finset (Fin n)} (h : i ∉ P) : memInd i P = 0 := ite_eq_right h

theorem cutInd_le (e : Gate n) (P : Finset (Fin n)) : cutInd e P ≤ memInd e.fst P + memInd e.snd P := by
  by_cases h : Splits e P
  · rcases splits_cases h with ⟨h1, -⟩ | ⟨-, h1⟩
    · rw [cutInd_of h, memInd_of h1]
      exact Nat.le_add_right 1 _
    · rw [cutInd_of h, memInd_of h1]
      exact Nat.le_add_left 1 _
  · rw [cutInd_of_not h]
    exact Nat.zero_le _

/-- The probability that a random edge leaves the set. -/
theorem cutW_eq (w : Edge n → ℝ) (P : Finset (Fin n)) : cutW w P = ∑ e, w e * (cutInd (toGate e) P : ℝ) := by
  have h : ∀ e, (if IsConflict P e then w e else 0) = w e * (cutInd (toGate e) P : ℝ) := by
    intro e
    by_cases hc : IsConflict P e
    · rw [ite_eq_left hc, cutInd_of ((splits_toGate e P).2 hc), Nat.cast_one, mul_one]
    · rw [ite_eq_right hc, cutInd_of_not fun h1 => hc ((splits_toGate e P).1 h1), Nat.cast_zero, mul_zero]
  have h1 : cutW w P = ∑ e, if IsConflict P e then w e else 0 := by
    unfold cutW
    rw [Finset.sum_filter]
  rw [h1]
  exact Finset.sum_congr rfl fun e _ => h e

theorem cutW_nonneg (hw0 : ∀ e, 0 ≤ w e) (P : Finset (Fin n)) : 0 ≤ cutW w P := by
  unfold cutW
  exact Finset.sum_nonneg fun e _ => hw0 e

/-- The number of sets of the list that the gate splits. -/
def splitCount (e : Gate n) : List (SignedSet n) → ℕ
  | [] => 0
  | p :: L => cutInd e p.2 + splitCount e L

/-- The number of sets of the list that contain the site. -/
def memCount (i : Fin n) : List (SignedSet n) → ℕ
  | [] => 0
  | p :: L => memInd i p.2 + memCount i L

theorem memCount_eq_zero {i : Fin n} : ∀ {L : List (SignedSet n)}, (∀ p ∈ L, i ∉ p.2) → memCount i L = 0
  | [], _ => rfl
  | p :: L, h => by
    have h1 : memInd i p.2 = 0 := memInd_of_not (h p (List.mem_cons.2 (Or.inl rfl)))
    have h2 : memCount i L = 0 := memCount_eq_zero fun r hr => h r (List.mem_cons.2 (Or.inr hr))
    show memInd i p.2 + memCount i L = 0
    omega

theorem memCount_le_one (i : Fin n) : ∀ {L : List (SignedSet n)}, Apart L → memCount i L ≤ 1
  | [], _ => Nat.zero_le 1
  | p :: L, hL => by
    obtain ⟨hp, hL'⟩ := apart_cons.1 hL
    show memInd i p.2 + memCount i L ≤ 1
    by_cases h : i ∈ p.2
    · have h2 : memCount i L = 0 := memCount_eq_zero fun r hr => Finset.disjoint_left.1 (hp r hr) h
      have h3 := memInd_of h
      omega
    · have h2 := memInd_of_not h
      have h3 := memCount_le_one i hL'
      omega

theorem splitCount_le (e : Gate n) : ∀ L : List (SignedSet n), splitCount e L ≤ memCount e.fst L + memCount e.snd L
  | [] => Nat.zero_le _
  | p :: L => by
    have h1 := cutInd_le e p.2
    have h2 := splitCount_le e L
    show cutInd e p.2 + splitCount e L ≤ memInd e.fst p.2 + memCount e.fst L + (memInd e.snd p.2 + memCount e.snd L)
    omega

/-- A gate splits at most two of the disjoint sets. -/
theorem splitCount_le_two (e : Gate n) {L : List (SignedSet n)} (hL : Apart L) : splitCount e L ≤ 2 := by
  have h1 := splitCount_le e L
  have h2 := memCount_le_one e.fst hL
  have h3 := memCount_le_one e.snd hL
  omega

/-- The mean number of sets that a random edge leaves. -/
theorem sum_splitCount (w : Edge n → ℝ) : ∀ L : List (SignedSet n),
    ∑ e, w e * (splitCount (toGate e) L : ℝ) = (L.map fun p => cutW w p.2).sum
  | [] => by
    have h : ∀ e : Edge n, w e * (splitCount (toGate e) ([] : List (SignedSet n)) : ℝ) = 0 := by
      intro e
      have h1 : splitCount (toGate e) ([] : List (SignedSet n)) = 0 := rfl
      rw [h1, Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun e _ => h e
  | p :: L => by
    have h : ∀ e : Edge n, w e * (splitCount (toGate e) (p :: L) : ℝ) =
        w e * (cutInd (toGate e) p.2 : ℝ) + w e * (splitCount (toGate e) L : ℝ) := by
      intro e
      have h1 : splitCount (toGate e) (p :: L) = cutInd (toGate e) p.2 + splitCount (toGate e) L := rfl
      rw [h1, Nat.cast_add, mul_add]
    rw [Finset.sum_congr rfl fun e _ => h e, Finset.sum_add_distrib, sum_splitCount w L, ← cutW_eq w p.2, List.map_cons,
      List.sum_cons]

/-! ## Products over lists -/

theorem prod_map_mul (a b : SignedSet n → ℝ) (L : List (SignedSet n)) :
    (L.map fun p => a p * b p).prod = (L.map a).prod * (L.map b).prod := by
  induction L with
  | nil => exact (mul_one (1 : ℝ)).symm
  | cons p L ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons, ih]
    ring

/-- `1 - y` for each set that the gate splits. -/
theorem prod_split (y : ℝ) (e : Gate n) (L : List (SignedSet n)) :
    (L.map fun p => 1 - y * (cutInd e p.2 : ℝ)).prod = (1 - y) ^ splitCount e L := by
  induction L with
  | nil => exact (pow_zero (1 - y)).symm
  | cons p L ih =>
    have h1 : splitCount e (p :: L) = cutInd e p.2 + splitCount e L := rfl
    rw [List.map_cons, List.prod_cons, ih, h1, pow_add]
    refine congrArg (fun z : ℝ => z * (1 - y) ^ splitCount e L) ?_
    by_cases h : Splits e p.2
    · rw [cutInd_of h, Nat.cast_one, mul_one, pow_one]
    · rw [cutInd_of_not h, Nat.cast_zero, mul_zero, sub_zero, pow_zero]

theorem pow_le_of_le_two {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {k : ℕ} (hk : k ≤ 2) :
    (1 - y) ^ k ≤ 1 - y / 2 * (k : ℝ) := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with h | h | h
  · have e1 : (1 - y) ^ k = 1 := by rw [h, pow_zero]
    have e2 : (k : ℝ) = 0 := by rw [h, Nat.cast_zero]
    rw [e1, e2]
    linarith
  · have e1 : (1 - y) ^ k = 1 - y := by rw [h, pow_one]
    have e2 : (k : ℝ) = 1 := by rw [h, Nat.cast_one]
    rw [e1, e2]
    linarith
  · have e1 : (1 - y) ^ k = 1 - y - y * (1 - y) := by
      rw [h]
      ring
    have e2 : (k : ℝ) = 2 := by
      subst h
      norm_num
    have h3 : 0 ≤ y * (1 - y) := mul_nonneg h0 (by linarith)
    rw [e1, e2]
    linarith

/-- `1 - Σ a ≤ ∏ (1 - b)` for `b ≤ a`, with a common factor `c` of the `a`. -/
theorem one_sub_sum_le {c : ℝ} {a b : SignedSet n → ℝ} (h0 : ∀ p, 0 ≤ b p) (h1 : ∀ p, b p ≤ 1)
    (h2 : ∀ p, b p ≤ c * a p) (L : List (SignedSet n)) :
    1 - c * (L.map a).sum ≤ (L.map fun p => 1 - b p).prod ∧ 0 ≤ (L.map fun p => 1 - b p).prod ∧
      (L.map fun p => 1 - b p).prod ≤ 1 := by
  induction L with
  | nil =>
    show 1 - c * (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    exact ⟨by linarith, zero_le_one, le_refl _⟩
  | cons p L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    rw [List.map_cons, List.map_cons, List.sum_cons, List.prod_cons]
    obtain ⟨X, hX⟩ : ∃ X, X = (L.map fun p => 1 - b p).prod := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = (L.map a).sum := ⟨_, rfl⟩
    rw [← hX] at i1 i2 i3 ⊢
    rw [← hS] at i1 ⊢
    have j0 := h0 p
    have j1 := h1 p
    have j2 := h2 p
    have j3 : b p * X ≤ b p * 1 := mul_le_mul_of_nonneg_left i3 j0
    have j4 : 0 ≤ b p * X := mul_nonneg j0 i2
    have e1 : (1 - b p) * X = X - b p * X := by ring
    have e2 : c * (a p + S) = c * a p + c * S := by ring
    refine ⟨?_, mul_nonneg (by linarith) i2, ?_⟩
    · rw [e1, e2]
      linarith
    · rw [e1]
      linarith

/-! ## One random edge and the costs -/

theorem endCost_of {p : SignedSet n} (h : p.2 = ∅ ∨ p.2 = univ) (G : ℝ) : endCost G p = 1 := by
  unfold endCost
  exact ite_eq_left h

theorem endCost_of_not {p : SignedSet n} (h : ¬(p.2 = ∅ ∨ p.2 = univ)) (G : ℝ) : endCost G p = 1 + G := by
  unfold endCost
  exact ite_eq_right h

theorem not_trivial_of_splits {e : Gate n} {P : Finset (Fin n)} (h : Splits e P) : ¬(P = ∅ ∨ P = univ) := by
  intro hP
  rcases hP with h2 | h2
  · rw [h2] at h
    exact h (iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _))
  · rw [h2] at h
    exact h (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))

theorem prod_endCost_nonneg {G : ℝ} (hG : 0 ≤ G) (L : List (SignedSet n)) : 0 ≤ (L.map (endCost G)).prod := by
  induction L with
  | nil => exact zero_le_one
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_nonneg (zero_le_one.trans (endCost_bounds hG p).1) ih

theorem prod_endCost_le {G ε : ℝ} (hG : 0 ≤ G) (hGε : G ≤ ε) (L : List (SignedSet n)) :
    (L.map (endCost G)).prod ≤ (1 + ε) ^ L.length := by
  induction L with
  | nil => exact le_of_eq (pow_zero (1 + ε)).symm
  | cons p L ih =>
    have h1 : endCost G p ≤ 1 + ε := (endCost_bounds hG p).2.trans (by linarith)
    have h2 : 0 ≤ 1 + ε := by linarith
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, mul_comm ((1 + ε) ^ L.length)]
    exact mul_le_mul h1 ih (prod_endCost_nonneg hG L) h2

/-- The relative saving `(m/2) G/(1 + G)` for a set that a gate leaves. -/
theorem exists_saving (hq : 1 < q) {G : ℝ} (hG : 0 ≤ G) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ (1 + G) * y = pPrime q / 2 * G := by
  have h0 := pPrime_pos hq
  have h1 := pPrime_le_one hq
  have hpos : 0 < 1 + G := by linarith
  have hm : 0 ≤ pPrime q / 2 * G := mul_nonneg (by linarith) hG
  have hle : pPrime q / 2 * G ≤ 1 * G := mul_le_mul_of_nonneg_right (by linarith) hG
  refine ⟨pPrime q / 2 * G / (1 + G), div_nonneg hm hpos.le, (div_le_one hpos).2 (by linarith), ?_⟩
  exact (mul_comm _ _).trans (div_mul_cancel₀ (pPrime q / 2 * G) hpos.ne')

/-- One given gate: the cost falls by the relative amount `y/2` for each set that the gate splits. -/
theorem gate_saving (hq : 1 < q) (e : Gate n) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K G y : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hy : (1 + G) * y = pPrime q / 2 * G)
    (H : ∀ L : List (SignedSet n), Apart L → Λ (partialState q L) ≤ K * (L.map (endCost G)).prod)
    {L : List (SignedSet n)} (hL : Apart L) :
    Λ (gateAvg q e (partialState q L)) ≤
      K * (L.map (endCost G)).prod * (1 - y / 2 * (splitCount e L : ℝ)) := by
  have hmG : 0 ≤ pPrime q * G := mul_nonneg (pPrime_pos hq).le hG
  have h4 : (1 - pPrime q) * G ≤ forgetRate q * G := by
    unfold forgetRate
    linarith
  have h5 : (1 + G) * (1 + (1 - pPrime q) * G) ≤ (1 + forgetRate q * G) ^ 2 := by
    unfold forgetRate
    nlinarith only [sq_nonneg (pPrime q * G)]
  have h2 : ∀ p : SignedSet n, ¬Splits e p.2 → endCost G p ≤ endCost G p * (1 - y * (cutInd e p.2 : ℝ)) := by
    intro p hp
    have k : endCost G p * (1 - y * (cutInd e p.2 : ℝ)) = endCost G p := by
      rw [cutInd_of_not hp, Nat.cast_zero, mul_zero, sub_zero, mul_one]
    exact le_of_eq k.symm
  have h3 : ∀ p : SignedSet n, Splits e p.2 → endCost G p * (1 - y * (cutInd e p.2 : ℝ)) = 1 + forgetRate q * G := by
    intro p hp
    rw [cutInd_of hp, Nat.cast_one, mul_one, endCost_of_not (not_trivial_of_splits hp)]
    unfold forgetRate
    linear_combination (-1) * hy
  have h := gate_cost hq e (Λ := Λ) hK hG (fun p => endCost G p * (1 - y * (cutInd e p.2 : ℝ))) (endCost G)
    (fun p => (endCost_bounds hG p).1) (fun p => (endCost_bounds hG p).2) h2 h3 h4 h5 (fun L' hL' _ => H L' hL') hL
  rw [prod_map_mul (endCost G) (fun p => 1 - y * (cutInd e p.2 : ℝ)), prod_split, ← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_two hy0 hy1 (splitCount_le_two e hL))
    (mul_nonneg hK (prod_endCost_nonneg hG L)))

/-- **One random edge.** The mean cost of the sets falls: `G` becomes `(1 - lam m/4) G`. -/
theorem forget_step (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) {Λ : (Config n → ℝ) →ₗ[ℝ] ℝ} {K G : ℝ}
    (hK : 0 ≤ K) (hG : 0 ≤ G)
    (H : ∀ L : List (SignedSet n), Apart L → Λ (partialState q L) ≤ K * (L.map (endCost G)).prod)
    {L : List (SignedSet n)} (hL : Apart L) :
    ∑ e, w e * Λ (gateAvg q (toGate e) (partialState q L)) ≤
      K * (L.map (endCost ((1 - lam * pPrime q / 4) * G))).prod := by
  obtain ⟨y, hy0, hy1, hy⟩ := exists_saving hq hG
  obtain ⟨X, hX⟩ : ∃ X, X = K * (L.map (endCost G)).prod := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg hK (prod_endCost_nonneg hG L)
  have h1 : ∀ e : Edge n, w e * Λ (gateAvg q (toGate e) (partialState q L)) ≤
      X * (w e - y / 2 * (w e * (splitCount (toGate e) L : ℝ))) := by
    intro e
    have k := mul_le_mul_of_nonneg_left (gate_saving hq (toGate e) hK hG hy0 hy1 hy H hL) (hw0 e)
    rw [← hX] at k
    refine k.trans (le_of_eq ?_)
    ring
  have h2 : ∑ e, X * (w e - y / 2 * (w e * (splitCount (toGate e) L : ℝ))) =
      X * (1 - y / 2 * (L.map fun p => cutW w p.2).sum) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, sum_splitCount]
  obtain ⟨b, hb⟩ : ∃ b : SignedSet n → ℝ, b = fun p => if p.2 = ∅ ∨ p.2 = univ then 0 else y / 2 * lam := ⟨_, rfl⟩
  have hb1 : ∀ p : SignedSet n, p.2 = ∅ ∨ p.2 = univ → b p = 0 := by
    intro p hp
    rw [hb]
    exact ite_eq_left hp
  have hb2 : ∀ p : SignedSet n, ¬(p.2 = ∅ ∨ p.2 = univ) → b p = y / 2 * lam := by
    intro p hp
    rw [hb]
    exact ite_eq_right hp
  have hyl : 0 ≤ y / 2 * lam := mul_nonneg (by linarith) hl0
  have hyl1 : y / 2 * lam ≤ 1 := by
    have k : y / 2 * lam ≤ y / 2 * 1 := mul_le_mul_of_nonneg_left hl1 (by linarith)
    linarith
  have h3 := (one_sub_sum_le (c := y / 2) (a := fun p : SignedSet n => cutW w p.2) (b := b)
    (fun p => by
      by_cases hp : p.2 = ∅ ∨ p.2 = univ
      · exact le_of_eq (hb1 p hp).symm
      · rw [hb2 p hp]
        exact hyl)
    (fun p => by
      by_cases hp : p.2 = ∅ ∨ p.2 = univ
      · rw [hb1 p hp]
        exact zero_le_one
      · rw [hb2 p hp]
        exact hyl1)
    (fun p => by
      show b p ≤ y / 2 * cutW w p.2
      by_cases hp : p.2 = ∅ ∨ p.2 = univ
      · rw [hb1 p hp]
        exact mul_nonneg (by linarith) (cutW_nonneg hw0 p.2)
      · rw [hb2 p hp]
        exact mul_le_mul_of_nonneg_left (hcut p.2 (fun h => hp (Or.inl h)) fun h => hp (Or.inr h)) (by linarith)) L).1
  have h4 : ∀ p : SignedSet n, endCost G p * (1 - b p) = endCost ((1 - lam * pPrime q / 4) * G) p := by
    intro p
    by_cases hp : p.2 = ∅ ∨ p.2 = univ
    · rw [hb1 p hp, endCost_of hp, endCost_of hp, sub_zero, mul_one]
    · rw [hb2 p hp, endCost_of_not hp, endCost_of_not hp]
      linear_combination (-(lam / 2)) * hy
  have h5 : (L.map (endCost G)).prod * (L.map fun p => 1 - b p).prod =
      (L.map (endCost ((1 - lam * pPrime q / 4) * G))).prod := by
    rw [← prod_map_mul]
    exact congrArg List.prod (List.map_congr_left fun p _ => h4 p)
  calc ∑ e, w e * Λ (gateAvg q (toGate e) (partialState q L))
      ≤ ∑ e, X * (w e - y / 2 * (w e * (splitCount (toGate e) L : ℝ))) := Finset.sum_le_sum fun e _ => h1 e
    _ = X * (1 - y / 2 * (L.map fun p => cutW w p.2).sum) := h2
    _ ≤ X * (L.map fun p => 1 - b p).prod := mul_le_mul_of_nonneg_left h3 hX0
    _ = K * (L.map (endCost ((1 - lam * pPrime q / 4) * G))).prod := by rw [hX, mul_assoc, h5]

/-! ## Many random edges -/

theorem forgetFactor_bounds (hq : 1 < q) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ 1 - lam * pPrime q / 4 ∧ 1 - lam * pPrime q / 4 ≤ 1 := by
  have h0 := pPrime_pos hq
  have h1 := pPrime_le_one hq
  have h2 : 0 ≤ lam * pPrime q := mul_nonneg hl0 h0.le
  have h3 : lam * pPrime q ≤ 1 * 1 := mul_le_mul hl1 h1 h0.le zero_le_one
  exact ⟨by linarith, by linarith⟩

theorem mean_cost (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) (a : Config n) (t : ℕ) :
    ∀ L : List (SignedSet n), Apart L → meanOp q w t (partialState q L) a ≤
      (1 + signCost q) * (L.map (endCost (signCost q * (1 - lam * pPrime q / 4) ^ t))).prod := by
  have hr := signCost_pos hq
  induction t with
  | zero =>
    intro L hL
    rw [pow_zero, mul_one]
    exact partialState_le hq hL a
  | succ t ih =>
    intro L hL
    obtain ⟨G, hG⟩ : ∃ G, G = signCost q * (1 - lam * pPrime q / 4) ^ t := ⟨_, rfl⟩
    have hG0 : 0 ≤ G := by
      rw [hG]
      exact mul_nonneg hr.le (pow_nonneg (forgetFactor_bounds hq hl0 hl1).1 t)
    have hsucc : signCost q * (1 - lam * pPrime q / 4) ^ (t + 1) = (1 - lam * pPrime q / 4) * G := by
      rw [hG, pow_succ]
      ring
    have H : ∀ L' : List (SignedSet n), Apart L' →
        ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ meanOp q w t) (partialState q L') ≤
          (1 + signCost q) * (L'.map (endCost G)).prod := by
      intro L' hL'
      rw [hG]
      exact ih L' hL'
    have h1 := forget_step hq hw0 hw1 hl0 hl1 hcut (by linarith : 0 ≤ 1 + signCost q) hG0 H hL
    have h2 := map_avgGate ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ meanOp q w t) q w (partialState q L)
    rw [hsucc]
    exact (le_of_eq h2).trans h1

/-- **Labels forget the start** (Lemma 1 of `r4_labels.md`, random edges). -/
theorem good_mean (hq : 1 < q) (hw0 : ∀ e, 0 ≤ w e) (hw1 : ∑ e, w e = 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcut : ∀ A : Finset (Fin n), A ≠ ∅ → A ≠ univ → lam ≤ cutW w A) (a : Config n) {t : ℕ} {ε : ℝ}
    (hε : signCost q * (1 - lam * pPrime q / 4) ^ t ≤ ε) :
    Good q ε (1 + signCost q) ((LinearMap.proj a : (Config n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ meanOp q w t) where
  nonneg f hf := meanOp_nonneg hq hw0 t f hf a
  bound L hL := by
    have h0 : 0 ≤ signCost q * (1 - lam * pPrime q / 4) ^ t :=
      mul_nonneg (signCost_pos hq).le (pow_nonneg (forgetFactor_bounds hq hl0 hl1).1 t)
    have h1 := mean_cost hq hw0 hw1 hl0 hl1 hcut a t L hL
    exact h1.trans (mul_le_mul_of_nonneg_left (prod_endCost_le h0 hε L) (by linarith [signCost_pos hq]))

end BlockEquilibration.Collision.LooseMean

end
