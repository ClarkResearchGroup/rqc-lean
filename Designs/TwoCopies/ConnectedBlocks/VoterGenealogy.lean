import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters

/-!
# The voter genealogy (Step 2 of the sketch)

A directed gate `(u, v)` means `u ← v`. Lists of directed gates are in processing order, which is
the reverse of firing order.
-/

open Finset

noncomputable section

namespace BlockEquilibration

variable {n : ℕ}

/-- Final labels `ℓ_m`, starting from labels `l`. -/
def labels : List (Fin n × Fin n) → (Fin n → Fin n) → Fin n → Fin n
  | [], l => l
  | e :: D, l => labels D (l ∘ relabel e.1 e.2)

/-- Genealogy edges `h_r`, starting from labels `l`. -/
def edgeAt : (D : List (Fin n × Fin n)) → (Fin n → Fin n) → Fin D.length → Fin n × Fin n
  | [], _, i => i.elim0
  | e :: _, l, ⟨0, _⟩ => (l e.1, l e.2)
  | e :: D, l, ⟨i + 1, h⟩ => edgeAt D (l ∘ relabel e.1 e.2) ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- Average of `Φ` over the orientations of `R`. -/
def avgDir : List (Gate n) → (List (Fin n × Fin n) → ℝ) → ℝ
  | [], Φ => Φ []
  | e :: R, Φ => (avgDir R (fun D => Φ ((e.fst, e.snd) :: D)) +
      avgDir R (fun D => Φ ((e.snd, e.fst) :: D))) / 2

/-- `D` is an orientation of `R`. -/
def Oriented (R : List (Gate n)) (D : List (Fin n × Fin n)) : Prop :=
  List.Forall₂ (fun e d => d = (e.fst, e.snd) ∨ d = (e.snd, e.fst)) R D

theorem avgDir_mono {R : List (Gate n)} {Φ Ψ : List (Fin n × Fin n) → ℝ}
    (h : ∀ D, Oriented R D → Φ D ≤ Ψ D) : avgDir R Φ ≤ avgDir R Ψ := by
  induction R generalizing Φ Ψ with
  | nil => exact h [] List.Forall₂.nil
  | cons e R ih =>
    refine div_le_div_of_nonneg_right (add_le_add (ih ?_) (ih ?_)) (by norm_num)
    · exact fun D hD => h _ (List.Forall₂.cons (Or.inl rfl) hD)
    · exact fun D hD => h _ (List.Forall₂.cons (Or.inr rfl) hD)

theorem avgDir_congr {R : List (Gate n)} {Φ Ψ : List (Fin n × Fin n) → ℝ}
    (h : ∀ D, Oriented R D → Φ D = Ψ D) : avgDir R Φ = avgDir R Ψ :=
  le_antisymm (avgDir_mono fun D hD => (h D hD).le) (avgDir_mono fun D hD => (h D hD).ge)

private theorem avgDir_const_mul (R : List (Gate n)) (c : ℝ) (Φ : List (Fin n × Fin n) → ℝ) :
    avgDir R (fun D => c * Φ D) = c * avgDir R Φ := by
  induction R generalizing Φ with
  | nil => rfl
  | cons e R ih =>
    simp only [avgDir]
    rw [ih, ih]
    ring

private theorem avgDir_sum {ι : Type*} (s : Finset ι) (R : List (Gate n))
    (Φ : ι → List (Fin n × Fin n) → ℝ) :
    avgDir R (fun D => ∑ t ∈ s, Φ t D) = ∑ t ∈ s, avgDir R (Φ t) := by
  induction R generalizing Φ with
  | nil => rfl
  | cons e R ih =>
    simp only [avgDir]
    rw [ih, ih, ← Finset.sum_add_distrib, Finset.sum_div]

/-- The fields `ζ_a = τ_a ∏_{x : ℓ(x) = a} σ_x`. -/
def zeta (l : Fin n → Fin n) (σ τ : Config n) (a : Fin n) : ℝ :=
  spin (τ a) * ∏ x with l x = a, spin (σ x)

theorem zeta_sq (l : Fin n → Fin n) (σ τ : Config n) (a : Fin n) :
    zeta l σ τ a = 1 ∨ zeta l σ τ a = -1 := by
  have hs : ∀ b : Bool, spin b = 1 ∨ spin b = -1 := by
    intro b; cases b <;> simp [spin]
  have hp : ∀ s : Finset (Fin n), (∏ x ∈ s, spin (σ x)) = 1 ∨ (∏ x ∈ s, spin (σ x)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb]
      rcases hs (σ b) with h | h <;> rcases ih with h' | h' <;> simp [h, h']
  unfold zeta
  rcases hs (τ a) with h | h <;> rcases hp (univ.filter fun x => l x = a) with h' | h' <;>
    simp [h, h']

/-- The Ising partition function `Z_d(σ, τ)`. -/
def ZFun (η : ℝ) (D : List (Fin n × Fin n)) (σ τ : Config n) : ℝ :=
  ∑ T : Finset (Fin n), (∏ i, if Crosses T (edgeAt D id i) then η else 1) *
    ∏ a ∈ T, zeta (labels D id) σ τ a

private theorem prod_edgeAt_cons (w : Fin n × Fin n → ℝ) (u v : Fin n)
    (D : List (Fin n × Fin n)) (l : Fin n → Fin n) :
    ∏ i, w (edgeAt ((u, v) :: D) l i) =
      w (l u, l v) * ∏ i, w (edgeAt D (l ∘ relabel u v) i) := by
  change ∏ i : Fin (D.length + 1), w (edgeAt ((u, v) :: D) l i) = _
  rw [Fin.prod_univ_succ]
  rfl

private theorem crosses_comm (T : Finset (Fin n)) (a b : Fin n) :
    Crosses T (a, b) ↔ Crosses T (b, a) := by
  unfold Crosses; simp only; tauto

private theorem weight_cons (η : ℝ) (T : Finset (Fin n)) (u v : Fin n)
    (D : List (Fin n × Fin n)) (l : Fin n → Fin n) (x : Config n) :
    (∏ i, if Crosses T (edgeAt ((u, v) :: D) l i) then η else 1) *
        charF (univ.filter fun i => labels ((u, v) :: D) l i ∈ T) x =
      (if Crosses T (l u, l v) then η else 1) *
        ((∏ i, if Crosses T (edgeAt D (l ∘ relabel u v) i) then η else 1) *
          charF (univ.filter fun i => labels D (l ∘ relabel u v) i ∈ T) x) := by
  rw [prod_edgeAt_cons (fun h => if Crosses T h then η else 1), mul_assoc]
  rfl

private theorem sched_nil (q : ℝ) : schedKernel q ([] : List (Gate n)) = 1 := by
  simp [schedKernel]

private theorem sched_cons (q : ℝ) (f : Gate n) (R : List (Gate n)) :
    schedKernel q (f :: R).reverse = schedKernel q R.reverse * gateKernel q f := by
  simp [schedKernel, List.prod_append]

private theorem pullback_filter (T : Finset (Fin n)) (l : Fin n → Fin n) (u v : Fin n) :
    pullback (univ.filter fun i => l i ∈ T) u v = univ.filter fun i => (l ∘ relabel u v) i ∈ T := by
  ext i; simp [pullback]

private theorem crosses_filter (T : Finset (Fin n)) (l : Fin n → Fin n) (u v : Fin n) :
    Crosses (univ.filter fun i => l i ∈ T) (u, v) ↔ Crosses T (l u, l v) := by
  simp [Crosses]

/-- A schedule acts on characters through the voter genealogy. -/
private theorem mulVec_char {q : ℝ} (hq : 1 < q) (R : List (Gate n)) (l : Fin n → Fin n)
    (T : Finset (Fin n)) (x : Config n) :
    (schedKernel q R.reverse).mulVec (charF (univ.filter fun i => l i ∈ T)) x =
      avgDir R (fun D => (∏ i, if Crosses T (edgeAt D l i) then eta q else 1) *
        charF (univ.filter fun i => labels D l i ∈ T) x) := by
  induction R generalizing l with
  | nil =>
    simp [sched_nil, avgDir, labels]
    rfl
  | cons f R ih =>
    set w : ℝ := if Crosses T (l f.fst, l f.snd) then eta q else 1 with hw
    have hP : (gateKernel q f).mulVec (charF (univ.filter fun i => l i ∈ T)) =
        (w / 2) • (charF (univ.filter fun i => (l ∘ relabel f.fst f.snd) i ∈ T) +
          charF (univ.filter fun i => (l ∘ relabel f.snd f.fst) i ∈ T)) := by
      funext y
      rw [gate_char hq, pullback_filter, pullback_filter]
      simp only [crosses_filter, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hw]
      ring
    rw [sched_cons, ← Matrix.mulVec_mulVec, hP, Matrix.mulVec_smul, Matrix.mulVec_add]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [ih, ih]
    simp only [avgDir, weight_cons]
    rw [avgDir_const_mul, avgDir_const_mul]
    have hc : (if Crosses T (l f.snd, l f.fst) then eta q else 1) = w := by
      simp only [hw, crosses_comm T (l f.snd) (l f.fst)]
    rw [hc]
    ring

private theorem prod_zeta (l : Fin n → Fin n) (σ τ : Config n) (T : Finset (Fin n)) :
    ∏ a ∈ T, zeta l σ τ a = charF T τ * charF (univ.filter fun i => l i ∈ T) σ := by
  unfold zeta charF
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ.filter fun i => l i ∈ T) (t := T) (g := l)
    (fun i hi => (Finset.mem_filter.mp hi).2)]
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ ha, h⟩, fun h => h.2⟩

/-- Equation (ising) of the sketch. -/
theorem voter_identity {q : ℝ} (hq : 1 < q) (S : List (Gate n)) (σ τ : Config n) :
    (2 : ℝ) ^ n * schedKernel q S σ τ = avgDir S.reverse (fun D => ZFun (eta q) D σ τ) := by
  have h1 : (2 : ℝ) ^ n * schedKernel q S σ τ =
      ∑ T : Finset (Fin n), charF T τ * (schedKernel q S).mulVec (charF T) σ := by
    calc (2 : ℝ) ^ n * schedKernel q S σ τ
        = ∑ y, schedKernel q S σ y * ((2 : ℝ) ^ n * if y = τ then 1 else 0) := by
          simp [mul_ite, Finset.sum_ite_eq']
          ring
      _ = ∑ y, schedKernel q S σ y * ∑ T : Finset (Fin n), charF T τ * charF T y := by
          simp only [indicator_expansion]
      _ = _ := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun y _ => ?_
          ring
  have key : ∀ T : Finset (Fin n), (schedKernel q S).mulVec (charF T) σ =
      avgDir S.reverse (fun D => (∏ i, if Crosses T (edgeAt D id i) then eta q else 1) *
        charF (univ.filter fun i => labels D id i ∈ T) σ) := by
    intro T
    have h := mulVec_char hq S.reverse id T σ
    simpa using h
  rw [h1]
  simp only [key, ← avgDir_const_mul]
  rw [← avgDir_sum]
  refine avgDir_congr fun D _ => ?_
  unfold ZFun
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [prod_zeta]
  ring

end BlockEquilibration
