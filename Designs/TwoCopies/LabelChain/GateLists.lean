import Designs.TwoCopies.ConnectedBlocks.GateOnCharacters

/-!
# Lists of disjoint gates acting on functions of the labels

The kernel `schedKernel` of a gate list acts on functions of the labels by `f ↦ schedKernel r R *ᵥ f`. This file has
the facts about this action that a coupling of two label strings needs.

## Main results

* `gate_mulVec`: a gate leaves its two labels alone or flips both, with explicit probabilities `coin`.
* `sched_mulVec_mono_on`: the value at `x` depends only on strings that agree with `x` off the gates.
* `sched_mulVec_flip`: a flip of two labels that no gate touches commutes with the gates.
* `sched_mulVec_relabel`: relabelling the sites.
* `sched_mulVec_sq`: for disjoint gates, the second moment of the sum of the labels on the gates.
* `schedKernel_perm`: disjoint gates can be reordered.
-/

open Finset Matrix

noncomputable section

namespace BlockEquilibration

variable {n : ℕ} {r : ℝ}

/-- The probability that a gate leaves the labels `b`, `c` alone. -/
def coin (r : ℝ) (b c : Bool) : ℝ := (1 + eta r * (spin b + spin c) / 2) / 2

theorem coin_add_not (r : ℝ) (b c : Bool) : coin r b c + coin r (!b) (!c) = 1 := by
  simp only [coin, spin_not]
  ring

theorem eta_mem (hr : 1 < r) : 0 < eta r ∧ eta r < 1 := by
  refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 ?_⟩
  nlinarith [sq_pos_of_pos (sub_pos.2 hr)]

theorem coin_nonneg (hr : 1 < r) (b c : Bool) : 0 ≤ coin r b c := by
  obtain ⟨h0, h1⟩ := eta_mem hr
  cases b <;> cases c <;> simp only [coin, spin, Bool.false_eq_true, ite_true, ite_false] <;> linarith

/-- The action of one gate on functions. -/
theorem gate_mulVec (hr : 1 < r) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    (gateKernel r e *ᵥ f) x =
      coin r (x e.fst) (x e.snd) * f x + coin r (!x e.fst) (!x e.snd) * f (e.flip x) := by
  have hR : 0 < ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW r (x i) :=
    Finset.prod_pos fun i _ => siteW_pos hr (x i)
  have hw : (gateKernel r e *ᵥ f) x = piWeight r x / (piWeight r x + piWeight r (e.flip x)) * f x +
      piWeight r (e.flip x) / (piWeight r x + piWeight r (e.flip x)) * f (e.flip x) := by
    simp only [Matrix.mulVec, dotProduct, gateKernel, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h0 : r ≠ 0 := by linarith
  have h1 : r ^ 2 + 1 ≠ 0 := by positivity
  rw [hw, piWeight_split r e x, piWeight_split_flip r e x]
  generalize ∏ i ∈ ((univ : Finset (Fin n)).erase e.fst).erase e.snd, siteW r (x i) = R at hR
  have hc : ∀ b c : Bool, siteW r b * siteW r c * R / (siteW r b * siteW r c * R + siteW r (!b) * siteW r (!c) * R) =
      coin r b c := by
    intro b c
    have hden : siteW r b * siteW r c * R + siteW r (!b) * siteW r (!c) * R ≠ 0 := by
      have := siteW_pos hr b
      have := siteW_pos hr c
      have := siteW_pos hr (!b)
      have := siteW_pos hr (!c)
      positivity
    rw [div_eq_iff hden]
    cases b <;> cases c <;>
      simp only [siteW_true hr, siteW_false hr, coin, eta, spin, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false] <;> field_simp <;> ring
  have h2 := hc (!x e.fst) (!x e.snd)
  rw [Bool.not_not, Bool.not_not, add_comm] at h2
  rw [hc, h2]

theorem sched_nil_mulVec (f : Config n → ℝ) : schedKernel r [] *ᵥ f = f := by
  simp [schedKernel]

theorem sched_cons_mulVec (e : Gate n) (R : List (Gate n)) (f : Config n → ℝ) :
    schedKernel r (e :: R) *ᵥ f = gateKernel r e *ᵥ (schedKernel r R *ᵥ f) := by
  rw [Matrix.mulVec_mulVec]
  simp [schedKernel]

/-- The gate `e` does not act on the site `i`. -/
def Gate.Avoids (e : Gate n) (i : Fin n) : Prop := i ≠ e.fst ∧ i ≠ e.snd

theorem Gate.Avoids.flip_apply {e : Gate n} {i : Fin n} (h : e.Avoids i) (x : Config n) : e.flip x i = x i := by
  simp [Gate.flip, h.1, h.2]

/-- Monotonicity; only the strings that agree with `x` off the gates matter. -/
theorem sched_mulVec_mono_on (hr : 1 < r) (R : List (Gate n)) {f g : Config n → ℝ} (x : Config n)
    (h : ∀ z, (∀ i, (∀ e ∈ R, e.Avoids i) → z i = x i) → f z ≤ g z) :
    (schedKernel r R *ᵥ f) x ≤ (schedKernel r R *ᵥ g) x := by
  induction R generalizing x with
  | nil =>
    rw [sched_nil_mulVec, sched_nil_mulVec]
    exact h x fun _ _ => rfl
  | cons e R ih =>
    rw [sched_cons_mulVec, sched_cons_mulVec, gate_mulVec hr, gate_mulVec hr]
    refine add_le_add (mul_le_mul_of_nonneg_left (ih x fun z hz => h z fun i hi => ?_) (coin_nonneg hr _ _))
      (mul_le_mul_of_nonneg_left (ih _ fun z hz => h z fun i hi => ?_) (coin_nonneg hr _ _))
    · exact hz i fun e' he' => hi e' (List.mem_cons_of_mem _ he')
    · rw [hz i fun e' he' => hi e' (List.mem_cons_of_mem _ he')]
      exact (hi e List.mem_cons_self).flip_apply x

theorem sched_mulVec_const (hr : 1 < r) (R : List (Gate n)) (c : ℝ) (x : Config n) :
    (schedKernel r R *ᵥ fun _ => c) x = c := by
  induction R generalizing x with
  | nil => rw [sched_nil_mulVec]
  | cons e R ih =>
    rw [sched_cons_mulVec, gate_mulVec hr, ih, ih, ← add_mul, coin_add_not, one_mul]

theorem flip_comm {d e : Gate n} (x : Config n) (h1 : e.Avoids d.fst) (h2 : e.Avoids d.snd) :
    e.flip (d.flip x) = d.flip (e.flip x) := by
  funext i
  by_cases hd : i = d.fst ∨ i = d.snd
  · have he : e.Avoids i := by rcases hd with rfl | rfl <;> assumption
    rw [he.flip_apply]
    simp only [Gate.flip, ite_eq_left hd, ite_eq_right (not_or.2 he)]
  · have hd' : d.Avoids i := not_or.1 hd
    rw [hd'.flip_apply]
    simp only [Gate.flip, ite_eq_right hd]

theorem Gate.Avoids.symm_of {d e : Gate n} (h1 : e.Avoids d.fst) (h2 : e.Avoids d.snd) :
    d.Avoids e.fst ∧ d.Avoids e.snd :=
  ⟨⟨h1.1.symm, h2.1.symm⟩, ⟨h1.2.symm, h2.2.symm⟩⟩

/-- A flip of two labels that no gate touches commutes with the gates. -/
theorem sched_mulVec_flip (hr : 1 < r) (R : List (Gate n)) (d : Gate n)
    (hd : ∀ e ∈ R, e.Avoids d.fst ∧ e.Avoids d.snd) (f : Config n → ℝ) (x : Config n) :
    (schedKernel r R *ᵥ fun z => f (d.flip z)) x = (schedKernel r R *ᵥ f) (d.flip x) := by
  induction R generalizing x with
  | nil => rw [sched_nil_mulVec, sched_nil_mulVec]
  | cons e R ih =>
    obtain ⟨h1, h2⟩ := hd e List.mem_cons_self
    obtain ⟨h3, h4⟩ := h1.symm_of h2
    have ih' := ih fun e' he' => hd e' (List.mem_cons_of_mem _ he')
    rw [sched_cons_mulVec, sched_cons_mulVec, gate_mulVec hr, gate_mulVec hr, ih', ih', h3.flip_apply, h4.flip_apply,
      flip_comm x h1 h2]

/-- The gate `e` with its sites relabelled by `τ`. -/
def Gate.relabel (τ : Equiv.Perm (Fin n)) (e : Gate n) : Gate n := ⟨τ e.fst, τ e.snd, fun h => e.ne (τ.injective h)⟩

/-- Relabelling the sites. -/
theorem sched_mulVec_relabel (hr : 1 < r) (τ : Equiv.Perm (Fin n)) (R : List (Gate n)) (f : Config n → ℝ)
    (x : Config n) :
    (schedKernel r R *ᵥ f) (x ∘ τ) = (schedKernel r (R.map (Gate.relabel τ)) *ᵥ fun z => f (z ∘ τ)) x := by
  induction R generalizing x with
  | nil => rw [List.map_nil, sched_nil_mulVec, sched_nil_mulVec]
  | cons e R ih =>
    have h : e.flip (x ∘ τ) = (e.relabel τ).flip x ∘ τ := by
      funext i
      simp only [Gate.flip, Gate.relabel, Function.comp_apply, τ.injective.eq_iff]
    rw [List.map_cons, sched_cons_mulVec, sched_cons_mulVec, gate_mulVec hr, gate_mulVec hr, h, ih, ih]
    rfl

/-- The average over a gate does not see whether the two labels were flipped before. -/
theorem gate_mulVec_flip (hr : 1 < r) (e : Gate n) (f : Config n → ℝ) (x : Config n) :
    (gateKernel r e *ᵥ f) (e.flip x) = (gateKernel r e *ᵥ f) x := by
  rw [gate_mulVec hr, gate_mulVec hr, flip_fst, flip_snd, flip_flip, Bool.not_not, Bool.not_not, add_comm]

/-! ## The second moment of the sum of the labels -/

/-- The sum of the labels on the gates of `R`. -/
def spinOn (R : List (Gate n)) (x : Config n) : ℝ := (R.map fun e => spin (x e.fst) + spin (x e.snd)).sum

/-- Twice the number of gates of `R` with equal labels. -/
def eqOn (R : List (Gate n)) (x : Config n) : ℝ := (R.map fun e => 1 + spin (x e.fst) * spin (x e.snd)).sum

/-- Two gates without a common site. -/
def Gate.Disj (d e : Gate n) : Prop := e.Avoids d.fst ∧ e.Avoids d.snd

theorem Gate.Disj.symm {d e : Gate n} (h : d.Disj e) : e.Disj d := h.1.symm_of h.2

theorem eqOn_congr {R : List (Gate n)} {x y : Config n} (h : ∀ e ∈ R, x e.fst = y e.fst ∧ x e.snd = y e.snd) :
    eqOn R x = eqOn R y := by
  unfold eqOn
  congr 1
  exact List.map_congr_left fun e he => by rw [(h e he).1, (h e he).2]

theorem spinOn_congr {R : List (Gate n)} {x y : Config n} (h : ∀ e ∈ R, x e.fst = y e.fst ∧ x e.snd = y e.snd) :
    spinOn R x = spinOn R y := by
  unfold spinOn
  congr 1
  exact List.map_congr_left fun e he => by rw [(h e he).1, (h e he).2]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

/-- For disjoint gates the sum of the labels on the gates has mean `η · eqOn` and variance `2 (1 - η²) · eqOn`. -/
theorem sched_mulVec_sq (hr : 1 < r) (R : List (Gate n)) (hR : R.Pairwise Gate.Disj) (c : ℝ) (x : Config n) :
    (schedKernel r R *ᵥ fun z => (c + spinOn R z) ^ 2) x =
      (c + eta r * eqOn R x) ^ 2 + 2 * (1 - eta r ^ 2) * eqOn R x := by
  induction R generalizing c x with
  | nil => simp [sched_nil_mulVec, spinOn, eqOn]
  | cons e R ih =>
    rw [List.pairwise_cons] at hR
    obtain ⟨he, hR⟩ := hR
    -- on strings that agree with `y` off `R`, the labels of `e` are those of `y`
    have key : ∀ y : Config n, (schedKernel r R *ᵥ fun z => (c + spinOn (e :: R) z) ^ 2) y =
        (c + (spin (y e.fst) + spin (y e.snd)) + eta r * eqOn R y) ^ 2 + 2 * (1 - eta r ^ 2) * eqOn R y := by
      intro y
      rw [← ih hR]
      have hz : ∀ z : Config n, (∀ i, (∀ e' ∈ R, e'.Avoids i) → z i = y i) →
          (c + spinOn (e :: R) z) ^ 2 = (c + (spin (y e.fst) + spin (y e.snd)) + spinOn R z) ^ 2 := by
        intro z hz
        have h1 := hz e.fst fun e' he' => (he e' he').1
        have h2 := hz e.snd fun e' he' => (he e' he').2
        simp only [spinOn, List.map_cons, List.sum_cons, h1, h2]
        ring
      exact le_antisymm (sched_mulVec_mono_on hr R y fun z h => (hz z h).le)
        (sched_mulVec_mono_on hr R y fun z h => (hz z h).ge)
    have hfl : eqOn R (e.flip x) = eqOn R x := eqOn_congr fun e' he' =>
      ⟨(he e' he').symm.1.flip_apply x, (he e' he').symm.2.flip_apply x⟩
    rw [sched_cons_mulVec, gate_mulVec hr, key, key, hfl, flip_fst, flip_snd]
    simp only [eqOn, List.map_cons, List.sum_cons]
    cases x e.fst <;> cases x e.snd <;>
      simp only [coin, spin, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] <;> ring

/-! ## Order of the gates -/

theorem gateKernel_comm (hr : 1 < r) {d e : Gate n} (h : d.Disj e) :
    gateKernel r d * gateKernel r e = gateKernel r e * gateKernel r d := by
  refine Matrix.mulVec_injective (funext fun f => funext fun x => ?_)
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h1.symm_of h2
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [gate_mulVec hr, h1.flip_apply, h2.flip_apply, h3.flip_apply, h4.flip_apply, flip_comm x h1 h2]
  ring

/-- Disjoint gates can be reordered. -/
theorem schedKernel_perm (hr : 1 < r) {R R' : List (Gate n)} (hp : R.Perm R') (hR : R.Pairwise Gate.Disj) :
    schedKernel r R = schedKernel r R' := by
  unfold schedKernel
  refine (hp.map _).prod_eq' ?_
  rw [List.pairwise_map]
  exact hR.imp fun h => gateKernel_comm hr h

/-- The order of the two sites of a gate does not matter. -/
theorem gateKernel_symm (r : ℝ) {i j : Fin n} (h : i ≠ j) (h' : j ≠ i) :
    gateKernel r ⟨i, j, h⟩ = gateKernel r ⟨j, i, h'⟩ := by
  have e : ∀ x : Config n, Gate.flip ⟨i, j, h⟩ x = Gate.flip ⟨j, i, h'⟩ x := fun x => by
    funext k
    simp only [Gate.flip, or_comm]
  funext x y
  simp only [gateKernel, e]

end BlockEquilibration
