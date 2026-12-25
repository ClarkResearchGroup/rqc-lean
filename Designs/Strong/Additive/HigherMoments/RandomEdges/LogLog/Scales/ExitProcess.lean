import Designs.Strong.Additive.HigherMoments.RandomEdges.Step7SetProcess.Process

/-!
# The set process with exits: the operator and its finite resolvent sums

`Q` (`Designs/Strong/Additive/HigherMoments/RandomEdges/Step7SetProcess/Process.lean`) moves a set of sites along all
its boundary edges. Here only the boundary pairs with `inner p` are used, only successors with `act A` are kept, and
every other move is dropped:

  `Qs φ s = (1 − |∂A|/E) φ s + λ/(2E) ∑_{p ∈ ∂A, inner p} (𝟙[act] φ (minus s p) + 𝟙[act] φ (plus s p))`.

`gsum σ m = ∑_{r < m} ω^r Qs^r σ` is defined by recursion on `m`, so that every bound is an induction on `m`. Used in
`ExitLoad.lean`.

## Main results

* `Qs`, `gsum`, `StepInv` (a set of states closed under the kept moves).
* `Qs_add`, `Qs_const_mul`, `Qs_sum`, `Qs_mono`, `Qs_nonneg`, `Qs_le_Q` (comparison with `Q`).
* `gsum_shift`: `σ + ω · gsum (Qs σ) m = gsum σ (m + 1)`.
* `gsum_add`, `gsum_const_mul`, `gsum_sum`, `gsum_mono`, `gsum_nonneg`, `gsum_congr`, `gsum_mono_steps`, `gsum_mono_om`.
* `gsum_le_of_super_add`: if `σ + ω Qs W ≤ W + τ` on an invariant set and `W ≥ 0` there, then
  `gsum σ m ≤ W + gsum τ m` there. `gsum_le_of_super` is the case `τ = 0`.
* `le_gsum_of_rec`: a sequence with `F 0 ≤ 0` and `F (m + 1) ≤ σ + ω Qs (F m)` is at most `gsum σ m`.
-/

noncomputable section

namespace StrongKDesign.ScaleChain

open Finset SetChain

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- The set `I` of states is closed under the moves that `Qs` keeps. -/
def StepInv (inner : V × V → Prop) (act : Finset V → Prop) (I : State V → Prop) : Prop :=
  ∀ s, I s → ∀ p ∈ bd G s.1, inner p →
    (act (minus s p).1 → I (minus s p)) ∧ (act (plus s p).1 → I (plus s p))

variable (inner : V × V → Prop) [DecidablePred inner] (act : Finset V → Prop) [DecidablePred act]

/-- The operator with exits: steps only along inner edges and only to active sets. -/
def Qs (lam E : ℝ) (φ : State V → ℝ) (s : State V) : ℝ :=
  (1 - (bd G s.1).card / E) * φ s + lam / (2 * E) * ∑ p ∈ (bd G s.1).filter inner,
    ((if act (minus s p).1 then φ (minus s p) else 0) + (if act (plus s p).1 then φ (plus s p) else 0))

/-- `gsum σ m = ∑_{r < m} ω^r Qs^r σ`, by recursion. -/
def gsum (lam E om : ℝ) (σ : State V → ℝ) : ℕ → State V → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun s => σ s + om * Qs G inner act lam E (gsum lam E om σ m) s

variable {G inner act}

/-! ## The operator -/

theorem Qs_add (lam E : ℝ) (φ ψ : State V → ℝ) (s : State V) :
    Qs G inner act lam E (fun t => φ t + ψ t) s = Qs G inner act lam E φ s + Qs G inner act lam E ψ s := by
  have h : ∀ p ∈ (bd G s.1).filter inner,
      ((if act (minus s p).1 then φ (minus s p) + ψ (minus s p) else 0) +
        (if act (plus s p).1 then φ (plus s p) + ψ (plus s p) else 0)) =
      ((if act (minus s p).1 then φ (minus s p) else 0) + (if act (plus s p).1 then φ (plus s p) else 0)) +
      ((if act (minus s p).1 then ψ (minus s p) else 0) + (if act (plus s p).1 then ψ (plus s p) else 0)) :=
    fun p _ => by split_ifs <;> ring
  rw [Qs, Qs, Qs, sum_congr rfl h, sum_add_distrib]
  ring

theorem Qs_const_mul (lam E c : ℝ) (φ : State V → ℝ) (s : State V) :
    Qs G inner act lam E (fun t => c * φ t) s = c * Qs G inner act lam E φ s := by
  have h : ∀ p ∈ (bd G s.1).filter inner,
      ((if act (minus s p).1 then c * φ (minus s p) else 0) +
        (if act (plus s p).1 then c * φ (plus s p) else 0)) =
      c * ((if act (minus s p).1 then φ (minus s p) else 0) + (if act (plus s p).1 then φ (plus s p) else 0)) :=
    fun p _ => by split_ifs <;> ring
  rw [Qs, Qs, sum_congr rfl h, ← mul_sum]
  ring

theorem Qs_zero (lam E : ℝ) (s : State V) : Qs G inner act lam E (fun _ => 0) s = 0 := by
  simp [Qs]

theorem Qs_sum {ι : Type*} (S : Finset ι) (lam E : ℝ) (φ : ι → State V → ℝ) (s : State V) :
    Qs G inner act lam E (fun t => ∑ i ∈ S, φ i t) s = ∑ i ∈ S, Qs G inner act lam E (φ i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Qs_zero lam E s
  | insert i S hi ih =>
    simp only [sum_insert hi]
    rw [Qs_add, ih]

/-- Monotonicity at a state, using only the kept successors. -/
theorem Qs_mono {lam E : ℝ} (hlam : 0 ≤ lam) (hE : 0 < E) {s : State V} (hBE : ((bd G s.1).card : ℝ) ≤ E)
    {φ ψ : State V → ℝ} (h0 : φ s ≤ ψ s)
    (hm : ∀ p ∈ bd G s.1, inner p → act (minus s p).1 → φ (minus s p) ≤ ψ (minus s p))
    (hp : ∀ p ∈ bd G s.1, inner p → act (plus s p).1 → φ (plus s p) ≤ ψ (plus s p)) :
    Qs G inner act lam E φ s ≤ Qs G inner act lam E ψ s := by
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hcoef : 0 ≤ 1 - ((bd G s.1).card : ℝ) / E := by
    rw [sub_nonneg, div_le_one hE]; exact hBE
  refine add_le_add (mul_le_mul_of_nonneg_left h0 hcoef) (mul_le_mul_of_nonneg_left ?_ hc)
  refine sum_le_sum fun p hp' => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hp'
  refine add_le_add ?_ ?_
  · split_ifs with h
    · exact hm p h1 h2 h
    · exact le_rfl
  · split_ifs with h
    · exact hp p h1 h2 h
    · exact le_rfl

/-- Monotonicity on an invariant set of states. -/
theorem Qs_mono_inv {lam E : ℝ} (hlam : 0 ≤ lam) (hE : 0 < E) (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E)
    {I : State V → Prop} (hI : StepInv G inner act I) {φ ψ : State V → ℝ} (h : ∀ s, I s → φ s ≤ ψ s)
    {s : State V} (hs : I s) : Qs G inner act lam E φ s ≤ Qs G inner act lam E ψ s :=
  Qs_mono hlam hE (hEb _) (h s hs) (fun p hp hi ha => h _ ((hI s hs p hp hi).1 ha))
    (fun p hp hi ha => h _ ((hI s hs p hp hi).2 ha))

theorem Qs_nonneg {lam E : ℝ} (hlam : 0 ≤ lam) (hE : 0 < E) (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E)
    {I : State V → Prop} (hI : StepInv G inner act I) {φ : State V → ℝ} (h : ∀ s, I s → 0 ≤ φ s)
    {s : State V} (hs : I s) : 0 ≤ Qs G inner act lam E φ s := by
  have := Qs_mono_inv hlam hE hEb hI (φ := fun _ => 0) h hs
  rwa [Qs_zero] at this

/-- `Qs` keeps fewer moves than `Q`. -/
theorem Qs_le_Q {lam E : ℝ} {L : ℕ} (hlam : 0 ≤ lam) (hE : 0 < E) (hact : ∀ A, act A → 1 ≤ A.card ∧ A.card < L)
    {φ : State V → ℝ} (hφ : ∀ s, 0 ≤ φ s) (s : State V) : Qs G inner act lam E φ s ≤ Q G lam E L φ s := by
  have hc : 0 ≤ lam / (2 * E) := div_nonneg hlam (by linarith)
  have hite : ∀ t : State V, (if act t.1 then φ t else 0) ≤ ind L t.1 * φ t := by
    intro t
    split_ifs with h
    · rw [ind, ite_eq_left (hact _ h), one_mul]
    · exact mul_nonneg (ind_nonneg _ _) (hφ _)
  rw [Qs, Q_apply]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc)
  refine (sum_le_sum fun p _ => add_le_add (hite (minus s p)) (hite (plus s p))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
    add_nonneg (mul_nonneg (ind_nonneg _ _) (hφ _)) (mul_nonneg (ind_nonneg _ _) (hφ _))

/-! ## The resolvent sums: algebra -/

theorem gsum_zero (lam E om : ℝ) (σ : State V → ℝ) (s : State V) : gsum G inner act lam E om σ 0 s = 0 := rfl

theorem gsum_succ (lam E om : ℝ) (σ : State V → ℝ) (m : ℕ) (s : State V) :
    gsum G inner act lam E om σ (m + 1) s = σ s + om * Qs G inner act lam E (gsum G inner act lam E om σ m) s :=
  rfl

theorem gsum_add (lam E om : ℝ) (σ τ : State V → ℝ) (m : ℕ) (s : State V) :
    gsum G inner act lam E om (fun t => σ t + τ t) m s =
      gsum G inner act lam E om σ m s + gsum G inner act lam E om τ m s := by
  induction m generalizing s with
  | zero => simp [gsum_zero]
  | succ m ih =>
    rw [gsum_succ, gsum_succ, gsum_succ, funext ih, Qs_add]
    ring

theorem gsum_const_mul (lam E om c : ℝ) (σ : State V → ℝ) (m : ℕ) (s : State V) :
    gsum G inner act lam E om (fun t => c * σ t) m s = c * gsum G inner act lam E om σ m s := by
  induction m generalizing s with
  | zero => simp [gsum_zero]
  | succ m ih =>
    rw [gsum_succ, gsum_succ, funext ih, Qs_const_mul]
    ring

theorem gsum_zero_source (lam E om : ℝ) (m : ℕ) (s : State V) :
    gsum G inner act lam E om (fun _ => 0) m s = 0 := by
  have := gsum_const_mul (G := G) (inner := inner) (act := act) lam E om 0 (fun _ => 0) m s
  simpa using this

theorem gsum_sum {ι : Type*} (S : Finset ι) (lam E om : ℝ) (σ : ι → State V → ℝ) (m : ℕ) (s : State V) :
    gsum G inner act lam E om (fun t => ∑ i ∈ S, σ i t) m s = ∑ i ∈ S, gsum G inner act lam E om (σ i) m s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using gsum_zero_source lam E om m s
  | insert i S hi ih =>
    simp only [sum_insert hi]
    rw [gsum_add, ih]

/-- Splitting off the first step. -/
theorem gsum_shift (lam E om : ℝ) (σ : State V → ℝ) (m : ℕ) (s : State V) :
    σ s + om * gsum G inner act lam E om (Qs G inner act lam E σ) m s =
      gsum G inner act lam E om σ (m + 1) s := by
  induction m generalizing s with
  | zero =>
    have h : gsum G inner act lam E om σ 0 = fun _ => 0 := rfl
    rw [gsum_succ, h, Qs_zero, gsum_zero]
  | succ m ih =>
    rw [gsum_succ, gsum_succ _ _ _ _ (m + 1), ← funext ih, Qs_add, Qs_const_mul]

/-! ## The resolvent sums: order -/

section Order

variable {lam E om : ℝ} {I : State V → Prop}

/-- Comparison with a supersolution up to a further source `τ`. -/
theorem gsum_le_of_super_add (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ τ W : State V → ℝ}
    (hW0 : ∀ s, I s → 0 ≤ W s) (hW : ∀ s, I s → σ s + om * Qs G inner act lam E W s ≤ W s + τ s) (m : ℕ)
    {s : State V} (hs : I s) :
    gsum G inner act lam E om σ m s ≤ W s + gsum G inner act lam E om τ m s := by
  induction m generalizing s with
  | zero => rw [gsum_zero, gsum_zero, add_zero]; exact hW0 s hs
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_left (Qs_mono_inv hlam hE hEb hI (fun t ht => ih ht) hs) hom
    rw [Qs_add, mul_add] at h1
    have h2 := hW s hs
    rw [gsum_succ, gsum_succ]
    linarith

/-- Comparison with a supersolution on an invariant set `I` of states. -/
theorem gsum_le_of_super (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ W : State V → ℝ}
    (hW0 : ∀ s, I s → 0 ≤ W s) (hW : ∀ s, I s → σ s + om * Qs G inner act lam E W s ≤ W s) (m : ℕ)
    {s : State V} (hs : I s) : gsum G inner act lam E om σ m s ≤ W s := by
  have := gsum_le_of_super_add hlam hE hom hEb hI (τ := fun _ => 0) hW0 (fun t ht => by
    rw [add_zero]; exact hW t ht) m hs
  rwa [gsum_zero_source, add_zero] at this

/-- A sequence that satisfies the recursion of `gsum` as an inequality is at most `gsum`. -/
theorem le_gsum_of_rec (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ : State V → ℝ}
    {F : ℕ → State V → ℝ} (h0 : ∀ s, I s → F 0 s ≤ 0)
    (hF : ∀ m s, I s → F (m + 1) s ≤ σ s + om * Qs G inner act lam E (F m) s) (m : ℕ)
    {s : State V} (hs : I s) : F m s ≤ gsum G inner act lam E om σ m s := by
  induction m generalizing s with
  | zero => exact h0 s hs
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_left (Qs_mono_inv hlam hE hEb hI (fun t ht => ih ht) hs) hom
    rw [gsum_succ]
    linarith [hF m s hs]

/-- Monotonicity in the source, on an invariant set. -/
theorem gsum_mono (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ τ : State V → ℝ}
    (h : ∀ s, I s → σ s ≤ τ s) (m : ℕ) {s : State V} (hs : I s) :
    gsum G inner act lam E om σ m s ≤ gsum G inner act lam E om τ m s :=
  le_gsum_of_rec hlam hE hom hEb hI (F := gsum G inner act lam E om σ) (fun _ _ => le_rfl)
    (fun m t ht => by rw [gsum_succ]; linarith [h t ht]) m hs

theorem gsum_nonneg (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ : State V → ℝ}
    (h : ∀ s, I s → 0 ≤ σ s) (m : ℕ) {s : State V} (hs : I s) : 0 ≤ gsum G inner act lam E om σ m s := by
  have := gsum_mono (om := om) hlam hE hom hEb hI (σ := fun _ => 0) h m hs
  rwa [gsum_zero_source] at this

/-- `gsum` at a state of `I` depends only on the source on `I`. -/
theorem gsum_congr (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ τ : State V → ℝ}
    (h : ∀ s, I s → σ s = τ s) (m : ℕ) {s : State V} (hs : I s) :
    gsum G inner act lam E om σ m s = gsum G inner act lam E om τ m s :=
  le_antisymm (gsum_mono hlam hE hom hEb hI (fun t ht => (h t ht).le) m hs)
    (gsum_mono hlam hE hom hEb hI (fun t ht => (h t ht).ge) m hs)

theorem gsum_le_succ (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ : State V → ℝ}
    (h : ∀ s, I s → 0 ≤ σ s) (m : ℕ) {s : State V} (hs : I s) :
    gsum G inner act lam E om σ m s ≤ gsum G inner act lam E om σ (m + 1) s := by
  induction m generalizing s with
  | zero => rw [gsum_zero]; exact gsum_nonneg hlam hE hom hEb hI h 1 hs
  | succ m ih =>
    have h1 := mul_le_mul_of_nonneg_left (Qs_mono_inv hlam hE hEb hI (fun t ht => ih ht) hs) hom
    rw [gsum_succ _ _ _ _ m, gsum_succ _ _ _ _ (m + 1)]
    linarith

/-- Monotonicity in the number of steps, for a nonnegative source. -/
theorem gsum_mono_steps (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om)
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ : State V → ℝ}
    (h : ∀ s, I s → 0 ≤ σ s) {m m' : ℕ} (hm : m ≤ m') {s : State V} (hs : I s) :
    gsum G inner act lam E om σ m s ≤ gsum G inner act lam E om σ m' s :=
  monotone_nat_of_le_succ (f := fun m => gsum G inner act lam E om σ m s)
    (fun m => gsum_le_succ hlam hE hom hEb hI h m hs) hm

/-- Monotonicity in `ω`, for a nonnegative source. -/
theorem gsum_mono_om (hlam : 0 ≤ lam) (hE : 0 < E) (hom : 0 ≤ om) {om' : ℝ} (hom' : om ≤ om')
    (hEb : ∀ A : Finset V, ((bd G A).card : ℝ) ≤ E) (hI : StepInv G inner act I) {σ : State V → ℝ}
    (h : ∀ s, I s → 0 ≤ σ s) (m : ℕ) {s : State V} (hs : I s) :
    gsum G inner act lam E om σ m s ≤ gsum G inner act lam E om' σ m s := by
  refine le_gsum_of_rec hlam hE (hom.trans hom') hEb hI (F := gsum G inner act lam E om σ) (fun _ _ => le_rfl)
    (fun m t ht => ?_) m hs
  have h0 : 0 ≤ Qs G inner act lam E (gsum G inner act lam E om σ m) t :=
    Qs_nonneg hlam hE hEb hI (fun u hu => gsum_nonneg hlam hE hom hEb hI h m hu) ht
  rw [gsum_succ]
  linarith [mul_le_mul_of_nonneg_right hom' h0]

end Order

end StrongKDesign.ScaleChain

end
