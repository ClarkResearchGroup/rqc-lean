import Misc.Designs.Sharpenings.GridWeak.Process

/-!
# Decoupling by one shell, and the reordering of gates

* `near_of_shell`: if the core `S` of a shell lies in one part and later gates do not connect the inside `I` with the
  outside `O`, then the values at `X` and `neg d X` are close, given a local bound for the functions on `I`.
* `near_step`: a shell that may fail to join its core; the failure costs the factor `p`.
* `app_split`: the gates of a light cone act first.
-/

open Finset Matrix

noncomputable section

namespace StrongDesign.GridWeak

open BlockEquilibration
open StrongDesign (brickLayer IsBrickOrder GateDisjoint)
open private tilt tilt_add tilt_const_mul from Designs.Weak.Relative.SecondMoments.SignChain.JointBlocks

variable {n L D : ℕ}

/-! ## The action of a gate list -/

private lemma app_cons (q : ℝ) (e : Edge n) (R : List (Edge n)) (h : Config n → ℝ) :
    app q (e :: R) h = app q R (BlockEquilibration.gateKernel q (toGate e) *ᵥ h) := by
  simp [app, schedKernel, Matrix.mulVec_mulVec]

private lemma app_nil (q : ℝ) (h : Config n → ℝ) : app q [] h = h := by simp [app, schedKernel]

private lemma app_append (q : ℝ) (R E : List (Edge n)) (h : Config n → ℝ) :
    app q (R ++ E) h = app q E (app q R h) := by
  simp [app, schedKernel, Matrix.mulVec_mulVec]

private lemma app_apply (q : ℝ) (R : List (Edge n)) (h : Config n → ℝ) (σ : Config n) :
    app q R h σ = ∑ τ, schedKernel q (R.map toGate).reverse σ τ * h τ := rfl

private lemma app_nonneg {q : ℝ} (hq : 1 < q) (R : List (Edge n)) {h : Config n → ℝ} (h0 : ∀ y, 0 ≤ h y)
    (σ : Config n) : 0 ≤ app q R h σ :=
  sum_nonneg fun τ _ => mul_nonneg (schedKernel_nonneg hq _ σ τ) (h0 τ)

private lemma app_sum (q : ℝ) (R : List (Edge n)) {ι : Type*} (J : Finset ι) (h : ι → Config n → ℝ) (σ : Config n) :
    app q R (fun y => ∑ i ∈ J, h i y) σ = ∑ i ∈ J, app q R (h i) σ := by
  simp only [app_apply, mul_sum]
  exact sum_comm

/-- Only the sector of `σ` matters. -/
private lemma app_congr {q : ℝ} (hq : 1 < q) (R : List (Edge n)) {f g : Config n → ℝ} {σ : Config n}
    (h : ∀ y, parity y = parity σ → f y = g y) : app q R f σ = app q R g σ := by
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : parity y = parity σ
  · rw [h y hy]
  · simp only [sched_parity hq _ (Ne.symm hy), zero_mul]

private lemma val_nonneg {q : ℝ} (hq : 1 < q) (σ : Config n) (R : List (Edge n)) (X : SLab n) : 0 ≤ val q σ R X :=
  app_nonneg hq R X.g_nonneg σ

private lemma pairW_pos {q : ℝ} (hq : 1 < q) (d : Gate n) (X : SLab n) : 0 < pairW q d X :=
  mul_pos (siteW_pos hq _) (siteW_pos hq _)

theorem near_one {q : ℝ} (hq : 1 < q) (σ : Config n) (d : Gate n) (R : List (Edge n)) (X : SLab n) :
    Near q σ d 1 R X := by
  have h1 := div_nonneg (val_nonneg hq σ R X) (pairW_pos hq d X).le
  have h2 := div_nonneg (val_nonneg hq σ R (neg d X)) (pairW_pos hq d (neg d X)).le
  rw [Near, abs_le]
  constructor <;> linarith

theorem near_append {q lam : ℝ} (hq : 1 < q) {d : Gate n} {R : List (Edge n)} {X : SLab n}
    (h : ∀ σ, Near q σ d lam R X) (E : List (Edge n)) (σ : Config n) : Near q σ d lam (R ++ E) X := by
  have key : ∀ Y : SLab n, val q σ (R ++ E) Y / pairW q d Y =
      ∑ τ, schedKernel q (E.map toGate).reverse σ τ * (val q τ R Y / pairW q d Y) := fun Y => by
    change app q (R ++ E) Y.g σ / _ = _
    rw [app_append, app_apply, sum_div]
    exact sum_congr rfl fun τ _ => mul_div_assoc _ _ _
  rw [Near, key, key, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ => ?_)
  have h0 := schedKernel_nonneg hq (E.map toGate).reverse σ τ
  rw [← mul_sub, abs_mul, abs_of_nonneg h0, ← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h τ) h0

/-! ## The order of the gates -/

private lemma app_comm {q : ℝ} (hq : 1 < q) {A B : List (Edge n)} (h : ∀ a ∈ A, ∀ b ∈ B, GateDisjoint a b)
    (f : Config n → ℝ) : app q (A ++ B) f = app q (B ++ A) f := by
  have hc : Commute (schedKernel q (B.map toGate).reverse) (schedKernel q (A.map toGate).reverse) := by
    refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
    simp only [List.mem_map, List.mem_reverse] at hx hy
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hy
    obtain ⟨h1, h2, h3, h4⟩ := h a ha b hb
    exact (gateKernel_comm hq (d := toGate a) (e := toGate b) ⟨⟨h1, h2⟩, h3, h4⟩).symm
  rw [app_append, app_append]
  simp only [app, Matrix.mulVec_mulVec]
  rw [hc.eq]

theorem app_split {q : ℝ} (hq : 1 < q) (G C D : ℕ → List (Edge n)) (w : ℕ)
    (hG : ∀ t < w, (G t).Pairwise GateDisjoint) (hp : ∀ t < w, (G t).Perm (C t ++ D t))
    (hCD : ∀ t' < w, ∀ t < t', ∀ d ∈ D t, ∀ c ∈ C t', GateDisjoint d c) (h : Config n → ℝ) :
    app q ((List.range w).flatMap G) h = app q ((List.range w).flatMap C ++ (List.range w).flatMap D) h := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h1 := ih (fun t ht => hG t (by omega)) (fun t ht => hp t (by omega)) fun t' ht' => hCD t' (by omega)
    have h2 : ∀ f, app q (G w) f = app q (C w ++ D w) f := fun f => by
      have hd : ((G w).map toGate).reverse.Pairwise Gate.Disj := by
        rw [List.pairwise_reverse, List.pairwise_map]
        exact (hG w (by omega)).imp fun h => ⟨⟨h.1.symm, h.2.2.1.symm⟩, h.2.1.symm, h.2.2.2.symm⟩
      have hr := ((hp w (by omega)).map toGate)
      unfold app
      rw [schedKernel_perm hq (((List.reverse_perm _).trans hr).trans (List.reverse_perm _).symm) hd]
    have h3 : ∀ a ∈ (List.range w).flatMap D, ∀ b ∈ C w, GateDisjoint a b := fun a ha b hb => by
      obtain ⟨t, ht, ha⟩ := List.mem_flatMap.1 ha
      exact hCD w (by omega) t (List.mem_range.1 ht) a ha b hb
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [app_append, h1, h2, ← app_append, List.append_assoc, List.append_assoc, app_append, ← List.append_assoc,
      app_append q (_ ++ _), app_comm hq h3, ← app_append, ← app_append]
    simp only [List.append_assoc]

/-! ## Products of functions of distant sites -/

private lemma DepOn.mono {h : Config n → ℝ} {A B : Finset (Fin n)} (hA : DepOn h A) (hAB : A ⊆ B) : DepOn h B :=
  fun x y hxy => hA x y fun i hi => hxy i (hAB hi)

private lemma subset_cone (W : List (Edge n)) : ∀ A : Finset (Fin n), A ⊆ cone A W := by
  induction W with
  | nil => exact fun A => Subset.rfl
  | cons e W ih =>
    intro A
    simp only [cone]
    split_ifs
    · exact ((subset_insert _ _).trans (subset_insert _ _)).trans (ih _)
    · exact ih A

private lemma cone_append (W W' : List (Edge n)) : ∀ A : Finset (Fin n), cone A (W ++ W') = cone (cone A W) W' := by
  induction W with
  | nil => exact fun A => rfl
  | cons e W ih => intro A; simp only [List.cons_append, cone]; split_ifs <;> exact ih _

private lemma cone_eq_self {A : Finset (Fin n)} (W : List (Edge n)) (h : ∀ e ∈ W, e.1.1 ∈ A ↔ e.1.2 ∈ A) :
    cone A W = A := by
  induction W with
  | nil => rfl
  | cons e W ih =>
    have he := h e List.mem_cons_self
    have hW := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [cone]
    split_ifs with hm
    · rwa [insert_eq_of_mem (show e.1.2 ∈ A by tauto), insert_eq_of_mem (show e.1.1 ∈ A by tauto)]
    · exact hW

private lemma flip_dep {h : Config n → ℝ} {A : Finset (Fin n)} (hA : DepOn h A) (d : Gate n) (h1 : d.fst ∉ A)
    (h2 : d.snd ∉ A) (x : Config n) : h (d.flip x) = h x := by
  refine hA _ _ fun i hi => ?_
  have h3 : i ≠ d.fst := fun h => h1 (h ▸ hi)
  have h4 : i ≠ d.snd := fun h => h2 (h ▸ hi)
  simp [Gate.flip, h3, h4]

private lemma gate_miss {q : ℝ} (hq : 1 < q) {f g : Config n → ℝ} (e : Gate n) (hg : ∀ x, g (e.flip x) = g x) :
    BlockEquilibration.gateKernel q e *ᵥ (fun x => f x * g x) =
      fun x => (BlockEquilibration.gateKernel q e *ᵥ f) x * g x := by
  funext x
  rw [gate_mulVec hq, gate_mulVec hq, hg]
  ring

private lemma gate_fix {q : ℝ} (hq : 1 < q) {g : Config n → ℝ} (e : Gate n) (hg : ∀ x, g (e.flip x) = g x) :
    BlockEquilibration.gateKernel q e *ᵥ g = g := by
  funext x
  rw [gate_mulVec hq, hg, ← add_mul, coin_add_not, one_mul]

private lemma gate_dep {q : ℝ} (hq : 1 < q) {f : Config n → ℝ} {A : Finset (Fin n)} (hA : DepOn f A) (e : Edge n) :
    DepOn (BlockEquilibration.gateKernel q (toGate e) *ᵥ f) (insert e.1.1 (insert e.1.2 A)) := by
  intro x y hxy
  have h1 : x (toGate e).fst = y (toGate e).fst := hxy _ (mem_insert_self _ _)
  have h2 : x (toGate e).snd = y (toGate e).snd := hxy _ (mem_insert_of_mem (mem_insert_self _ _))
  have h3 : ∀ i ∈ A, x i = y i := fun i hi => hxy _ (mem_insert_of_mem (mem_insert_of_mem hi))
  have h4 : f ((toGate e).flip x) = f ((toGate e).flip y) := hA _ _ fun i hi => by simp only [Gate.flip, h3 i hi]
  rw [gate_mulVec hq, gate_mulVec hq, h1, h2, hA x y h3, h4]

private lemma app_dep {q : ℝ} (hq : 1 < q) (R : List (Edge n)) : ∀ {f : Config n → ℝ} {A : Finset (Fin n)},
    DepOn f A → DepOn (app q R f) (cone A R) := by
  induction R with
  | nil => intro f A hf; rwa [app_nil]
  | cons e R ih =>
    intro f A hf
    rw [app_cons]
    simp only [cone]
    split_ifs with h
    · exact ih (gate_dep hq hf e)
    · push Not at h
      rw [gate_fix hq (toGate e) (flip_dep hf (toGate e) h.1 h.2)]
      exact ih hf

/-- Functions of sites that the gates do not connect are averaged independently. -/
private lemma app_mul {q : ℝ} (hq : 1 < q) (R : List (Edge n)) : ∀ {f g : Config n → ℝ} {A B : Finset (Fin n)},
    DepOn f A → DepOn g B → Disjoint (cone A R) (cone B R) →
      app q R (fun x => f x * g x) = fun x => app q R f x * app q R g x := by
  induction R with
  | nil => intro f g A B _ _ _; simp only [app_nil]
  | cons e R ih =>
    intro f g A B hf hg hd
    simp only [app_cons]
    simp only [cone] at hd
    by_cases hB : e.1.1 ∈ B ∨ e.1.2 ∈ B
    · by_cases hA : e.1.1 ∈ A ∨ e.1.2 ∈ A
      · rw [ite_eq_left hA, ite_eq_left hB] at hd
        exact absurd (subset_cone R _ (mem_insert_self _ _))
          (disjoint_left.1 hd (subset_cone R _ (mem_insert_self _ _)))
      · rw [ite_eq_right hA, ite_eq_left hB] at hd
        push Not at hA
        have hf' := flip_dep hf (toGate e) hA.1 hA.2
        rw [gate_fix hq _ hf', ← ih hf (gate_dep hq hg e) hd]
        congr 1
        simp only [mul_comm (f _)]
        exact gate_miss hq _ hf'
    · rw [ite_eq_right hB] at hd
      push Not at hB
      have hg' := flip_dep hg (toGate e) hB.1 hB.2
      rw [gate_fix hq _ hg', gate_miss hq _ hg']
      split_ifs at hd with hA
      · exact ih (gate_dep hq hf e) hg hd
      · push Not at hA
        rw [gate_fix hq _ (flip_dep hf (toGate e) hA.1 hA.2)]
        exact ih hf hg hd

/-! ## The mean in a sector -/

private lemma avg_app {q : ℝ} (hq : 1 < q) (R : List (Edge n)) (h : Config n → ℝ) (σ : Config n) :
    avg q σ (app q R h) = avg q σ h := by
  have key : ∀ τ, (∑ y : Config n with parity y = parity σ, piWeight q y * schedKernel q (R.map toGate).reverse y τ) =
      if parity τ = parity σ then piWeight q τ else 0 := by
    intro τ
    split_ifs with hτ
    · rw [← sched_stationary hq (R.map toGate).reverse τ, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      split_ifs with hy
      · rfl
      · rw [sched_parity hq _ fun h => hy (h.trans hτ), mul_zero]
    · refine sum_eq_zero fun y hy => ?_
      rw [sched_parity hq _ fun h => hτ (h.symm.trans (mem_filter.1 hy).2), mul_zero]
  have hw : ∀ f : Config n → ℝ, avg q σ f = (∑ y : Config n with parity y = parity σ, piWeight q y * f y) /
      ∑ y : Config n with parity y = parity σ, piWeight q y := by
    intro f
    rw [avg, sum_div]
    refine sum_congr rfl fun y hy => ?_
    rw [sectorWeight, (mem_filter.1 hy).2]
    ring
  rw [hw, hw]
  congr 1
  simp only [app_apply, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun τ _ => ?_
  simp only [← mul_assoc, ← sum_mul, key]
  split_ifs <;> simp

private lemma parity_flip (e : Gate n) (x : Config n) : parity (e.flip x) = parity x := by
  have h := SLab.charF_flip_inv e univ x (by simp)
  exact h

/-! ## One shell in one part -/

/-- The indicator of the labels `η` on `I`. -/
private def ind (I : Finset (Fin n)) (η y : Config n) : ℝ := if ∀ i ∈ I, y i = η i then 1 else 0

private lemma ind_nonneg (I : Finset (Fin n)) (η y : Config n) : 0 ≤ ind I η y := by unfold ind; split_ifs <;> norm_num

private lemma ind_dep (I : Finset (Fin n)) (η : Config n) : DepOn (ind I η) I := fun x y hxy => by
  have : (∀ i ∈ I, x i = η i) ↔ ∀ i ∈ I, y i = η i := forall₂_congr fun i hi => by rw [hxy i hi]
  simp only [ind, this]

private lemma ind_flip {I : Finset (Fin n)} (d : Gate n) (η y : Config n) :
    ind I η (d.flip y) = ind I (d.flip η) y := by
  have : (∀ i ∈ I, d.flip y i = η i) ↔ ∀ i ∈ I, y i = d.flip η i := forall₂_congr fun i _ => by
    simp only [Gate.flip]
    split_ifs <;> cases y i <;> cases η i <;> simp
  simp only [ind, this]

/-- The normalized means of the indicators of `η` and of the flipped `η` agree. -/
private lemma avg_ind_flip {q : ℝ} (hq : 1 < q) {I : Finset (Fin n)} (d : Gate n) (h1 : d.fst ∈ I) (h2 : d.snd ∈ I)
    (η σ : Config n) : avg q σ (ind I (d.flip η)) / (siteW q (!η d.fst) * siteW q (!η d.snd)) =
      avg q σ (ind I η) / (siteW q (η d.fst) * siteW q (η d.snd)) := by
  have p1 := siteW_pos hq (η d.fst)
  have p2 := siteW_pos hq (η d.snd)
  have p3 := siteW_pos hq (!η d.fst)
  have p4 := siteW_pos hq (!η d.snd)
  have h : avg q σ (ind I (d.flip η)) =
      ∑ y : Config n with parity y = parity σ, sectorWeight q (d.flip y) * ind I η y := by
    refine sum_nbij' d.flip d.flip ?_ ?_ (fun y _ => BlockEquilibration.flip_flip d y)
      (fun y _ => BlockEquilibration.flip_flip d y) fun y _ => ?_
    · intro y hy; simpa [parity_flip] using hy
    · intro y hy; simpa [parity_flip] using hy
    · rw [BlockEquilibration.flip_flip, ind_flip]
  rw [h, avg, sum_div, sum_div]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : ∀ i ∈ I, y i = η i
  · rw [sectorWeight, sectorWeight, parity_flip, piWeight_split_flip q d y, piWeight_split q d y, hy _ h1, hy _ h2]
    field_simp
  · simp [ind, hy]

/-- `χ_{F_k}` in the sector of parity `s`, without the sites of `S`. -/
private def psi (S : Finset (Fin n)) (s : ℝ) (F : Finset (Fin n)) (y : Config n) : ℝ :=
  if Disjoint F S then charF F y else s * charF Fᶜ y

private lemma psi_eq {S F : Finset (Fin n)} {s : ℝ} {y : Config n} (h : parity y = s) :
    psi S s F y = charF F y := by
  unfold psi
  split_ifs with hd
  · rfl
  · have h1 : charF F y * charF Fᶜ y = parity y := prod_mul_prod_compl F fun i => spin (y i)
    rw [← h, ← h1, mul_assoc]
    rcases charF_cases Fᶜ y with h2 | h2 <;> rw [h2] <;> ring

private lemma charF_dep (F : Finset (Fin n)) : DepOn (charF F) F :=
  fun _ _ h => prod_congr rfl fun i hi => by rw [h i hi]

private lemma single_fib {d : Gate n} {X : SLab n} (hX : Single d X) :
    X.fib d.fst = {d.fst} ∧ X.fib d.snd = {d.snd} := by
  constructor <;> ext x
  · rw [SLab.mem_fib, mem_singleton, hX.1 x]
  · rw [SLab.mem_fib, mem_singleton, hX.2 x]

private lemma neg_g {d : Gate n} {X : SLab n} (hX : Single d X) (y : Config n) : (neg d X).g y = X.g (d.flip y) := by
  obtain ⟨h1, h2⟩ := single_fib hX
  refine prod_congr rfl fun k _ => ?_
  change 1 + spin (d.flip X.t k) * charF (X.fib k) y = _
  by_cases hk : k = d.fst
  · subst hk
    simp [h1, charF, flip_fst, spin_not]
  by_cases hk' : k = d.snd
  · subst hk'
    simp [h2, charF, flip_snd, spin_not]
  have h3 : d.flip X.t k = X.t k := by simp [Gate.flip, hk, hk']
  rw [h3, flip_dep (charF_dep _) d]
  · rw [SLab.mem_fib, (hX.1 d.fst).2 rfl]; exact Ne.symm hk
  · rw [SLab.mem_fib, (hX.2 d.snd).2 rfl]; exact Ne.symm hk'

/-- Two numbers within the fraction `κ ≤ 1/2` of `α` differ at most by the fraction `2 κ` of their sum. -/
private lemma sub_le_of_near {κ α x y : ℝ} (hκ : κ ≤ 1 / 2) (ha : 0 ≤ α) (hx : |x - α| ≤ κ * α)
    (hy : |y - α| ≤ κ * α) : |x - y| ≤ 2 * κ * (x + y) := by
  have h0 := (abs_nonneg _).trans hx
  have h1 : κ * α ≤ 1 / 2 * α := mul_le_mul_of_nonneg_right hκ ha
  have hxy : |x - y| ≤ 2 * (κ * α) := (abs_sub_le x α y).trans (by rw [abs_sub_comm α y]; linarith)
  rw [abs_le] at hx hy
  rcases ha.eq_or_lt with rfl | ha
  · have h2 : x = 0 := by linarith
    have h3 : y = 0 := by linarith
    simp [h2, h3]
  · have h2 : 0 ≤ κ := nonneg_of_mul_nonneg_left h0 ha
    have h3 := mul_le_mul_of_nonneg_left (show α ≤ x + y by linarith) h2
    linarith

theorem near_of_shell {q κ : ℝ} (hq : 1 < q) (hκ : κ ≤ 1 / 2) {I S O : Finset (Fin n)}
    (hcov : I ∪ S ∪ O = univ) (hIS : Disjoint I S) (hIO : Disjoint I O) (_hSO : Disjoint S O) (_hS : S.Nonempty)
    {d : Gate n} (hd1 : d.fst ∈ I) (hd2 : d.snd ∈ I) {R₁ R₂ : List (Edge n)}
    (h₁ : ∀ e ∈ R₁, (e.1.1 ∈ I ∧ e.1.2 ∈ I) ∨ (e.1.1 ∈ O ∧ e.1.2 ∈ O))
    (h₂ : Disjoint (cone I R₂) (cone O R₂))
    (hloc : ∀ h : Config n → ℝ, (∀ y, 0 ≤ h y) → DepOn h I → ∀ σ, |app q R₂ h σ - avg q σ h| ≤ κ * avg q σ h)
    {X : SLab n} (hX : Single d X) (hl : ∀ x ∈ S, ∀ y ∈ S, X.l x = X.l y) (σ : Config n) :
    Near q σ d (2 * κ) (R₁ ++ R₂) X := by
  classical
  set s := parity σ with hs
  have hdS : d.fst ∉ S ∧ d.snd ∉ S := ⟨disjoint_left.1 hIS hd1, disjoint_left.1 hIS hd2⟩
  have hdO : d.fst ∉ O ∧ d.snd ∉ O := ⟨disjoint_left.1 hIO hd1, disjoint_left.1 hIO hd2⟩
  -- the value of `X`, written without the sites of the shell
  set F : Config n → ℝ := fun y => ∏ k, (1 + spin (X.t k) * psi S s (X.fib k) y) with hFdef
  have hF0 : ∀ y, 0 ≤ F y := fun y => prod_nonneg fun k _ => by
    have h1 : psi S s (X.fib k) y = 1 ∨ psi S s (X.fib k) y = -1 := by
      have hs1 : s = 1 ∨ s = -1 := prod_pm univ _ fun i => spin_cases _
      unfold psi
      split_ifs
      · exact charF_cases _ _
      · rcases charF_cases (X.fib k)ᶜ y with h | h <;> rcases hs1 with h' | h' <;> simp [h, h']
    rcases spin_cases (X.t k) with h | h <;> rcases h1 with h' | h' <;> rw [h, h'] <;> norm_num
  have hFS : ∀ k, Disjoint (X.fib k) S ∨ S ⊆ X.fib k := fun k => by
    refine or_iff_not_imp_left.2 fun h y hy => ?_
    obtain ⟨x, hx, hxS⟩ := not_disjoint_iff.1 h
    rw [SLab.mem_fib] at hx ⊢
    rw [← hx, hl y hy x hxS]
  have hFg : ∀ y, parity y = s → X.g y = F y := fun y hy =>
    prod_congr rfl fun k _ => by rw [psi_eq hy]
  have hFd : DepOn F (I ∪ O) := fun x y hxy => prod_congr rfl fun k _ => by
    have hIO' : ∀ i ∉ S, x i = y i := fun i hi => hxy i (by
      have := hcov ▸ mem_univ i
      simp only [mem_union] at this ⊢
      tauto)
    unfold psi
    split_ifs with h
    · rw [charF_dep _ x y fun i hi => hIO' i (disjoint_left.1 h hi)]
    · rw [charF_dep _ x y fun i hi => hIO' i fun hiS => ?_]
      exact (mem_compl.1 hi) (((hFS k).resolve_left h) hiS)
  -- the expansion over the labels on `I`
  set J : Finset (Config n) := univ.filter fun η => ∀ i, i ∉ I → η i = false with hJ
  set Fη : Config n → Config n → ℝ := fun η y => F fun i => if i ∈ I then η i else y i with hFη
  have hexp : ∀ y, F y = ∑ η ∈ J, ind I η y * Fη η y := fun y => by
    rw [sum_eq_single_of_mem (fun i => if i ∈ I then y i else false)]
    · have h1 : ind I (fun i => if i ∈ I then y i else false) y = 1 := ite_eq_left fun i hi => by simp [hi]
      rw [h1, one_mul]
      exact congrArg F (funext fun i => by by_cases hi : i ∈ I <;> simp [hi])
    · simp +contextual [hJ]
    · intro η hη hne
      have : ind I η y = 0 := ite_eq_right fun h => hne (funext fun i => by
        by_cases hi : i ∈ I
        · simp [hi, h i hi]
        · simp [hi, (mem_filter.1 hη).2 i hi])
      rw [this, zero_mul]
  have hFηd : ∀ η, DepOn (Fη η) O := fun η x y hxy => hFd _ _ fun i hi => by
    by_cases h : i ∈ I
    · simp [h]
    · simp only [h, ite_false]
      exact hxy i ((mem_union.1 hi).resolve_left h)
  have hc : Disjoint (cone I (R₁ ++ R₂)) (cone O (R₁ ++ R₂)) := by
    have h3 : ∀ x, x ∈ I → x ∉ O := fun x hx => disjoint_left.1 hIO hx
    rw [cone_append, cone_append, cone_eq_self R₁ fun e he => ?_, cone_eq_self R₁ fun e he => ?_]
    · exact h₂
    · have := h₁ e he
      have := h3 e.1.1
      have := h3 e.1.2
      tauto
    · have := h₁ e he
      have := h3 e.1.1
      have := h3 e.1.2
      tauto
  set A : Config n → ℝ := fun η => app q (R₁ ++ R₂) (ind I η) σ with hA
  set k : Config n → ℝ := fun η => app q (R₁ ++ R₂) (Fη η) σ with hk
  have hk0 : ∀ η, 0 ≤ k η := fun η => app_nonneg hq _ (fun y => hF0 _) σ
  have hv : val q σ (R₁ ++ R₂) X = ∑ η ∈ J, A η * k η := by
    change app q _ X.g σ = _
    rw [app_congr hq _ (g := fun y => ∑ η ∈ J, ind I η y * Fη η y) fun y hy => (hFg y hy).trans (hexp y), app_sum]
    exact sum_congr rfl fun η _ => congrFun (app_mul hq _ (ind_dep I η) (hFηd η) hc) σ
  have hv' : val q σ (R₁ ++ R₂) (neg d X) = ∑ η ∈ J, A (d.flip η) * k η := by
    change app q _ (neg d X).g σ = _
    rw [app_congr hq _ (g := fun y => ∑ η ∈ J, ind I (d.flip η) y * Fη η y) fun y hy => ?_, app_sum]
    · exact sum_congr rfl fun η _ => congrFun (app_mul hq _ (ind_dep I _) (hFηd η) hc) σ
    · rw [neg_g hX, hFg _ ((parity_flip d y).trans hy), hexp]
      exact sum_congr rfl fun η _ => by rw [ind_flip, flip_dep (hFηd η) d hdO.1 hdO.2]
  -- the local bound for the two factors
  have hloc' : ∀ η, |A η - avg q σ (ind I η)| ≤ κ * avg q σ (ind I η) := fun η => by
    have h := hloc (app q R₁ (ind I η)) (app_nonneg hq _ (ind_nonneg I η)) (?_) σ
    · rwa [avg_app hq, ← app_append] at h
    · have h := app_dep hq R₁ (ind_dep I η)
      rwa [cone_eq_self R₁ fun e he => ?_] at h
      rcases h₁ e he with h | h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false (disjoint_right.1 hIO h.1) (disjoint_right.1 hIO h.2)
  -- only `η` that agree with the signs of `X` on `d` contribute
  have hsupp : ∀ η, k η ≠ 0 → η d.fst = X.t d.fst ∧ η d.snd = X.t d.snd := by
    intro η hη
    obtain ⟨h1, h2⟩ := single_fib hX
    have hz : ∀ x, x ∈ I → X.fib x = {x} → η x ≠ X.t x → k η = 0 := fun x hxI hx hne => by
      have h0 : Fη η = fun _ => 0 := funext fun y => prod_eq_zero (mem_univ x) (by
        have hxS : Disjoint ({x} : Finset (Fin n)) S := disjoint_singleton_left.2 (disjoint_left.1 hIS hxI)
        rw [hx, psi, ite_eq_left hxS, charF, prod_singleton]
        simp only [hxI, ite_true]
        revert hne
        cases η x <;> cases X.t x <;> simp [spin])
      simp only [hk, h0, app_apply, mul_zero, sum_const_zero]
    exact ⟨by_contra fun h => hη (hz _ hd1 h1 h), by_contra fun h => hη (hz _ hd2 h2 h)⟩
  have hW := pairW_pos hq d X
  have hW' := pairW_pos hq d (neg d X)
  rw [Near, hv, hv', sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun η _ => ?_)
  by_cases hη : k η = 0
  · simp [hη]
  obtain ⟨h1, h2⟩ := hsupp η hη
  have e1 : pairW q d X = siteW q (η d.fst) * siteW q (η d.snd) := by rw [pairW, h1, h2]
  have e2 : pairW q d (neg d X) = siteW q (!η d.fst) * siteW q (!η d.snd) := by
    change siteW q (d.flip X.t d.fst) * siteW q (d.flip X.t d.snd) = _
    rw [flip_fst, flip_snd, h1, h2]
  have h3 := avg_ind_flip hq d hd1 hd2 η σ
  rw [← e1, ← e2] at h3
  have b1 := hloc' η
  have b2 := hloc' (d.flip η)
  have ha : 0 ≤ avg q σ (ind I η) / pairW q d X :=
    div_nonneg (sum_nonneg fun y _ => mul_nonneg (sectorWeight_pos hq y).le (ind_nonneg I η y)) hW.le
  have b1' : |A η / pairW q d X - avg q σ (ind I η) / pairW q d X| ≤ κ * (avg q σ (ind I η) / pairW q d X) := by
    rw [← sub_div, abs_div, abs_of_pos hW, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right b1 hW.le
  have b2' : |A (d.flip η) / pairW q d (neg d X) - avg q σ (ind I η) / pairW q d X| ≤
      κ * (avg q σ (ind I η) / pairW q d X) := by
    rw [← h3, ← sub_div, abs_div, abs_of_pos hW', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right b2 hW'.le
  rw [mul_div_right_comm, mul_div_right_comm (A (d.flip η)), ← sub_mul, ← add_mul, abs_mul, abs_of_nonneg (hk0 η),
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hk0 η)
  exact sub_le_of_near hκ ha b1' b2'

/-! ## One more shell -/

/-- No gate of the list touches `d`. -/
private def Off (d : Gate n) (S : List (Edge n)) : Prop :=
  ∀ e ∈ S, (e.1.1 ≠ d.fst ∧ e.1.1 ≠ d.snd) ∧ e.1.2 ≠ d.fst ∧ e.1.2 ≠ d.snd

private lemma Single.ne {d : Gate n} {X : SLab n} (hX : Single d X) {x : Fin n} (hx : x ≠ d.fst ∧ x ≠ d.snd) :
    X.l x ≠ d.fst ∧ X.l x ≠ d.snd := ⟨fun h => hx.1 ((hX.1 x).1 h), fun h => hx.2 ((hX.2 x).1 h)⟩

private lemma Single.merge {d : Gate n} {X : SLab n} (hX : Single d X) {a b : Fin n} (ha : a ≠ d.fst ∧ a ≠ d.snd)
    (hb : b ≠ d.fst ∧ b ≠ d.snd) : Single d (X.merge a b) := by
  constructor <;> intro x <;> simp only [SLab.merge]
  · have := hX.1 x; split_ifs <;> grind
  · have := hX.2 x; split_ifs <;> grind

private lemma Single.move {d : Gate n} {X : SLab n} (hX : Single d X) {i b : Fin n} (hi : i ≠ d.fst ∧ i ≠ d.snd)
    (hb : b ≠ d.fst ∧ b ≠ d.snd) : Single d (X.move i b) := by
  constructor <;> intro x <;> simp only [SLab.move, Function.update_apply]
  · have := hX.1 x; split_ifs <;> grind
  · have := hX.2 x; split_ifs <;> grind

private lemma neg_merge (d : Gate n) (X : SLab n) {a b : Fin n} (ha : a ≠ d.fst ∧ a ≠ d.snd)
    (hb : b ≠ d.fst ∧ b ≠ d.snd) : (neg d X).merge a b = neg d (X.merge a b) := by
  simp only [neg, SLab.merge, SLab.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext k
  simp only [Function.update_apply, Gate.flip, ha.1, ha.2, hb.1, hb.2, or_self, ite_false]
  by_cases h1 : k = a
  · simp [h1, ha]
  by_cases h2 : k = b
  · simp [h2, hb]
  · simp [h1, h2]

private lemma tilt_neg (q : ℝ) (d : Gate n) (G : SLab n → ℝ) (S : List (Edge n)) : ∀ X : SLab n, Off d S → Single d X →
    tilt q G S (neg d X) = tilt q (fun Y => G (neg d Y)) S X := by
  induction S with
  | nil => exact fun X _ _ => rfl
  | cons e S ih =>
    intro X hS hX
    have hS' : Off d S := fun e' he' => hS e' (List.mem_cons_of_mem _ he')
    obtain ⟨h1, h2⟩ := hS e List.mem_cons_self
    have h3 := hX.ne h1
    have h4 := hX.ne h2
    have i1 := ih _ hS' (hX.merge h3 h4)
    have i2 := ih _ hS' (hX.move h1 h4)
    have i3 := ih _ hS' (hX.move h2 h3)
    rw [← neg_merge d X h3 h4] at i1
    change (if X.l e.1.1 = X.l e.1.2 then tilt q G S (neg d X) else
      (1 - eta q) / 2 * tilt q G S ((neg d X).merge (X.l e.1.1) (X.l e.1.2)) +
        eta q / 2 * tilt q G S (neg d (X.move e.1.1 (X.l e.1.2))) +
          eta q / 2 * tilt q G S (neg d (X.move e.1.2 (X.l e.1.1)))) = _
    rw [i1, i2, i3, ih X hS' hX]
    rfl

private lemma tilt_comb (q a b a' b' : ℝ) (f g f' g' : SLab n → ℝ) (S : List (Edge n)) (X : SLab n) :
    tilt q (fun Y => a * f Y + b * g Y + (a' * f' Y + b' * g' Y)) S X =
      a * tilt q f S X + b * tilt q g S X + (a' * tilt q f' S X + b' * tilt q g' S X) := by
  rw [tilt_add q (fun Y => a * f Y + b * g Y) (fun Y => a' * f' Y + b' * g' Y),
    tilt_add q (fun Y => a * f Y) (fun Y => b * g Y), tilt_add q (fun Y => a' * f' Y) (fun Y => b' * g' Y)]
  simp only [tilt_const_mul]

theorem near_step {q κ lam p : ℝ} (hq : 1 < q) (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) {d : Gate n}
    (Q : ℕ → Finset (Fin n)) (W : ℕ → List (Edge n)) (w : ℕ)
    (hne : (Q w).Nonempty) (hsub : ∀ j < w, Q (j + 1) ⊆ Q j) (hW : ∀ j < w, ∀ e ∈ W j, e.1.1 ∈ Q j ∧ e.1.2 ∈ Q j)
    (hconn : ∀ j < w, ∀ f : Fin n → Fin n, (∀ e ∈ W j, f e.1.1 = f e.1.2) →
      ∀ x ∈ Q (j + 1), ∀ y ∈ Q (j + 1), f x = f y)
    (hd1 : d.fst ∉ Q 0) (hd2 : d.snd ∉ Q 0) (hp : (1 - pPrime q) ^ w * (Q 0).card ≤ p)
    {R : List (Edge n)} {σ : Config n} (hbad : ∀ Y, Single d Y → Near q σ d lam R Y)
    (hgood : ∀ Y, Single d Y → (∀ x ∈ Q w, ∀ y ∈ Q w, Y.l x = Y.l y) → Near q σ d κ R Y)
    {X : SLab n} (hX : Single d X) : Near q σ d (κ + p * lam) ((List.range w).flatMap W ++ R) X := by
  set L := (List.range w).flatMap W with hL
  have hOff : Off d L := fun e he => by
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
    have hj := List.mem_range.1 hj
    have hQ : ∀ i ≤ w, Q i ⊆ Q 0 := fun i hi => by
      induction i with
      | zero => exact Subset.rfl
      | succ i ih => exact (hsub i hi).trans (ih (by omega))
    have h1 := hQ j hj.le (hW j hj e he).1
    have h2 := hQ j hj.le (hW j hj e he).2
    exact ⟨⟨fun h => hd1 (h ▸ h1), fun h => hd2 (h ▸ h1)⟩, fun h => hd1 (h ▸ h2), fun h => hd2 (h ▸ h2)⟩
  set a := pairW q d X with ha
  set b := pairW q d (neg d X) with hb
  have ha0 : 0 < a := pairW_pos hq d X
  have hb0 : 0 < b := pairW_pos hq d (neg d X)
  set v := val q σ R with hv
  set c : SLab n → ℝ := fun Y => (cnt (Q w) Y : ℝ) - 1 with hc
  -- the values before the shell
  have e1 : val q σ (L ++ R) X = tilt q v L X := val_append hq σ L R X
  have e2 : val q σ (L ++ R) (neg d X) = tilt q (fun Y => v (neg d Y)) L X := by
    rw [val_append hq, tilt_neg q d _ L X hOff hX]
  have p1 : tilt q (fun Y => c Y * v Y) L X ≤ p * tilt q v L X := by
    rw [← e1]
    exact (periods_le hq Q W w hne hsub hW hconn σ R X).trans (mul_le_mul_of_nonneg_right hp (val_nonneg hq _ _ _))
  have p2 : tilt q (fun Y => c Y * v (neg d Y)) L X ≤ p * tilt q (fun Y => v (neg d Y)) L X := by
    have h := periods_le hq Q W w hne hsub hW hconn σ R (neg d X)
    rw [tilt_neg q d _ L X hOff hX] at h
    rw [← e2]
    exact h.trans (mul_le_mul_of_nonneg_right hp (val_nonneg hq _ _ _))
  -- the comparison of the two values after the shell
  have key : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (tilt q v L X / a - tilt q (fun Y => v (neg d Y)) L X / b) ≤
        (κ + p * lam) * (tilt q v L X / a + tilt q (fun Y => v (neg d Y)) L X / b) := by
    intro s hs
    have h := tilt_mono_inv hq (G := fun Y => s / a * v Y + -s / b * v (neg d Y) + (0 * v Y + 0 * v Y))
      (G' := fun Y => κ / a * v Y + κ / b * v (neg d Y) +
        (lam / a * (c Y * v Y) + lam / b * (c Y * v (neg d Y))))
      (fun S Y => Off d S ∧ Single d Y ∧ Y.t d.fst = X.t d.fst ∧ Y.t d.snd = X.t d.snd)
      (fun e S Y hY _ => ⟨fun e' he' => hY.1 e' (List.mem_cons_of_mem _ he'), hY.2⟩) ?_ ?_ L X ⟨hOff, hX, rfl, rfl⟩
    · rw [tilt_comb, tilt_comb] at h
      have q1 := mul_le_mul_of_nonneg_left p1 (div_nonneg hlam ha0.le)
      have q2 := mul_le_mul_of_nonneg_left p2 (div_nonneg hlam hb0.le)
      calc _ = _ := by ring
        _ ≤ _ := h
        _ ≤ _ := add_le_add le_rfl (add_le_add q1 q2)
        _ = _ := by ring
    · rintro e S Y ⟨hS, hY, t1, t2⟩ -
      have hS' : Off d S := fun e' he' => hS e' (List.mem_cons_of_mem _ he')
      obtain ⟨h1, h2⟩ := hS e List.mem_cons_self
      have h3 := hY.ne h1
      have h4 := hY.ne h2
      refine ⟨⟨hS', hY.merge h3 h4, ?_, ?_⟩, ⟨hS', hY.move h1 h4, t1, t2⟩, hS', hY.move h2 h3, t1, t2⟩
      · rw [SLab.merge_t_other Y h3.1.symm h4.1.symm, t1]
      · rw [SLab.merge_t_other Y h3.2.symm h4.2.symm, t2]
    · rintro Y ⟨-, hY, t1, t2⟩
      have a1 : pairW q d Y = a := by rw [ha, pairW, pairW, t1, t2]
      have b1 : pairW q d (neg d Y) = b := by
        rw [hb, pairW, pairW]
        change siteW q (d.flip Y.t d.fst) * siteW q (d.flip Y.t d.snd) =
          siteW q (d.flip X.t d.fst) * siteW q (d.flip X.t d.snd)
        rw [flip_fst, flip_snd, flip_fst, flip_snd, t1, t2]
      have v1 : 0 ≤ v Y / a := div_nonneg (val_nonneg hq σ R Y) ha0.le
      have v2 : 0 ≤ v (neg d Y) / b := div_nonneg (val_nonneg hq σ R (neg d Y)) hb0.le
      have h0 : |v Y / a - v (neg d Y) / b| ≤ (κ + lam * c Y) * (v Y / a + v (neg d Y) / b) := by
        have hpos : 1 ≤ cnt (Q w) Y := card_pos.2 (hne.image _)
        have hpos' : (1 : ℝ) ≤ cnt (Q w) Y := by exact_mod_cast hpos
        have hc0 : 0 ≤ c Y := sub_nonneg.2 hpos'
        by_cases h1 : cnt (Q w) Y ≤ 1
        · have h := hgood Y hY fun x hx y hy => card_le_one.1 h1 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
          rw [Near, a1, b1] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hlam hc0)) (add_nonneg v1 v2))
        · have h := hbad Y hY
          rw [Near, a1, b1] at h
          have h2 : (2 : ℝ) ≤ cnt (Q w) Y := by exact_mod_cast (by omega : 2 ≤ cnt (Q w) Y)
          have h3 : 1 ≤ c Y := by simp only [hc]; linarith
          refine h.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg v1 v2))
          nlinarith [mul_le_mul_of_nonneg_left h3 hlam]
      have h1 : s * (v Y / a - v (neg d Y) / b) ≤ |v Y / a - v (neg d Y) / b| := by
        rcases hs with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      calc _ = s * (v Y / a - v (neg d Y) / b) := by ring
        _ ≤ _ := h1.trans h0
        _ = _ := by ring
  rw [Near, e1, e2]
  exact abs_le'.2 ⟨by simpa using key 1 (Or.inl rfl), by simpa using key (-1) (Or.inr rfl)⟩

end StrongDesign.GridWeak

end
