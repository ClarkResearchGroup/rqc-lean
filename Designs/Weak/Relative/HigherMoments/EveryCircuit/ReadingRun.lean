import Designs.Weak.Relative.HigherMoments.EveryCircuit.ReadingSteps

/-!
# The bound along a reading

Two parts of the proof that a legal reading bounds the links (`Reading.lean`), for an arbitrary Hilbert space with the
properties in `ReadBounds`.

## Main definitions and results

* `actGates av W w`: the averages over the gates of `W`, one after the other, applied to `w`.
* **`Run.holds`**: a run with `k` events gives the bound for the factors of the first state from that for the factors of
  the last state, at the cost `k (1 + log L + log C)`.
* `linkForm P l d w`: the mean value of the factors `l` and of the links `d`, as powers for pairs of single sites, in
  the state after the averages over `P`.
* **`linkForm_start_le`**: the start. The mean value of the links is bounded from the bound for the factors of the
  threads at the start, at the cost `1 + log L + log C` for each site.

**Proof of the start.** One link after the other is treated with the inequality `ReadBounds.start`: its two blocks lose
the sites of the link. Then the pairs of sites inside one block are inserted one after the other with `exists_turn`.
-/

open scoped InnerProductSpace

noncomputable section

namespace StrongKDesign

open StrongDesign
open Rqc (shiftRpow)

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {av V : Finset (Fin n) → H →L[ℂ] H} {L C c b s₀ : ℝ}

/-! ## Runs -/

theorem evenThreads_mid {T₁ T₂ : List (Thread n)} {θ : Thread n} :
    EvenThreads (T₁ ++ θ :: T₂) ↔ EvenThreads T₁ ∧ Even θ.sites.length ∧ EvenThreads T₂ := by
  simp only [EvenThreads, List.mem_append, List.mem_cons]
  constructor
  · exact fun h => ⟨fun θ' h' => h θ' (Or.inl h'), h θ (Or.inr (Or.inl rfl)), fun θ' h' => h θ' (Or.inr (Or.inr h'))⟩
  · rintro ⟨h1, h2, h3⟩ θ' (h | rfl | h)
    exacts [h1 θ' h, h2, h3 θ' h]

/-- An instruction keeps the number of sites of every thread even. -/
theorem Instr.even {s s' : Reading n} {g : List (Edge n)} {k : ℕ} (h : Instr s g k s') (he : EvenThreads s.threads) :
    EvenThreads s'.threads := by
  cases h with
  | pass h => exact he
  | slide _ _ =>
    have h1 := evenThreads_mid.1 he
    refine evenThreads_mid.2 ⟨h1.1, ?_, h1.2.2⟩
    simpa only [List.length_append, List.length_cons] using h1.2.1
  | meet _ hu _ =>
    have h1 := evenThreads_mid.1 he
    refine evenThreads_mid.2 ⟨h1.1, ?_, h1.2.2⟩
    have h2 := h1.2.1
    simp only [List.length_append, List.length_cons, Nat.even_iff] at h2 hu ⊢
    omega
  | turn _ hu _ _ =>
    have h1 := evenThreads_mid.1 he
    refine evenThreads_mid.2 ⟨h1.1, ?_, h1.2.2⟩
    have h2 := h1.2.1
    simp only [List.length_append, List.length_cons, Nat.even_iff] at h2 ⊢
    omega
  | rest => exact he
  | pick _ => exact he
  | lift _ _ =>
    have h1 := evenThreads_mid.1 he
    exact evenThreads_mid.2 ⟨h1.1, h1.2.1, h1.2.2⟩
  | flip =>
    have h1 := evenThreads_mid.1 he
    exact evenThreads_mid.2 ⟨h1.1, by simpa only [List.length_reverse] using h1.2.1, h1.2.2⟩
  | drop =>
    have h1 := evenThreads_mid.1 he
    intro θ hθ
    rcases List.mem_append.1 hθ with hθ | hθ
    exacts [h1.1 θ hθ, h1.2.2 θ hθ]
  | perm h => exact fun θ hθ => he θ (h.mem_iff.2 hθ)

variable (av) in
/-- The averages over the gates of the list, one after the other. -/
def actGates (W : List (Edge n)) (w : H) : H := W.foldl (fun v e => av {e.1.1, e.1.2} v) w

/-- One thread is replaced by a list of factors. -/
theorem readFactors_mid_front {τ σ c : ℝ} {T₁ T₂ : List (Thread n)} {θ : Thread n} {m : List (Factor n)}
    (h : FactorsLe (threadFactors τ (σ * c ^ θ.level) θ.sites) m) :
    FactorsLe (readFactors τ σ c (T₁ ++ θ :: T₂)) (m ++ (readFactors τ σ c T₁ ++ readFactors τ σ c T₂)) := by
  rw [readFactors_mid]
  exact (FactorsLe.perm (List.perm_append_comm_assoc _ _ _)).trans (h.append_right _)

theorem readFactors_front_mid {τ σ c : ℝ} {T₁ T₂ : List (Thread n)} {θ : Thread n} {m : List (Factor n)}
    (h : FactorsLe m (threadFactors τ (σ * c ^ θ.level) θ.sites)) :
    FactorsLe (m ++ (readFactors τ σ c T₁ ++ readFactors τ σ c T₂)) (readFactors τ σ c (T₁ ++ θ :: T₂)) := by
  rw [readFactors_mid]
  exact (h.append_right _).trans (.perm (List.perm_append_comm_assoc _ _ _))

/-- The conditions on the exponents of the factors. -/
structure GoodExponents (C c b s₀ τ σ : ℝ) : Prop where
  τ_nonneg : 0 ≤ τ
  σ_nonneg : 0 ≤ σ
  τ_le : τ ≤ σ
  mul_τ_le : b * τ ≤ σ * c ^ 3
  σ_le : σ ≤ s₀
  mul_σ_le : C * σ ≤ 1 / 5000

variable [FiniteDimensional ℂ H]

/-- **One instruction.** -/
theorem Instr.holds (hO : ReadBounds av V L C c b s₀) {τ σ : ℝ} (hG : GoodExponents C c b s₀ τ σ) {s s' : Reading n}
    {g : List (Edge n)} {k : ℕ} (h : Instr s g k s') (he : EvenThreads s.threads) {w : H} {u : ℝ}
    (hw : Holds av V L w u s'.moving s'.joined (readFactors τ σ c s'.threads)) :
    Holds av V L (actGates av g w) (u + (1 + Real.log L + Real.log C) * k) s.moving s.joined
      (readFactors τ σ c s.threads) := by
  have hs1 : ∀ T : List (Thread n), ∀ f ∈ readFactors τ σ c T, |f.2.2| ≤ σ := fun T =>
    abs_readFactors_le hG.σ_nonneg hO.c_pos.le hO.c_le hG.τ_nonneg hG.τ_le
  have hs2 : ∀ T : List (Thread n), ∀ f ∈ readFactors τ σ c T, |f.2.2| ≤ s₀ := fun T f hf => (hs1 T f hf).trans hG.σ_le
  have hs3 : ∀ T : List (Thread n), ∀ f ∈ readFactors τ σ c T, |f.2.2| ≤ s₀ ∧ C * |f.2.2| ≤ 1 / 5000 :=
    fun T f hf => ⟨hs2 T f hf,
      (mul_le_mul_of_nonneg_left (hs1 T f hf) (zero_le_one.trans hO.one_le_C)).trans hG.mul_σ_le⟩
  have hσ1 : σ ≤ 1 := hG.σ_le.trans hO.s₀_le
  have hpow : ∀ l : ℕ, σ * c ^ l ≤ σ := fun l => mul_le_of_le_one_right hG.σ_nonneg (pow_le_one₀ hO.c_pos.le hO.c_le)
  have hpow0 : ∀ l : ℕ, 0 ≤ σ * c ^ l := fun l => mul_nonneg hG.σ_nonneg (pow_nonneg hO.c_pos.le _)
  have hmem : ∀ {T : List (Thread n)}, EvenThreads T → ∀ x, x ∈ factorSites (readFactors τ σ c T) ↔ x ∈ threadSites T :=
    fun hT x => (factorSites_readFactors hT).mem_iff
  cases h with
  | @pass T m f e h =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact Holds.pass hO hw (fun z hz hzT => h z hz ((hmem he z).1 hzT)) (hs3 T)
  | @slide T₁ T₂ l u v e x y hxy hy =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    intro P hP hf
    have hnd := (factorSites_readFactors he).nodup_iff.1 hP.nodup
    refine Holds.slide ?_ hxy (fun h => hy ((hmem he y).1 h)) P hP hf
    rw [← readFactors_slide hnd]
    exact hw
  | @meet T₁ T₂ l u v f e x y hxy hu hl =>
    have h1 := (evenThreads_mid.1 he).2.1
    have hv : Even v.length := by
      simp only [List.length_append, List.length_cons, Nat.even_iff] at h1 hu ⊢
      omega
    have hset : ({e.1.1, e.1.2} : Finset (Fin n)) = {x, y} := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Finset.pair_comm _ _]
    have hf : ∀ P, SameBlock P x y → ∀ e', some e = some e' → SameBlock P e'.1.1 e'.1.2 := fun P hP e' he' => by
      rw [← Option.some.inj he']
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hP, hP.symm]
    have hle : σ * c ^ (l + 1) ≤ σ * c ^ l := pow_level_le hG.σ_nonneg hO.c_pos.le hO.c_le (Nat.le_succ l)
    change Holds av V L (av {e.1.1, e.1.2} w) _ none f _
    rw [hset, Nat.cast_one, mul_one]
    rcases meet_cases x y hu hv τ (σ * c ^ l) with ⟨rfl, rfl⟩ | ⟨x', y', r, r', M, hor, h2, h3⟩ | ⟨r, r', M, h2, h3⟩
    · have h2 : Holds av V L w u none (some e) (readFactors τ σ c T₁ ++ readFactors τ σ c T₂) :=
        hw.mono hO (readFactors_front_mid (θ := ⟨l + 1, [] ++ []⟩) (m := []) (.refl _))
      exact (h2.meet_last hO (hG.τ_le.trans hσ1) hf f).mono hO
        (readFactors_mid_front (θ := ⟨l, [] ++ [x, y]⟩) (m := [(x, y, τ)]) (.refl _))
    · have h4 := hw.mono hO (readFactors_front_mid (θ := ⟨l + 1, u ++ v⟩) (h3 _ hle))
      have hf' : ∀ P, SameBlock P x' y' → ∀ e', some e = some e' → SameBlock P e'.1.1 e'.1.2 := fun P hP => by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [hf P hP, hf P hP.symm]
      have hset' : ({x, y} : Finset (Fin n)) = {x', y'} := by
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, Finset.pair_comm _ _]
      rw [hset']
      refine (Holds.meet hO (fun hnd => hO.endMiddle hnd τ (σ * c ^ l) hG.τ_nonneg
        (hG.mul_τ_le.trans (pow_level_le hG.σ_nonneg hO.c_pos.le hO.c_le hl.le)) ((hpow l).trans hG.σ_le)) h4 hf'
        f).mono hO (readFactors_mid_front (θ := ⟨l, u ++ x :: y :: v⟩) h2)
    · have h4 := hw.mono hO (readFactors_front_mid (θ := ⟨l + 1, u ++ v⟩) (h3 _ hle))
      have e1 : c * (σ * c ^ l) = σ * c ^ (l + 1) := by ring
      refine (Holds.meet hO (fun hnd => ?_) h4 hf f).mono hO
        (readFactors_mid_front (θ := ⟨l, u ++ x :: y :: v⟩) h2)
      rw [← e1]
      exact hO.middleMiddle hnd (σ * c ^ l) (hpow0 l) ((hpow l).trans hG.σ_le)
  | @turn T₁ T₂ l u v e x y hxy hu hx hy =>
    rw [Nat.cast_one, mul_one]
    exact Holds.turn hO ((hpow l).trans hσ1) (hw.mono hO (.perm (readFactors_turn x y hu))) hxy
      (fun h => hx ((hmem he x).1 h)) fun h => hy ((hmem he y).1 h)
  | @rest T x f =>
    rw [Nat.cast_one, mul_one]
    exact hw.rest hO (hs2 T)
  | @pick T x f hx =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact hw.pick
  | @lift T₁ T₂ l l' u m f h h' =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact hw.mono hO (readFactors_lift hG.σ_nonneg hO.c_pos.le hO.c_le h u)
  | @flip T₁ T₂ l u m f =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact hw.mono hO (readFactors_flip (evenThreads_mid.1 he).2.1)
  | @drop T₁ T₂ l m f =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    change Holds av V L w u m f (readFactors τ σ c (T₁ ++ ⟨l, []⟩ :: T₂))
    rw [readFactors_drop]
    exact hw
  | @perm T T' m f h =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact hw.mono hO (.perm (readFactors_perm h))

/-- **The bound along a run.** -/
theorem Run.holds (hO : ReadBounds av V L C c b s₀) {τ σ : ℝ} (hG : GoodExponents C c b s₀ τ σ) {s s' : Reading n}
    {W : List (Edge n)} {k : ℕ} (h : Run s W k s') (he : EvenThreads s.threads) {w : H} {u : ℝ}
    (hw : Holds av V L w u s'.moving s'.joined (readFactors τ σ c s'.threads)) :
    Holds av V L (actGates av W w) (u + (1 + Real.log L + Real.log C) * k) s.moving s.joined
      (readFactors τ σ c s.threads) := by
  induction h with
  | refl s =>
    rw [Nat.cast_zero, mul_zero, add_zero]
    exact hw
  | @head s s' s'' W g k k' h _ ih =>
    have h1 := h.holds hO hG he (ih (h.even he) hw)
    have h2 : actGates av (W ++ g) w = actGates av g (actGates av W w) := List.foldl_append
    rw [h2]
    refine h1.weaken (le_of_eq ?_)
    push_cast
    ring

/-! ## The start -/

/-- The sites of a list of links. -/
def edgeSites (d : List (Edge n)) : List (Fin n) := d.flatMap fun e => [e.1.1, e.1.2]

variable (V L) in
/-- The product of the powers for the links, as pairs of single sites. -/
def linksOp (τ : ℝ) (d : List (Edge n)) : H →L[ℂ] H := (d.map fun e => shiftRpow L (V {e.1.1, e.1.2}) τ).prod

variable (av V L) in
/-- The mean value of the factors `l` and the links `d` in the state after the averages over the blocks of `P`. -/
def linkForm (τ : ℝ) (P : List (Finset (Fin n))) (l : List (Factor n)) (d : List (Edge n)) (w : H) : ℝ :=
  (⟪w, (factorsOp V L P l * (avgs av P * linksOp V L τ d * avgs av P)) w⟫_ℂ).re

section Start

variable {τ σ u : ℝ} {P : List (Finset (Fin n))} {l : List (Factor n)} {d : List (Edge n)} {e : Edge n}
  {R₀ : List (Finset (Fin n))} {B B' : Finset (Fin n)} {w : H}

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem mem_edgeSites {x : Fin n} : x ∈ edgeSites d ↔ ∃ e ∈ d, x = e.1.1 ∨ x = e.1.2 := by simp [edgeSites]

variable (hO : ReadBounds av V L C c b s₀)
include hO

omit [FiniteDimensional ℂ H] in
theorem linksOp_nonneg (τ : ℝ) (hd : (edgeSites d).Nodup) : 0 ≤ linksOp V L τ d := by
  induction d with
  | nil => exact zero_le_one
  | cons e d ih =>
    have h1 : (e.1.1 :: e.1.2 :: edgeSites d).Nodup := hd
    simp only [List.nodup_cons, List.mem_cons, not_or] at h1
    have h2 : linksOp V L τ (e :: d) = shiftRpow L (V {e.1.1, e.1.2}) τ * linksOp V L τ d := List.prod_cons
    rw [h2]
    refine Commute.mul_nonneg (hO.pow_nonneg _ _) (ih h1.2.2) (Commute.list_prod_right _ _ fun Y hY => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hY
    refine hO.comm_pow (Finset.disjoint_left.2 fun t ht ht' => ?_) _ _
    have h3 : t ∈ edgeSites d := mem_edgeSites.2 ⟨g, hg, by simpa using ht'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [h1.1.2 h3, h1.2.1 h3]

omit [FiniteDimensional ℂ H] in
theorem linkForm_perm {P' : List (Finset (Fin n))} (hP : ValidP P) (h : P.Perm P') (w : H) :
    linkForm av V L τ P l d w = linkForm av V L τ P' l d w := by
  unfold linkForm
  rw [factorsOp_congr fun x _ => blockAt_perm h x, hO.avgs_perm hP.1 h]

omit hO [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The algebra on the left side of the start of one link. -/
theorem start_algebra_left {q p Q W K : H →L[ℂ] H} (h1 : Commute q K) (h2 : Commute p K) (h3 : Commute p Q)
    (h4 : Commute q Q) (h5 : Commute q W) :
    q * p * q * (K * (Q * W * Q)) = K * (q * Q * (p * W) * (q * Q)) := by
  have e1 : Commute (q * p * q) K := (h1.mul_left h2).mul_left h1
  have e2 : q * (Q * W * Q) = Q * W * (q * Q) := by
    rw [← mul_assoc, (h4.mul_right h5).eq, mul_assoc]
  rw [← mul_assoc, e1.eq, mul_assoc, mul_assoc (q * p), e2]
  congr 1
  calc q * p * (Q * W * (q * Q)) = q * (p * Q) * W * (q * Q) := by simp only [mul_assoc]
    _ = q * Q * (p * W) * (q * Q) := by rw [h3.eq]; simp only [mul_assoc]

omit hO [CompleteSpace H] [FiniteDimensional ℂ H] in
/-- The algebra on the right side of the start of one link. -/
theorem start_algebra_right {q p Q W K : H →L[ℂ] H} (hq : q * q = q) (h1 : Commute q K) (h4 : Commute q Q)
    (h5 : Commute q W) : p * q * (K * (Q * W * Q)) = p * K * (q * Q * W * (q * Q)) := by
  have e2 : q * Q * W * (q * Q) = q * (Q * W * Q) := by
    calc q * Q * W * (q * Q) = q * ((Q * W) * q) * Q := by simp only [mul_assoc]
      _ = q * q * (Q * W) * Q := by rw [← (h4.mul_right h5).eq]; simp only [mul_assoc]
      _ = _ := by rw [hq]; simp only [mul_assoc]
  rw [e2]
  calc p * q * (K * (Q * W * Q)) = p * (q * K) * (Q * W * Q) := by simp only [mul_assoc]
    _ = _ := by rw [h1.eq]; simp only [mul_assoc]

omit [FiniteDimensional ℂ H] in
/-- **The start of one link.** Its two blocks lose the sites of the link. -/
theorem linkForm_step_le (hP : Fits (B :: B' :: R₀) none l) (h₁ : e.1.1 ∈ B) (h₂ : e.1.2 ∈ B')
    (hl : e.1.1 ∉ factorSites l ∧ e.1.2 ∉ factorSites l) (hnd : (edgeSites d ++ factorSites l).Nodup)
    (hd : ∀ t ∈ edgeSites d, t ∉ B ∧ t ∉ B') (hτ : |τ| ≤ s₀)
    (hP' : Fits (splitP e B B' R₀) none ((e.1.1, e.1.2, τ) :: l)) (w : H) :
    linkForm av V L τ (B :: B' :: R₀) l (e :: d) w ≤
      C * linkForm av V L τ (splitP e B B' R₀) ((e.1.1, e.1.2, τ) :: l) d w := by
  have hBB : Disjoint B B' := (List.pairwise_cons.1 hP.valid.1).1 B' (by simp)
  have hm : ∀ t : Fin n, none ≠ some t := fun t => (Option.some_ne_none t).symm
  have hoff : ∀ D ∈ R₀, Disjoint D (B ∪ B') := disjoint_of_covered (P₀ := [B, B']) hP.valid fun t ht => by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [⟨B, by simp, ht⟩, ⟨B', by simp, ht⟩]
  have hlt : ∀ t ∈ factorSites l, t ∉ B ∧ t ∉ B' := fun t ht => by
    have h1 := blockAt_eq hP.valid (hP.rest t ht (hm t)) (Finset.mem_singleton_self t)
    constructor
    · intro h'
      rw [blockAt_eq hP.valid (A := B) (by simp) h'] at h1
      rw [h1, Finset.mem_singleton] at h₁
      exact hl.1 (h₁ ▸ ht)
    · intro h'
      rw [blockAt_eq hP.valid (A := B') (by simp) h'] at h1
      rw [h1, Finset.mem_singleton] at h₂
      exact hl.2 (h₂ ▸ ht)
  have hs1 : ({e.1.1} : Finset (Fin n)) ⊆ B := Finset.singleton_subset_iff.2 h₁
  have hs2 : ({e.1.2} : Finset (Fin n)) ⊆ B' := Finset.singleton_subset_iff.2 h₂
  have h1 := hO.start hs1 (Finset.singleton_nonempty _) hs2 (Finset.singleton_nonempty _) hBB τ hτ
  rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at h1
  -- the operators on the two blocks
  have aB : ActsIn av V L (B ∪ B') (av B) := .of_av hO Finset.subset_union_left
  have aB' : ActsIn av V L (B ∪ B') (av B') := .of_av hO Finset.subset_union_right
  have ae : ActsIn av V L (B ∪ B') (shiftRpow L (V ({e.1.1} ∪ {e.1.2})) τ) :=
    .of_pow hO (Finset.union_subset_union hs1 hs2) τ
  have aq : ActsIn av V L (B ∪ B') (av (B.erase e.1.1) * av {e.1.1} * (av (B'.erase e.1.2) * av {e.1.2})) :=
    ((ActsIn.of_av hO ((Finset.erase_subset _ _).trans Finset.subset_union_left)).mul
      (.of_av hO (hs1.trans Finset.subset_union_left))).mul
      ((ActsIn.of_av hO ((Finset.erase_subset _ _).trans Finset.subset_union_right)).mul
        (.of_av hO (hs2.trans Finset.subset_union_right)))
  -- the other operators
  have hR₀ : R₀.Pairwise Disjoint := (List.pairwise_cons.1 (List.pairwise_cons.1 hP.valid.1).2).2
  have hQ := hO.isStarProjection_avgs hR₀
  have cK : ∀ {X : H →L[ℂ] H}, ActsIn av V L (B ∪ B') X → Commute X (factorsOp V L (B :: B' :: R₀) l) := fun hX =>
    hX.commute_factorsOp fun t ht => by
      rw [hP.blockAt_rest ht (hm t), Finset.disjoint_singleton_left, Finset.mem_union, not_or]
      exact hlt t ht
  have cQ : ∀ {X : H →L[ℂ] H}, ActsIn av V L (B ∪ B') X → Commute X (avgs av R₀) := fun hX => hX.commute_avgs hoff
  have cW : ∀ {X : H →L[ℂ] H}, ActsIn av V L (B ∪ B') X → Commute X (linksOp V L τ d) := fun hX =>
    Commute.list_prod_right _ _ fun Y hY => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hY
      refine (hX _ (Finset.disjoint_left.2 fun t ht ht' => ?_)).2 _
      have h3 := hd t (mem_edgeSites.2 ⟨g, hg, by simpa using ht⟩)
      exact (Finset.mem_union.1 ht').elim h3.1 h3.2
  obtain ⟨hnd1, hnd2, hnd3⟩ := List.nodup_append.1 hnd
  have cKQ : Commute (factorsOp V L (B :: B' :: R₀) l) (avgs av R₀) := Commute.list_prod_left _ _ fun X hX => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hX
    exact Commute.list_prod_right _ _ fun Y hY => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hY
      exact hO.comm_factorOp_av hP.valid (by simp [hA]) f
  have cKW : Commute (factorsOp V L (B :: B' :: R₀) l) (linksOp V L τ d) := Commute.list_prod_left _ _ fun X hX => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hX
    exact Commute.list_prod_right _ _ fun Y hY => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hY
      refine hO.comm_pow (Finset.disjoint_left.2 fun t ht ht' => ?_) _ _
      have f1 : f.1 ∈ factorSites l := mem_factorSites.2 ⟨f, hf, Or.inl rfl⟩
      have f2 : f.2.1 ∈ factorSites l := mem_factorSites.2 ⟨f, hf, Or.inr rfl⟩
      rw [pairSet, hP.blockAt_rest f1 (hm _), hP.blockAt_rest f2 (hm _), Finset.mem_union, Finset.mem_singleton,
        Finset.mem_singleton] at ht
      have h3 : t ∈ edgeSites d := mem_edgeSites.2 ⟨g, hg, by simpa using ht'⟩
      rcases ht with rfl | rfl
      exacts [hnd3 _ h3 _ f1 rfl, hnd3 _ h3 _ f2 rfl]
  have hKn : 0 ≤ factorsOp V L (B :: B' :: R₀) l * (avgs av R₀ * linksOp V L τ d * avgs av R₀) := by
    refine Commute.mul_nonneg (hO.factorsOp_nonneg hP) ?_ ((cKQ.mul_right cKW).mul_right cKQ)
    have h2 := hQ.isSelfAdjoint.conjugate_le_conjugate (linksOp_nonneg hO τ hnd1)
    rwa [mul_zero, zero_mul] at h2
  have hcomm : ∀ {X : H →L[ℂ] H}, ActsIn av V L (B ∪ B') X →
      Commute X (factorsOp V L (B :: B' :: R₀) l * (avgs av R₀ * linksOp V L τ d * avgs av R₀)) := fun hX =>
    (cK hX).mul_right (((cQ hX).mul_right (cW hX)).mul_right (cQ hX))
  have key := re_inner_frame_le (G := 1) (.one _) hKn (.one_left _) (hcomm (((aB.mul aB').mul ae).mul (aB.mul aB')))
    (hcomm ((ae.mul aq).smul C)) (by rwa [one_mul, mul_one]) w
  rw [one_apply_eq_self] at key
  -- both sides in the form of the statement
  have e0 : linksOp V L τ (e :: d) = shiftRpow L (V ({e.1.1} ∪ {e.1.2})) τ * linksOp V L τ d := List.prod_cons
  have e1 : avgs av (B :: B' :: R₀) = av B * av B' * avgs av R₀ := by rw [avgs_cons, avgs_cons, mul_assoc]
  have e2 : avgs av (splitP e B B' R₀) =
      av (B.erase e.1.1) * av {e.1.1} * (av (B'.erase e.1.2) * av {e.1.2}) * avgs av R₀ := by
    rw [splitP, avgs_cons, avgs_cons, avgs_cons, avgs_cons]
    simp only [mul_assoc]
  have e3 : factorsOp V L (splitP e B B' R₀) ((e.1.1, e.1.2, τ) :: l) =
      shiftRpow L (V ({e.1.1} ∪ {e.1.2})) τ * factorsOp V L (B :: B' :: R₀) l := by
    rw [factorsOp_cons, factorOp, pairSet, hP'.blockAt_rest (x := e.1.1) (by simp [factorSites_cons]) (hm _),
      hP'.blockAt_rest (x := e.1.2) (by simp [factorSites_cons]) (hm _)]
    congr 1
    refine factorsOp_congr fun t ht => ?_
    rw [hP.blockAt_rest ht (hm t), hP'.blockAt_rest (by simp [factorSites_cons, ht]) (hm t)]
  have hsplit : splitP e B B' R₀ = [B.erase e.1.1, {e.1.1}, B'.erase e.1.2, {e.1.2}] ++ R₀ := rfl
  have hqq : av (B.erase e.1.1) * av {e.1.1} * (av (B'.erase e.1.2) * av {e.1.2}) *
      (av (B.erase e.1.1) * av {e.1.1} * (av (B'.erase e.1.2) * av {e.1.2})) =
      av (B.erase e.1.1) * av {e.1.1} * (av (B'.erase e.1.2) * av {e.1.2}) := by
    have h3 : ([B.erase e.1.1, {e.1.1}, B'.erase e.1.2, {e.1.2}] : List (Finset (Fin n))).Pairwise Disjoint :=
      (List.pairwise_append.1 (hsplit ▸ hP'.valid.1)).1
    have h4 := (hO.isStarProjection_avgs h3).isIdempotentElem.eq
    simpa only [avgs_cons, avgs_nil, mul_one, ← mul_assoc] using h4
  unfold linkForm
  rw [e0, e1, e2, e3, ← start_algebra_left (cK (aB.mul aB')) (cK ae) (cQ ae) (cQ (aB.mul aB')) (cW (aB.mul aB')),
    ← start_algebra_right hqq (cK aq) (cQ aq) (cW aq)]
  refine key.trans_eq ?_
  rw [smul_mul_assoc, Rqc.real_smul_clm_eq, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]

/-- **The start of all links.** The pairs of sites in `M` stay in one block. -/
theorem linkForm_links_le (hτ : |τ| ≤ s₀) {M : List (Fin n × Fin n)} : ∀ (d : List (Edge n)) (l : List (Factor n))
    (P : List (Finset (Fin n))), Fits P none l → (edgeSites d ++ factorSites l).Nodup →
      (edgeSites d).Pairwise (fun s t => ¬ SameBlock P s t) → (∀ p ∈ M, SameBlock P p.1 p.2) →
      (∀ p ∈ M, p.1 ∉ edgeSites d ∧ p.2 ∉ edgeSites d) →
      (∀ P', Fits P' none ((d.map fun e => (e.1.1, e.1.2, τ)) ++ l) → (∀ p ∈ M, SameBlock P' p.1 p.2) →
        form av V L P' ((d.map fun e => (e.1.1, e.1.2, τ)) ++ l) w ≤ Real.exp (u + potPhi P')) →
      linkForm av V L τ P l d w ≤ Real.exp (u + (1 + Real.log L + Real.log C) * d.length + potPhi P)
  | [], l, P, hP, _, _, hM, _, h => by
    have h1 : linkForm av V L τ P l [] w = form av V L P l w := by
      have e1 : linksOp V L τ ([] : List (Edge n)) = 1 := rfl
      unfold linkForm form
      rw [e1, mul_one, (hO.isStarProjection_avgs hP.valid.1).isIdempotentElem.eq]
    rw [h1, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact h P hP hM
  | e :: d, l, P, hP, hnd, hd, hM, hMd, h => by
    have hnd' : (e.1.1 :: e.1.2 :: (edgeSites d ++ factorSites l)).Nodup := hnd
    have hd' : (e.1.1 :: e.1.2 :: edgeSites d).Pairwise (fun s t => ¬ SameBlock P s t) := hd
    have hMd' : ∀ p ∈ M, p.1 ∉ e.1.1 :: e.1.2 :: edgeSites d ∧ p.2 ∉ e.1.1 :: e.1.2 :: edgeSites d := hMd
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnd'
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hd'
    simp only [List.mem_cons, not_or] at hMd'
    obtain ⟨⟨hab, had, hal⟩, ⟨hbd, hbl⟩, hnd1⟩ := hnd'
    obtain ⟨⟨dab, da⟩, db, hd1⟩ := hd'
    have hm : ∀ t : Fin n, none ≠ some t := fun t => (Option.some_ne_none t).symm
    have hB := blockAt_mem hP.valid e.1.1
    have hB' := blockAt_mem hP.valid e.1.2
    have h₁ := mem_blockAt_self hP.valid e.1.1
    have h₂ := mem_blockAt_self hP.valid e.1.2
    have hBB : blockAt P e.1.1 ≠ blockAt P e.1.2 := fun h => dab (mem_blockAt.1 (h ▸ h₂))
    have hdB : ∀ t ∈ edgeSites d, t ∉ blockAt P e.1.1 ∧ t ∉ blockAt P e.1.2 := fun t ht =>
      ⟨fun h' => da t ht (mem_blockAt.1 h'), fun h' => db t ht (mem_blockAt.1 h')⟩
    obtain ⟨R₀, hR₀⟩ := exists_perm_append_of_subset (P := P) (Q := [blockAt P e.1.1, blockAt P e.1.2]) (by simp [hBB])
      (by simp [hB, hB'])
    generalize blockAt P e.1.1 = B at *
    generalize blockAt P e.1.2 = B' at *
    have hF : Fits (B :: B' :: R₀) none l := hP.perm hR₀
    have hF' : Fits (splitP e B B' R₀) none ((e.1.1, e.1.2, τ) :: l) := by
      refine ⟨hF.valid.split h₁ h₂, ?_, fun t ht _ => ?_⟩
      · simp only [factorSites_cons, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hab, hal⟩, hbl, hF.nodup⟩
      · have ht' : t = e.1.1 ∨ t = e.1.2 ∨ t ∈ factorSites l := by simpa [factorSites_cons] using ht
        rcases ht' with rfl | rfl | ht'
        · simp [splitP]
        · simp [splitP]
        · have h3 := hF.rest t ht' (hm t)
          simp only [splitP, List.mem_cons] at h3 ⊢
          rcases h3 with h3 | h3 | h3
          · rw [← h3, Finset.mem_singleton] at h₁
            exact (hal (h₁ ▸ ht')).elim
          · rw [← h3, Finset.mem_singleton] at h₂
            exact (hbl (h₂ ▸ ht')).elim
          · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
    -- blocks of the new partition are parts of the old blocks
    have hfine : ∀ s t, SameBlock (splitP e B B' R₀) s t → SameBlock P s t := fun s t ⟨D, hD, hs, ht⟩ => by
      refine SameBlock.perm ?_ hR₀.symm
      simp only [splitP, List.mem_cons] at hD
      rcases hD with rfl | rfl | rfl | rfl | hD
      · exact ⟨B, by simp, Finset.mem_of_mem_erase hs, Finset.mem_of_mem_erase ht⟩
      · rw [Finset.mem_singleton] at hs ht
        exact ⟨B, by simp, hs ▸ h₁, ht ▸ h₁⟩
      · exact ⟨B', by simp, Finset.mem_of_mem_erase hs, Finset.mem_of_mem_erase ht⟩
      · rw [Finset.mem_singleton] at hs ht
        exact ⟨B', by simp, hs ▸ h₂, ht ▸ h₂⟩
      · exact ⟨D, by simp [hD], hs, ht⟩
    have hkeep : ∀ p ∈ M, SameBlock (splitP e B B' R₀) p.1 p.2 := fun p hp => by
      obtain ⟨⟨p1, p2, p3⟩, p4, p5, p6⟩ := hMd' p hp
      obtain ⟨D, hD, hs, ht⟩ := (hM p hp).perm hR₀
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hD
      rcases hD with rfl | rfl | hD
      · exact ⟨D.erase e.1.1, by simp [splitP], Finset.mem_erase.2 ⟨p1, hs⟩, Finset.mem_erase.2 ⟨p4, ht⟩⟩
      · exact ⟨D.erase e.1.2, by simp [splitP], Finset.mem_erase.2 ⟨p2, hs⟩, Finset.mem_erase.2 ⟨p5, ht⟩⟩
      · exact ⟨D, by simp [splitP, hD], hs, ht⟩
    have hperm : ((d.map fun e => ((e.1.1, e.1.2, τ) : Factor n)) ++ (e.1.1, e.1.2, τ) :: l).Perm
        (((e :: d).map fun e => ((e.1.1, e.1.2, τ) : Factor n)) ++ l) := List.perm_middle
    have ih := linkForm_links_le hτ d ((e.1.1, e.1.2, τ) :: l) (splitP e B B' R₀) hF' (by
        rw [factorSites_cons]
        refine (List.perm_middle.trans (List.perm_middle.cons _)).nodup_iff.2 ?_
        exact hnd) (hd1.imp fun h' h'' => h' (hfine _ _ h'')) hkeep
      (fun p hp => ⟨(hMd' p hp).1.2.2, (hMd' p hp).2.2.2⟩) fun P' hF1 hM1 =>
        (hO.form_le_of_factorsLe hF1 (.perm hperm) w).trans (h P' (hF1.of_le (.perm hperm)) hM1)
    have hφ : potPhi (splitP e B B' R₀) ≤ potPhi P + 1 := by
      rw [iter_potPhi_perm hR₀]
      have e1 := potPhi_erase_le h₁ (B'.erase e.1.2 :: {e.1.2} :: R₀)
      have e2 := potPhi_erase_le h₂ R₀
      change potPhi (B.erase e.1.1 :: {e.1.1} :: B'.erase e.1.2 :: {e.1.2} :: R₀) ≤ potPhi (B :: B' :: R₀) + 1
      rw [potPhi_cons B] at e1 ⊢
      linarith only [e1, e2]
    calc linkForm av V L τ P l (e :: d) w = linkForm av V L τ (B :: B' :: R₀) l (e :: d) w :=
          linkForm_perm hO hP.valid hR₀ w
      _ ≤ C * linkForm av V L τ (splitP e B B' R₀) ((e.1.1, e.1.2, τ) :: l) d w :=
          linkForm_step_le hO hF h₁ h₂ ⟨hal, hbl⟩ hnd1 hdB hτ hF' w
      _ ≤ C * Real.exp (u + (1 + Real.log L + Real.log C) * d.length + potPhi (splitP e B B' R₀)) :=
          mul_le_mul_of_nonneg_left ih (zero_le_one.trans hO.one_le_C)
      _ ≤ Real.exp (u + (1 + Real.log L + Real.log C) * d.length + potPhi P + (1 + Real.log L + Real.log C)) :=
          mul_exp_le hO.one_le_L hO.one_le_C (C_le_mul hO) hφ
      _ = _ := by
          congr 1
          rw [List.length_cons]
          push_cast
          ring

/-- **The pairs of sites inside one block** are inserted. -/
theorem form_pairs_le (hσ : σ ≤ 1) : ∀ (M : List (Fin n × Fin n)) (l : List (Factor n)) (P : List (Finset (Fin n))),
    Fits P none l → (factorSites ((M.map fun p => ((p.1, p.2, -σ) : Factor n)) ++ l)).Nodup →
      (∀ p ∈ M, SameBlock P p.1 p.2) →
      Holds av V L w u none none ((M.map fun p => ((p.1, p.2, -σ) : Factor n)) ++ l) →
      form av V L P l w ≤ Real.exp (u + (1 + Real.log L + Real.log C) * M.length + potPhi P)
  | [], l, P, hP, _, _, h => by
    rw [List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact h P hP fun e he => absurd he.symm (Option.some_ne_none e)
  | p :: M, l, P, hP, hnd, hM, h => by
    have hnd' : (p.1 :: p.2 :: factorSites ((M.map fun p => ((p.1, p.2, -σ) : Factor n)) ++ l)).Nodup := hnd
    have hperm : ((M.map fun p => ((p.1, p.2, -σ) : Factor n)) ++ (p.1, p.2, -σ) :: l).Perm
        (((p :: M).map fun p => ((p.1, p.2, -σ) : Factor n)) ++ l) := List.perm_middle
    simp only [List.nodup_cons, List.mem_cons, not_or, factorSites_append, List.mem_append] at hnd'
    obtain ⟨⟨hxy, hxM, hxl⟩, ⟨hyM, hyl⟩, -⟩ := hnd'
    obtain ⟨P', hP', hφ, hsame, hform⟩ := exists_turn hO hP hxy (hM p (by simp)) hxl hyl hσ w
    have hmem : ∀ q ∈ M, q.1 ∈ factorSites (M.map fun p => ((p.1, p.2, -σ) : Factor n)) ∧
        q.2 ∈ factorSites (M.map fun p => ((p.1, p.2, -σ) : Factor n)) := fun q hq =>
      ⟨mem_factorSites.2 ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, Or.inl rfl⟩,
        mem_factorSites.2 ⟨_, List.mem_map.2 ⟨q, hq, rfl⟩, Or.inr rfl⟩⟩
    have ih := form_pairs_le hσ M ((p.1, p.2, -σ) :: l) P' hP'
      ((FactorsLe.perm hperm).sites_perm.nodup_iff.2 hnd) (fun q hq => by
        obtain ⟨h1, h2⟩ := hmem q hq
        exact hsame _ _ (hM q (by simp [hq])) (fun h' => hxM (h' ▸ h1)) (fun h' => hyM (h' ▸ h1))
          (fun h' => hxM (h' ▸ h2)) fun h' => hyM (h' ▸ h2)) (h.mono hO (.perm hperm))
    calc form av V L P l w
        ≤ L * Real.exp (u + (1 + Real.log L + Real.log C) * M.length + potPhi P') :=
          hform.trans (mul_le_mul_of_nonneg_left ih hO.L_pos.le)
      _ ≤ Real.exp (u + (1 + Real.log L + Real.log C) * M.length + potPhi P + (1 + Real.log L + Real.log C)) :=
          mul_exp_le hO.one_le_L hO.one_le_C (L_le_mul hO) hφ
      _ = _ := by
          congr 1
          rw [List.length_cons]
          push_cast
          ring

/-- **The start.** The mean value of the links, from the bound for the factors of the threads before any gate is
read. -/
theorem linkForm_start_le (hG : GoodExponents C c b s₀ τ σ) (hP : ValidP P) {T : List (Thread n)} (hT : IsStart P d T)
    (hd : (edgeSites d).Pairwise fun s t => ¬ SameBlock P s t)
    (h : Holds av V L w u none none (readFactors τ σ c T)) :
    linkForm av V L τ P [] d w ≤ Real.exp (u + (1 + Real.log L + Real.log C) * (threadSites T).length + potPhi P) := by
  obtain ⟨M, hM, hlen, hperm⟩ := exists_start_factors hT.1 τ σ c
  have hnd := (FactorsLe.perm hperm).sites_perm.nodup_iff.2
    ((factorSites_readFactors (evenThreads_of_startsAs hT.1)).nodup_iff.2 hT.2)
  have hsites : factorSites (d.map fun e => ((e.1.1, e.1.2, τ) : Factor n)) = edgeSites d := by
    unfold factorSites edgeSites
    rw [List.flatMap_map]
  have hnd' := hnd
  rw [factorSites_append, hsites] at hnd'
  obtain ⟨-, hnd1, hnd2⟩ := List.nodup_append.1 hnd'
  have hκ : 0 ≤ 1 + Real.log L + Real.log C := by
    linarith only [Real.log_nonneg hO.one_le_L, Real.log_nonneg hO.one_le_C]
  have h1 := h.mono hO (.perm hperm)
  have hτ : |τ| ≤ s₀ := by
    rw [abs_of_nonneg hG.τ_nonneg]
    exact hG.τ_le.trans hG.σ_le
  have key := linkForm_links_le hO (M := M) (w := w) (u := u + (1 + Real.log L + Real.log C) * M.length) hτ d [] P
    ⟨hP, List.nodup_nil, fun x hx => absurd hx List.not_mem_nil⟩
    (by simpa [factorSites] using hnd1) hd hM (fun p hp => by
      have m1 : p.1 ∈ factorSites (M.map fun p => ((p.1, p.2, -σ) : Factor n)) :=
        mem_factorSites.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, Or.inl rfl⟩
      have m2 : p.2 ∈ factorSites (M.map fun p => ((p.1, p.2, -σ) : Factor n)) :=
        mem_factorSites.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, Or.inr rfl⟩
      exact ⟨fun h' => hnd2 _ m1 _ h' rfl, fun h' => hnd2 _ m2 _ h' rfl⟩) fun P' hF hM' => by
      rw [List.append_nil] at hF ⊢
      exact form_pairs_le hO (hG.σ_le.trans hO.s₀_le) M _ P' hF hnd hM' h1
  refine key.trans (Real.exp_le_exp.2 ?_)
  have h2 : ((M.length : ℝ) + d.length) ≤ (threadSites T).length := by
    have h3 : M.length + d.length ≤ (threadSites T).length := by omega
    exact_mod_cast h3
  linarith only [mul_le_mul_of_nonneg_left h2 hκ]

end Start

end StrongKDesign

end
