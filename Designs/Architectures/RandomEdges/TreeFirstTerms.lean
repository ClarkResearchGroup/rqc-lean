import Architectures.RandomEdges.TreeFirstEvents

/-!
# The terms of the first-life bound

Real-time own-gate words `ω` of length `L₁ + L₂ + L₃` at a site `z`; the seeding events of
`Architectures/RandomEdges/TreeFirstEvents.lean` read the first `L₁ + L₂` gates `W = wordInit ω`.

## Main definitions (namespace `StrongDesign`)

* `g1 c₁ ω`, `g2 c₁ c₂ ω`, `gK c₁ ω`: the indicators of `ev1 c₁`, `ev1 c₁ ∩ ev2 c₁ c₂`, `ev1 c₁ ∩ evK c₁`.
* `th1 c₁`, `th2 c₁ c₂`: the block times (`tau1` for `c₁`, `tau1 + j2 + 1` for `c₂`, the word length otherwise).

## Main results

* `IsDaryTree.stab1`, `IsDaryTree.stab2`: the stability hypotheses of `IsDaryTree.sum_firstW_block`.
* `IsDaryTree.term1`, `IsDaryTree.term2`, `IsDaryTree.termK`: the three terms as products of probabilities,
  e.g. `∑ pat, ∑ γ, firstW * g2 c₁ c₂ * (1 - 1_{S c₁}(block₁)) 1_{S c₂}(block₂) =
  P(ev1 c₁) P(ev2 c₁ c₂) (1 - P(S c₁)) P(S c₂)`.
-/

open Finset

noncomputable section

namespace StrongDesign

variable {n d H : ℕ} {root : Fin n} {par : Fin n → Fin n} {ht : Fin n → ℕ}

variable {z : Fin n} {L₁ L₂ L₃ ℓ : ℕ}

/-- The indicator of `ev1 c₁`. -/
def g1 (c₁ : Fin n) (ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z) : ℝ :=
  (ev1 root par z c₁ L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit (Rqc.wordInit ω))

/-- The indicator of `ev1 c₁ ∩ ev2 c₁ c₂`. -/
def g2 (c₁ c₂ : Fin n) (ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z) : ℝ :=
  g1 c₁ ω * (ev2 root par z c₁ c₂ L₂).indicator (fun _ => (1 : ℝ)) (win (Rqc.wordInit ω))

/-- The indicator of `ev1 c₁ ∩ evK c₁`. -/
def gK (c₁ : Fin n) (ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z) : ℝ :=
  g1 c₁ ω * (evK root par z c₁ L₂).indicator (fun _ => (1 : ℝ)) (win (Rqc.wordInit ω))

/-- Block times for the first term. -/
def th1 (c₁ c : ChildOf root par z) (ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z) : ℕ :=
  if c = c₁ then tau1 (Rqc.wordInit ω) else L₁ + L₂ + L₃

/-- Block times for the second term. -/
def th2 (c₁ c₂ c : ChildOf root par z) (ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z) : ℕ :=
  if c = c₁ then tau1 (Rqc.wordInit ω)
  else if c = c₂ then tau1 (Rqc.wordInit ω) + j2 c₁.1 (Rqc.wordInit ω) + 1 else L₁ + L₂ + L₃

theorem g1_ne_zero {c₁ : Fin n} {ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z} (h : g1 c₁ ω ≠ 0) :
    Rqc.wordInit (Rqc.wordInit ω) ∈ ev1 root par z c₁ L₁ :=
  Set.mem_of_indicator_ne_zero h

theorem win_init_apply (ω : Fin (L₁ + L₂ + L₃) → OwnGate root par z) (j : Fin L₂) (t : Fin (L₁ + L₂ + L₃))
    (ht : (t : ℕ) = tau1 (Rqc.wordInit ω) + j) : win (Rqc.wordInit ω) j = ω t := by
  rw [win_apply]
  exact congrArg ω (Fin.ext ht.symm)

/-- Agreement before `tau1` when the deviations are at times `≥ θ c ≥ tau1`. -/
theorem agree_init {ω ω' : Fin (L₁ + L₂ + L₃) → OwnGate root par z} (θ : ChildOf root par z → ℕ)
    (hθ : ∀ c, tau1 (Rqc.wordInit ω) ≤ θ c)
    (hdev : ∀ t : Fin (L₁ + L₂ + L₃), ω' t = ω t ∨ ∃ c : ChildOf root par z, θ c ≤ t ∧
      (ω t).1.1 ∈ ownEdges root par c.1 ∧ (ω' t).1.1 ∈ ownEdges root par c.1) :
    ∀ t : Fin (L₁ + L₂), (t : ℕ) < tau1 (Rqc.wordInit ω) → Rqc.wordInit ω' t = Rqc.wordInit ω t := by
  intro t ht
  rcases hdev (Fin.castAdd L₃ t) with h | ⟨c, hc, -, -⟩
  · exact h
  · exfalso
    have h1 := hθ c
    simp only [Fin.val_castAdd] at hc
    omega

theorem stab1 (c₁ : ChildOf root par z) :
    ∀ ω ω' : Fin (L₁ + L₂ + L₃) → OwnGate root par z, g1 c₁.1 ω ≠ 0 →
      (∀ t : Fin (L₁ + L₂ + L₃), ω' t = ω t ∨ ∃ c : ChildOf root par z, th1 c₁ c ω ≤ t ∧
        (ω t).1.1 ∈ ownEdges root par c.1 ∧ (ω' t).1.1 ∈ ownEdges root par c.1) →
      g1 c₁.1 ω' = g1 c₁.1 ω ∧ ∀ c, th1 c₁ c ω' = th1 c₁ c ω := by
  intro ω ω' _ hdev
  have hθ : ∀ c, tau1 (Rqc.wordInit ω) ≤ th1 c₁ c ω := by
    intro c
    unfold th1
    split_ifs
    · exact le_rfl
    · have := tau1_le (Rqc.wordInit ω); omega
  obtain ⟨hτ, hev⟩ := stab_ev1 c₁.2 (agree_init _ hθ hdev)
  refine ⟨indicator_one_congr_first hev, fun c => ?_⟩
  unfold th1
  rw [hτ]

theorem IsDaryTree.stab2 (T : IsDaryTree d H root par ht) (c₁ c₂ : ChildOf root par z) (hne : c₂ ≠ c₁) :
    ∀ ω ω' : Fin (L₁ + L₂ + L₃) → OwnGate root par z, g2 c₁.1 c₂.1 ω ≠ 0 →
      (∀ t : Fin (L₁ + L₂ + L₃), ω' t = ω t ∨ ∃ c : ChildOf root par z, th2 c₁ c₂ c ω ≤ t ∧
        (ω t).1.1 ∈ ownEdges root par c.1 ∧ (ω' t).1.1 ∈ ownEdges root par c.1) →
      g2 c₁.1 c₂.1 ω' = g2 c₁.1 c₂.1 ω ∧ ∀ c, th2 c₁ c₂ c ω' = th2 c₁ c₂ c ω := by
  intro ω ω' h0 hdev
  have hne' : c₂.1 ≠ c₁.1 := fun h => hne (Subtype.ext h)
  have hτL := tau1_le (Rqc.wordInit ω)
  have hθ : ∀ c, tau1 (Rqc.wordInit ω) ≤ th2 c₁ c₂ c ω := by
    intro c
    unfold th2
    split_ifs
    · exact le_rfl
    · omega
    · omega
  obtain ⟨hτ, hev⟩ := stab_ev1 c₁.2 (agree_init _ hθ hdev)
  have hdevW : ∀ j : Fin L₂, (j : ℕ) ≤ j2 c₁.1 (Rqc.wordInit ω) →
      win (Rqc.wordInit ω') j = win (Rqc.wordInit ω) j ∨
        (win (Rqc.wordInit ω') j ∉ relOff root par z c₁.1 ∧ win (Rqc.wordInit ω) j ∉ relOff root par z c₁.1) := by
    intro j hj
    let t : Fin (L₁ + L₂ + L₃) := ⟨tau1 (Rqc.wordInit ω) + j, by have := j.2; omega⟩
    have e1 : win (Rqc.wordInit ω) j = ω t := win_init_apply ω j t rfl
    have e2 : win (Rqc.wordInit ω') j = ω' t := win_init_apply ω' j t (by rw [hτ])
    rw [e1, e2]
    rcases hdev t with h | ⟨c, hc, hm, hm'⟩
    · exact Or.inl h
    · right
      have hcc : c = c₁ := by
        by_contra hcc
        unfold th2 at hc
        rw [ite_eq_right hcc] at hc
        split_ifs at hc
        · simp only [t] at hc; omega
        · simp only [t] at hc; have := j.2; omega
      subst hcc
      exact ⟨T.not_mem_relOff c.2 hm', T.not_mem_relOff c.2 hm⟩
  obtain ⟨hj2, hev2⟩ := T.stab_ev2 c₁.2 c₂.2 hne' hdevW
  refine ⟨?_, fun c => ?_⟩
  · unfold g2 g1
    rw [indicator_one_congr_first hev, indicator_one_congr_first hev2]
  · unfold th2
    rw [hτ, hj2]

/-! ## The terms -/

theorem wordEx_g1_eq (q : ℕ) (T : IsDaryTree d H root par ht) (hn : 2 ≤ n)
    (F : (Fin (L₁ + L₂) → OwnGate root par z) → ℝ) :
    Rqc.wordEx (ownW q root par z) (L₁ + L₂ + L₃) (fun ω => F (Rqc.wordInit ω)) =
      Rqc.wordEx (ownW q root par z) (L₁ + L₂) F :=
  Rqc.wordEx_init (T.sum_ownW hn q z) (L₁ + L₂) L₃ F

theorem IsDaryTree.wordEx_g1 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (c₁ : Fin n) :
    Rqc.wordEx (ownW q root par z) (L₁ + L₂ + L₃) (g1 (L₂ := L₂) (L₃ := L₃) c₁) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c₁ L₁) := by
  unfold g1
  rw [wordEx_g1_eq q T hn (fun W => (ev1 root par z c₁ L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W)),
    Rqc.wordEx_init (T.sum_ownW hn q z) L₁ L₂]
  rfl

theorem IsDaryTree.wordEx_g2 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {c₁ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) (c₂ : Fin n) :
    Rqc.wordEx (ownW q root par z) (L₁ + L₂ + L₃) (g2 c₁ c₂) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c₁ L₁) *
        Rqc.wordProb (ownW q root par z) L₂ (ev2 root par z c₁ c₂ L₂) := by
  unfold g2 g1
  rw [wordEx_g1_eq q T hn (fun W => (ev1 root par z c₁ L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) *
    (ev2 root par z c₁ c₂ L₂).indicator (fun _ => (1 : ℝ)) (win W)), T.wordEx_ev1_mul hn q hc₁]
  rfl

theorem IsDaryTree.wordEx_gK (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) {c₁ : Fin n}
    (hc₁ : c₁ ∈ daryChildren root par z) :
    Rqc.wordEx (ownW q root par z) (L₁ + L₂ + L₃) (gK c₁) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c₁ L₁) *
        Rqc.wordProb (ownW q root par z) L₂ (evK root par z c₁ L₂) := by
  unfold gK g1
  rw [wordEx_g1_eq q T hn (fun W => (ev1 root par z c₁ L₁).indicator (fun _ => (1 : ℝ)) (Rqc.wordInit W) *
    (evK root par z c₁ L₂).indicator (fun _ => (1 : ℝ)) (win W)), T.wordEx_ev1_mul hn q hc₁]
  rfl

/-- Block function of the first term. -/
def f1 (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ c : ChildOf root par z)
    (b : Fin ℓ → OwnGate root par c.1) : ℝ :=
  if c = c₁ then (S c.1).indicator (fun _ => (1 : ℝ)) b else 1

/-- Block function of the second term. -/
def f2 (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ c₂ c : ChildOf root par z)
    (b : Fin ℓ → OwnGate root par c.1) : ℝ :=
  (if c = c₁ then 1 - (S c.1).indicator (fun _ => (1 : ℝ)) b else 1) *
    (if c = c₂ then (S c.1).indicator (fun _ => (1 : ℝ)) b else 1)

theorem IsDaryTree.prod_wordEx_f1 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ : ChildOf root par z) :
    ∏ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f1 S c₁ c) =
      Rqc.wordProb (ownW q root par c₁.1) ℓ (S c₁.1) := by
  have h : ∀ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f1 S c₁ c) =
      if c = c₁ then Rqc.wordProb (ownW q root par c.1) ℓ (S c.1) else 1 := by
    intro c
    unfold f1
    split_ifs
    · rfl
    · exact Rqc.wordEx_const (T.sum_ownW hn q c.1) ℓ 1
  simp only [h]
  rw [Finset.prod_ite_eq' univ c₁, ite_eq_left (mem_univ _)]

theorem IsDaryTree.prod_wordEx_f2 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ c₂ : ChildOf root par z) (hne : c₂ ≠ c₁) :
    ∏ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f2 S c₁ c₂ c) =
      (1 - Rqc.wordProb (ownW q root par c₁.1) ℓ (S c₁.1)) * Rqc.wordProb (ownW q root par c₂.1) ℓ (S c₂.1) := by
  have h : ∀ c : ChildOf root par z, Rqc.wordEx (ownW q root par c.1) ℓ (f2 S c₁ c₂ c) =
      (if c = c₁ then 1 - Rqc.wordProb (ownW q root par c.1) ℓ (S c.1) else 1) *
        (if c = c₂ then Rqc.wordProb (ownW q root par c.1) ℓ (S c.1) else 1) := by
    intro c
    have h1 := T.sum_ownW hn q c.1
    unfold f2
    by_cases hc1 : c = c₁
    · have hc2 : c ≠ c₂ := fun h => hne (h.symm.trans hc1)
      simp only [ite_eq_left hc1, ite_eq_right hc2, mul_one]
      rw [Rqc.wordEx_sub, Rqc.wordEx_const h1]
      rfl
    · by_cases hc2 : c = c₂
      · simp only [ite_eq_right hc1, ite_eq_left hc2, one_mul]
        rfl
      · simp only [ite_eq_right hc1, ite_eq_right hc2, mul_one]
        exact Rqc.wordEx_const h1 ℓ 1
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ c₁, Finset.prod_ite_eq' univ c₂, ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)]

theorem prod_f1 (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ : ChildOf root par z)
    (B : ∀ c : ChildOf root par z, Fin ℓ → OwnGate root par c.1) :
    ∏ c : ChildOf root par z, f1 S c₁ c (B c) = (S c₁.1).indicator (fun _ => (1 : ℝ)) (B c₁) := by
  unfold f1
  rw [Finset.prod_ite_eq' univ c₁, ite_eq_left (mem_univ _)]

theorem prod_f2 (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ c₂ : ChildOf root par z)
    (B : ∀ c : ChildOf root par z, Fin ℓ → OwnGate root par c.1) :
    ∏ c : ChildOf root par z, f2 S c₁ c₂ c (B c) =
      (1 - (S c₁.1).indicator (fun _ => (1 : ℝ)) (B c₁)) * (S c₂.1).indicator (fun _ => (1 : ℝ)) (B c₂) := by
  unfold f2
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ c₁, Finset.prod_ite_eq' univ c₂, ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)]

/-- **First term.** -/
theorem IsDaryTree.term1 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ : ChildOf root par z) :
    ∑ pat : Fin (L₁ + L₂ + L₃) → OwnClass root par z,
      ∑ γ : (∀ i : OwnClass root par z, Fin (L₁ + L₂ + L₃ + ℓ) → ClassGate root par z i.1),
        firstW q pat γ * (g1 c₁.1 (rtOwn pat γ) *
          (S c₁.1).indicator (fun _ => (1 : ℝ)) (childBlock pat γ c₁ (tau1 (Rqc.wordInit (rtOwn pat γ))))) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c₁.1 L₁) *
        Rqc.wordProb (ownW q root par c₁.1) ℓ (S c₁.1) := by
  have h := T.sum_firstW_block q z (L := L₁ + L₂ + L₃) (g1 (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) c₁.1)
    (th1 (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) c₁) (stab1 c₁) (f1 S c₁)
  rw [T.wordEx_g1 hn q c₁.1, T.prod_wordEx_f1 hn q S c₁] at h
  rw [← h]
  refine sum_congr rfl fun pat _ => sum_congr rfl fun γ _ => ?_
  rw [prod_f1 S c₁ (fun c => childBlock pat γ c (th1 c₁ c (rtOwn pat γ))), mul_assoc]
  unfold th1
  rw [ite_eq_left rfl]

/-- **Second term.** -/
theorem IsDaryTree.term2 (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ)
    (S : ∀ c : Fin n, Set (Fin ℓ → OwnGate root par c)) (c₁ c₂ : ChildOf root par z) (hne : c₂ ≠ c₁) :
    ∑ pat : Fin (L₁ + L₂ + L₃) → OwnClass root par z,
      ∑ γ : (∀ i : OwnClass root par z, Fin (L₁ + L₂ + L₃ + ℓ) → ClassGate root par z i.1),
        firstW q pat γ * (g2 c₁.1 c₂.1 (rtOwn pat γ) *
          ((1 - (S c₁.1).indicator (fun _ => (1 : ℝ))
              (childBlock pat γ c₁ (tau1 (Rqc.wordInit (rtOwn pat γ))))) *
            (S c₂.1).indicator (fun _ => (1 : ℝ)) (childBlock pat γ c₂
              (tau1 (Rqc.wordInit (rtOwn pat γ)) + j2 c₁.1 (Rqc.wordInit (rtOwn pat γ)) + 1)))) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c₁.1 L₁) *
        Rqc.wordProb (ownW q root par z) L₂ (ev2 root par z c₁.1 c₂.1 L₂) *
          ((1 - Rqc.wordProb (ownW q root par c₁.1) ℓ (S c₁.1)) * Rqc.wordProb (ownW q root par c₂.1) ℓ (S c₂.1)) := by
  have h := T.sum_firstW_block q z (L := L₁ + L₂ + L₃) (g2 (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) c₁.1 c₂.1)
    (th2 (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) c₁ c₂) (T.stab2 c₁ c₂ hne) (f2 S c₁ c₂)
  rw [T.wordEx_g2 hn q c₁.2, T.prod_wordEx_f2 hn q S c₁ c₂ hne] at h
  rw [← h]
  refine sum_congr rfl fun pat _ => sum_congr rfl fun γ _ => ?_
  rw [prod_f2 S c₁ c₂ (fun c => childBlock pat γ c (th2 c₁ c₂ c (rtOwn pat γ))), mul_assoc]
  unfold th2
  rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl]

/-- **The failure term.** -/
theorem IsDaryTree.termK (T : IsDaryTree d H root par ht) (hn : 2 ≤ n) (q : ℕ) (c₁ : ChildOf root par z) :
    ∑ pat : Fin (L₁ + L₂ + L₃) → OwnClass root par z,
      ∑ γ : (∀ i : OwnClass root par z, Fin (L₁ + L₂ + L₃ + ℓ) → ClassGate root par z i.1),
        firstW q pat γ * gK c₁.1 (rtOwn pat γ) =
      Rqc.wordProb (ownW q root par z) L₁ (ev1 root par z c₁.1 L₁) *
        Rqc.wordProb (ownW q root par z) L₂ (evK root par z c₁.1 L₂) := by
  rw [T.sum_firstW_rt q z _ ℓ (gK (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) c₁.1), T.wordEx_gK hn q c₁.2]

end StrongDesign
