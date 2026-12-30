import RqcLean.Haar.Weingarten.CycleSum

/-!
# Contractions of tensors, and the Weingarten function for large dimension

## Main results

* **`norm_sum_prod_le`**: a closed contraction of tensors in which every index joins two different tensors is at most the
  product of their Hilbert–Schmidt norms.
* **`norm_contraction_le`**: the same for contractions given by two permutations, as in the Weingarten formula. Contractions
  that join a tensor to itself vanish if the tensors are traceless.
* **`exists_sum_norm_Wg_le`**: `∑_τ |Wg σ τ| ≤ C / d^k` for large `d`.
-/

noncomputable section

namespace StrongKDesign.MatchingStrongRelative

/-! ## Contractions of tensors -/

section Contraction

variable {E V F ι : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype ι]
  [DecidableEq ι]

omit [Fintype E] in
/-- The functions `y` on the indices `i f` that agree with `x` outside `insert (i f₀) S`, sorted by the value at `f₀`. -/
theorem sum_filter_insert (i : F → E) (hi : Function.Injective i) (S : Finset E) (f₀ : F) (h₀ : i f₀ ∉ S) (x : E → ι)
    (g : (F → ι) → ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y : F → ι => ∀ f, i f ∉ insert (i f₀) S → y f = x (i f)), g y =
      ∑ c, ∑ y ∈ Finset.univ.filter (fun y : F → ι => ∀ f, i f ∉ S → y f = Function.update x (i f₀) c (i f)), g y := by
  refine (Finset.sum_fiberwise _ (fun y : F → ι => y f₀) g).symm.trans ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hc⟩ f hf
    by_cases hff : f = f₀
    · rw [hff, Function.update_self]
      exact hc
    · have hne : i f ≠ i f₀ := fun h' => hff (hi h')
      rw [Function.update_of_ne hne]
      exact h f fun h' => (Finset.mem_insert.1 h').elim hne hf
  · intro h
    refine ⟨fun f hf => ?_, ?_⟩
    · have hne : i f ≠ i f₀ := fun h' => hf (Finset.mem_insert.2 (Or.inl h'))
      have h1 := h f fun h' => hf (Finset.mem_insert_of_mem h')
      rwa [Function.update_of_ne hne] at h1
    · have h1 := h f₀ h₀
      rwa [Function.update_self] at h1

/-- The inequality for the sums over the indices in `S`, with the other indices fixed. -/
theorem sum_prod_le_of_finset (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (t : ∀ v : V, ({e : E // a e = v ∨ b e = v} → ι) → ℝ) (ht : ∀ v y, 0 ≤ t v y) (S : Finset E) :
    ∀ x : E → ι, ∑ y ∈ Finset.univ.filter (fun y : E → ι => ∀ e, e ∉ S → y e = x e), ∏ v, t v (fun e => y e.1) ≤
      ∏ v, √(∑ y ∈ Finset.univ.filter (fun y : {e : E // a e = v ∨ b e = v} → ι => ∀ e, e.1 ∉ S → y e = x e.1),
        t v y ^ 2) := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have h1 : Finset.univ.filter (fun y : E → ι => ∀ e, e ∉ (∅ : Finset E) → y e = x e) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun e => h e (Finset.notMem_empty e), fun h e _ => congrFun h e⟩
    have h2 : ∀ v, Finset.univ.filter (fun y : {e : E // a e = v ∨ b e = v} → ι =>
        ∀ e, e.1 ∉ (∅ : Finset E) → y e = x e.1) = {fun e => x e.1} := by
      intro v
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun e => h e (Finset.notMem_empty e.1), fun h e _ => congrFun h e⟩
    rw [h1, Finset.sum_singleton]
    refine le_of_eq (Finset.prod_congr rfl fun v _ => ?_)
    rw [h2 v, Finset.sum_singleton]
    exact (Real.sqrt_sq (ht v _)).symm
  | insert e S he ih =>
    intro x
    obtain ⟨N, hN⟩ : ∃ N : V → ι → ℝ, ∀ v c, N v c =
        ∑ y ∈ Finset.univ.filter (fun y : {e : E // a e = v ∨ b e = v} → ι =>
          ∀ e', e'.1 ∉ S → y e' = Function.update x e c e'.1), t v y ^ 2 := ⟨_, fun _ _ => rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : V → ℝ, ∀ v, M v =
        ∑ y ∈ Finset.univ.filter (fun y : {e : E // a e = v ∨ b e = v} → ι =>
          ∀ e', e'.1 ∉ insert e S → y e' = x e'.1), t v y ^ 2 := ⟨_, fun _ => rfl⟩
    have hN0 : ∀ v c, 0 ≤ N v c := fun v c => by
      rw [hN]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hM1 : ∀ v, a e = v ∨ b e = v → M v = ∑ c, N v c := fun v hv => by
      simp only [hM, hN]
      exact sum_filter_insert (fun e' : {e : E // a e = v ∨ b e = v} => e'.1) Subtype.val_injective S ⟨e, hv⟩ he x _
    have hM2 : ∀ v, ¬ (a e = v ∨ b e = v) → ∀ c, N v c = M v := by
      intro v hv c
      rw [hM, hN]
      refine Finset.sum_congr (Finset.filter_congr fun y _ => forall_congr' fun e' => ?_) fun _ _ => rfl
      have hne : e'.1 ≠ e := fun h => by
        have h2 : a e'.1 = v ∨ b e'.1 = v := e'.2
        rw [h] at h2
        exact hv h2
      rw [Function.update_of_ne hne, Finset.mem_insert, or_iff_right hne]
    have hs : ∑ y ∈ Finset.univ.filter (fun y : E → ι => ∀ e', e' ∉ insert e S → y e' = x e'),
        ∏ v, t v (fun e => y e.1) =
        ∑ c, ∑ y ∈ Finset.univ.filter (fun y : E → ι => ∀ e', e' ∉ S → y e' = Function.update x e c e'),
          ∏ v, t v (fun e => y e.1) :=
      sum_filter_insert (fun e' : E => e') Function.injective_id S e he x _
    have hsplit : ∀ G : V → ℝ, ∏ v, G v =
        G (a e) * (G (b e) * ∏ v ∈ (Finset.univ.erase (a e)).erase (b e), G v) := fun G => by
      rw [Finset.mul_prod_erase _ G (Finset.mem_erase.2 ⟨(hab e).symm, Finset.mem_univ _⟩),
        Finset.mul_prod_erase _ G (Finset.mem_univ _)]
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∏ v ∈ (Finset.univ.erase (a e)).erase (b e), √(M v) := ⟨_, rfl⟩
    have hR0 : 0 ≤ R := by
      rw [hR]
      exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hRc : ∀ c, ∏ v ∈ (Finset.univ.erase (a e)).erase (b e), √(N v c) = R := fun c => by
      rw [hR]
      refine Finset.prod_congr rfl fun v hv => ?_
      have h1 := Finset.mem_erase.1 hv
      have h2 := Finset.mem_erase.1 h1.2
      rw [hM2 v (fun h => h.elim (fun h => h2.1 h.symm) fun h => h1.1 h.symm) c]
    have hsq : ∀ v, ∑ c, √(N v c) ^ 2 = ∑ c, N v c := fun v =>
      Finset.sum_congr rfl fun c _ => Real.sq_sqrt (hN0 v c)
    have hstep : ∀ c, ∑ y ∈ Finset.univ.filter (fun y : E → ι => ∀ e', e' ∉ S → y e' = Function.update x e c e'),
        ∏ v, t v (fun e => y e.1) ≤ ∏ v, √(N v c) := fun c => by
      simp only [hN]
      exact ih (Function.update x e c)
    have hfin : ∑ y ∈ Finset.univ.filter (fun y : E → ι => ∀ e', e' ∉ insert e S → y e' = x e'),
        ∏ v, t v (fun e => y e.1) ≤ ∏ v, √(M v) :=
      calc _ = _ := hs
        _ ≤ ∑ c, ∏ v, √(N v c) := Finset.sum_le_sum fun c _ => hstep c
        _ = ∑ c, √(N (a e) c) * √(N (b e) c) * R := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have h : ∏ v, √(N v c) = √(N (a e) c) * (√(N (b e) c) *
                ∏ v ∈ (Finset.univ.erase (a e)).erase (b e), √(N v c)) := hsplit fun v => √(N v c)
            rw [hRc c] at h
            rw [h, mul_assoc]
        _ = (∑ c, √(N (a e) c) * √(N (b e) c)) * R := (Finset.sum_mul _ _ _).symm
        _ ≤ √(M (a e)) * √(M (b e)) * R := by
            refine mul_le_mul_of_nonneg_right ?_ hR0
            have h : ∑ c, √(N (a e) c) * √(N (b e) c) ≤ √(∑ c, √(N (a e) c) ^ 2) * √(∑ c, √(N (b e) c) ^ 2) :=
              Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun c => √(N (a e) c)) (fun c => √(N (b e) c))
            rw [hsq (a e), hsq (b e), ← hM1 (a e) (Or.inl rfl), ← hM1 (b e) (Or.inr rfl)] at h
            exact h
        _ = ∏ v, √(M v) := by
            have h : ∏ v, √(M v) = √(M (a e)) * (√(M (b e)) *
                ∏ v ∈ (Finset.univ.erase (a e)).erase (b e), √(M v)) := hsplit fun v => √(M v)
            rw [← hR] at h
            rw [h, mul_assoc]
    simp only [hM] at hfin
    exact hfin

/-- The inequality for the sums over all indices. -/
theorem sum_prod_le_of_nonneg (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (t : ∀ v : V, ({e : E // a e = v ∨ b e = v} → ι) → ℝ) (ht : ∀ v y, 0 ≤ t v y) (x : E → ι) :
    ∑ y : E → ι, ∏ v, t v (fun e => y e.1) ≤ ∏ v, √(∑ y, t v y ^ 2) := by
  have h := sum_prod_le_of_finset a b hab t ht Finset.univ x
  have h1 : Finset.univ.filter (fun y : E → ι => ∀ e, e ∉ (Finset.univ : Finset E) → y e = x e) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ e he => absurd (Finset.mem_univ e) he
  have h2 : ∀ v, Finset.univ.filter (fun y : {e : E // a e = v ∨ b e = v} → ι =>
      ∀ e, e.1 ∉ (Finset.univ : Finset E) → y e = x e.1) = Finset.univ := fun v =>
    Finset.filter_true_of_mem fun _ _ e he => absurd (Finset.mem_univ e.1) he
  simp only [h1, h2] at h
  exact h

end Contraction

/-- **Contractions without loops.** The index `e` joins the tensors `a e ≠ b e`. By induction on the set of indices: sum
over one index first, with the Cauchy–Schwarz inequality for the two tensors that contain it. -/
theorem norm_sum_prod_le {E V ι : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype ι]
    (a b : E → V) (hab : ∀ e, a e ≠ b e) (T : ∀ v : V, ({e : E // a e = v ∨ b e = v} → ι) → ℂ) :
    ‖∑ x : E → ι, ∏ v, T v fun e => x e.1‖ ≤ ∏ v, √(∑ y, ‖T v y‖ ^ 2) := by
  classical
  have h1 : ‖∑ x : E → ι, ∏ v, T v fun e => x e.1‖ ≤ ∑ x : E → ι, ∏ v, ‖T v fun e => x e.1‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_prod _ _).le)
  refine h1.trans ?_
  rcases isEmpty_or_nonempty (E → ι) with h | h
  · have h0 : ∑ x : E → ι, ∏ v, ‖T v fun e => x e.1‖ = 0 := Finset.sum_eq_zero fun x _ => (h.false x).elim
    rw [h0]
    exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  · exact h.elim fun x => sum_prod_le_of_nonneg a b hab (fun v y => ‖T v y‖) (fun _ _ => norm_nonneg _) x

/-! ## Contractions given by two permutations -/

/-- A sum over functions vanishes if it vanishes for each choice of the values away from `a`. -/
theorem sum_eq_zero_of_sum_update {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (a : α) (F : (α → ι) → ℂ)
    (h : ∀ x, ∑ c, F (Function.update x a c) = 0) : ∑ x, F x = 0 := by
  let g : (α → ι) × ι → (α → ι) × ι := fun p => (Function.update p.1 a p.2, p.1 a)
  have hg : Function.Involutive g := fun p => by
    refine Prod.ext ?_ ?_
    · change Function.update (Function.update p.1 a p.2) a (p.1 a) = p.1
      rw [Function.update_idem, Function.update_eq_self]
    · change Function.update p.1 a p.2 a = p.2
      rw [Function.update_self]
  have h1 : ∑ p : (α → ι) × ι, F (Function.update p.1 a p.2) = ∑ p : (α → ι) × ι, F p.1 :=
    Equiv.sum_comp (Function.Involutive.toPerm g hg) fun p => F p.1
  have h2 : ∑ p : (α → ι) × ι, F (Function.update p.1 a p.2) = 0 :=
    (Fintype.sum_prod_type _).trans (Finset.sum_eq_zero fun x _ => h x)
  have h3 : ∑ p : (α → ι) × ι, F p.1 = (Fintype.card ι : ℂ) * ∑ x, F x := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine (Finset.sum_const (F x)).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  rw [h1, h3] at h2
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Finset.sum_eq_zero fun x _ => (hι.false (x a)).elim
  · exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- A sum over the functions on a disjoint union. -/
theorem sum_sum_arrow {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
    (F : (α ⊕ β → ι) → ℂ) : ∑ x, F x = ∑ i : α → ι, ∑ j : β → ι, F (Sum.elim i j) := by
  refine ((Equiv.sumArrowEquivProdArrow α β ι).symm.sum_comp F).symm.trans ((Fintype.sum_prod_type _).trans ?_)
  rfl

/-- A sum of nonnegative terms over the range of an injective map is at most the sum over all terms. -/
theorem sum_comp_le_of_injective {α β : Type*} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Injective f)
    {g : β → ℝ} (hg : ∀ b, 0 ≤ g b) : ∑ a, g (f a) ≤ ∑ b, g b := by
  have h : ∑ b ∈ Finset.univ.map ⟨f, hf⟩, g b = ∑ a, g (f a) := Finset.sum_map _ _ _
  rw [← h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg b

section Slots

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {P P' : V → ℕ}

/-- **Contractions with a loop.** The tensor `v` has the slots `⟨v, m⟩`, `m < P v`, and `⟨v, m⟩`, `m < P' v`, and `τ` joins
them. If `τ` joins two slots of one tensor, and the tensors are traceless, then the contraction vanishes. -/
theorem sum_prod_eq_zero_of_loop (G : ∀ v, (Fin (P v) → ι) → (Fin (P' v) → ι) → ℂ)
    (hG : ∀ (v : V) (r : Fin (P v)) (s : Fin (P' v)) (I : Fin (P v) → ι) (I' : Fin (P' v) → ι),
      ∑ c : ι, G v (Function.update I r c) (Function.update I' s c) = 0)
    (τ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) {b : Σ v, Fin (P' v)} (hb : (τ b).1 = b.1) :
    ∑ i : (Σ v, Fin (P v)) → ι, ∏ v, G v (fun m => i ⟨v, m⟩) (fun m => i (τ ⟨v, m⟩)) = 0 := by
  obtain ⟨v, s⟩ := b
  have hex : ∀ a : Σ v, Fin (P v), a.1 = v → ∃ r : Fin (P v), a = ⟨v, r⟩ := by
    rintro ⟨w, r⟩ h
    change w = v at h
    subst h
    exact ⟨r, rfl⟩
  obtain ⟨r, hr⟩ := hex _ hb
  refine sum_eq_zero_of_sum_update (⟨v, r⟩ : Σ v, Fin (P v)) _ fun i => ?_
  -- the other tensors do not contain the index
  have h1 : ∀ c w, w ≠ v → G w (fun m => Function.update i ⟨v, r⟩ c ⟨w, m⟩)
      (fun m => Function.update i ⟨v, r⟩ c (τ ⟨w, m⟩)) = G w (fun m => i ⟨w, m⟩) (fun m => i (τ ⟨w, m⟩)) := by
    intro c w hw
    refine congrArg₂ (G w) (funext fun m => ?_) (funext fun m => ?_)
    · exact Function.update_of_ne (fun h => hw (congrArg Sigma.fst h)) _ _
    · refine Function.update_of_ne (fun h => ?_) _ _
      rw [← hr] at h
      exact hw (congrArg Sigma.fst (τ.injective h))
  have h2 : ∀ c, G v (fun m => Function.update i ⟨v, r⟩ c ⟨v, m⟩) (fun m => Function.update i ⟨v, r⟩ c (τ ⟨v, m⟩)) =
      G v (Function.update (fun m => i ⟨v, m⟩) r c) (Function.update (fun m => i (τ ⟨v, m⟩)) s c) := by
    intro c
    refine congrArg₂ (G v) (funext fun m => ?_) (funext fun m => ?_)
    · by_cases hm : m = r
      · rw [hm, Function.update_self, Function.update_self]
      · have hne : (⟨v, m⟩ : Σ v, Fin (P v)) ≠ ⟨v, r⟩ := fun h => hm (by simpa using h)
        rw [Function.update_of_ne hm, Function.update_of_ne hne]
    · by_cases hm : m = s
      · rw [hm, hr, Function.update_self, Function.update_self]
      · have hne : τ ⟨v, m⟩ ≠ ⟨v, r⟩ := fun h => by
          rw [← hr] at h
          have h' := τ.injective h
          exact hm (by simpa using h')
        rw [Function.update_of_ne hm, Function.update_of_ne hne]
  calc ∑ c, ∏ w, G w (fun m => Function.update i ⟨v, r⟩ c ⟨w, m⟩) (fun m => Function.update i ⟨v, r⟩ c (τ ⟨w, m⟩))
      = ∑ c, (∏ w ∈ Finset.univ.erase v, G w (fun m => i ⟨w, m⟩) (fun m => i (τ ⟨w, m⟩))) *
          G v (Function.update (fun m => i ⟨v, m⟩) r c) (Function.update (fun m => i (τ ⟨v, m⟩)) s c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ v), h2 c]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w hw => ?_) rfl
        exact h1 c w (Finset.ne_of_mem_erase hw)
    _ = 0 := by rw [← Finset.mul_sum, hG, mul_zero]

/-- The tensor that contains the first end of an index: rows `inl`, columns `inr`. -/
def slotFst (P : V → ℕ) : (Σ v, Fin (P v)) ⊕ (Σ v, Fin (P v)) → V := Sum.elim (fun a => a.1) fun a => a.1

/-- The tensor that contains the second end of an index. -/
def slotSnd (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) : (Σ v, Fin (P v)) ⊕ (Σ v, Fin (P v)) → V :=
  Sum.elim (fun a => (τ.symm a).1) fun a => (σ.symm a).1

omit [Fintype V] [DecidableEq V] in
theorem slotSnd_inl (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) (b : Σ v, Fin (P' v)) :
    slotSnd τ σ (Sum.inl (τ b)) = b.1 := congrArg Sigma.fst (τ.symm_apply_apply b)

omit [Fintype V] [DecidableEq V] in
theorem slotSnd_inr (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) (b : Σ v, Fin (P' v)) :
    slotSnd τ σ (Sum.inr (σ b)) = b.1 := congrArg Sigma.fst (σ.symm_apply_apply b)

/-- The indices of the tensor `v`, sorted by slots. -/
def slotVal (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) (v : V)
    (y : {e : (Σ v, Fin (P v)) ⊕ (Σ v, Fin (P v)) // slotFst P e = v ∨ slotSnd τ σ e = v} → ι) :
    ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) :=
  ((fun m => y ⟨Sum.inl ⟨v, m⟩, Or.inl rfl⟩, fun m => y ⟨Sum.inl (τ ⟨v, m⟩), Or.inr (slotSnd_inl τ σ ⟨v, m⟩)⟩),
    (fun m => y ⟨Sum.inr ⟨v, m⟩, Or.inl rfl⟩, fun m => y ⟨Sum.inr (σ ⟨v, m⟩), Or.inr (slotSnd_inr τ σ ⟨v, m⟩)⟩))

omit [Fintype V] [DecidableEq V] [Fintype ι] in
theorem slotVal_injective (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) (v : V) :
    Function.Injective (slotVal (ι := ι) τ σ v) := by
  intro y y' h
  have h1 := congrArg Prod.fst (congrArg Prod.fst h)
  have h2 := congrArg Prod.snd (congrArg Prod.fst h)
  have h3 := congrArg Prod.fst (congrArg Prod.snd h)
  have h4 := congrArg Prod.snd (congrArg Prod.snd h)
  have hfst : ∀ a : Σ v, Fin (P v), a.1 = v → ∃ m : Fin (P v), a = ⟨v, m⟩ := by
    rintro ⟨w, m⟩ h
    change w = v at h
    subst h
    exact ⟨m, rfl⟩
  have hsnd : ∀ (ρ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) (a : Σ v, Fin (P v)), (ρ.symm a).1 = v →
      ∃ m : Fin (P' v), a = ρ ⟨v, m⟩ := by
    intro ρ a h
    obtain ⟨b, hb⟩ : ∃ b, b = ρ.symm a := ⟨_, rfl⟩
    rw [← hb] at h
    have ha : a = ρ b := by rw [hb, Equiv.apply_symm_apply]
    obtain ⟨w, m⟩ := b
    change w = v at h
    subst h
    exact ⟨m, ha⟩
  funext e
  obtain ⟨e, he⟩ := e
  rcases e with a | a
  · rcases he with he' | he'
    · obtain ⟨m, rfl⟩ := hfst a he'
      exact congrFun h1 m
    · obtain ⟨m, rfl⟩ := hsnd τ a he'
      exact congrFun h2 m
  · rcases he with he' | he'
    · obtain ⟨m, rfl⟩ := hfst a he'
      exact congrFun h3 m
    · obtain ⟨m, rfl⟩ := hsnd σ a he'
      exact congrFun h4 m

omit [Fintype V] [DecidableEq V] in
/-- Without loops the two ends of each index are in different tensors. -/
theorem slotFst_ne_slotSnd {τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))} (h1 : ¬ ∃ b, (τ b).1 = b.1)
    (h2 : ¬ ∃ b, (σ b).1 = b.1) (e : (Σ v, Fin (P v)) ⊕ (Σ v, Fin (P v))) : slotFst P e ≠ slotSnd τ σ e := by
  rcases e with a | a
  · intro h
    change a.1 = (τ.symm a).1 at h
    exact h1 ⟨τ.symm a, (congrArg Sigma.fst (τ.apply_symm_apply a)).trans h⟩
  · intro h
    change a.1 = (σ.symm a).1 at h
    exact h2 ⟨σ.symm a, (congrArg Sigma.fst (σ.apply_symm_apply a)).trans h⟩

/-- The sum of squares over the slots of one tensor is at most the sum over all its entries. -/
theorem sum_slotVal_le (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) (v : V)
    (F : ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) → ℂ) :
    ∑ y, ‖F (slotVal τ σ v y)‖ ^ 2 ≤ ∑ s, ‖F s‖ ^ 2 := by
  exact sum_comp_le_of_injective (slotVal_injective τ σ v) (g := fun s => ‖F s‖ ^ 2) fun _ => sq_nonneg _

/-- The Cauchy–Schwarz bound for tensors joined without loops. -/
theorem norm_sum_slotVal_le (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v)))
    (B : ∀ v, ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) → ℂ)
    (hab : ∀ e, slotFst P e ≠ slotSnd τ σ e) :
    ‖∑ x : (Σ v, Fin (P v)) ⊕ (Σ v, Fin (P v)) → ι, ∏ v, B v (slotVal τ σ v fun e => x e.1)‖ ≤
      ∏ v, √(∑ s, ‖B v s‖ ^ 2) :=
  (norm_sum_prod_le (slotFst P) (slotSnd τ σ) hab fun v y => B v (slotVal τ σ v y)).trans
    (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun v _ =>
      Real.sqrt_le_sqrt (sum_slotVal_le τ σ v (B v)))

/-- The sum over all indices, written with the rows and the columns separately. -/
theorem sum_slotVal_eq (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v)))
    (B : ∀ v, ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) → ℂ) :
    ∑ x : (Σ v, Fin (P v)) ⊕ (Σ v, Fin (P v)) → ι, ∏ v, B v (slotVal τ σ v fun e => x e.1) =
      ∑ i : (Σ v, Fin (P v)) → ι, ∑ j : (Σ v, Fin (P v)) → ι,
        ∏ v, B v ((fun m => i ⟨v, m⟩, fun m => i (τ ⟨v, m⟩)), (fun m => j ⟨v, m⟩, fun m => j (σ ⟨v, m⟩))) :=
  sum_sum_arrow fun x => ∏ v, B v (slotVal τ σ v fun e => x e.1)

/-- **Contractions of traceless tensors.** The tensor `v` has `P v` rows and `P v` columns of the first kind, and `P' v` rows
and `P' v` columns of the second kind. The permutations `τ` and `σ` join the rows and the columns of the second kind to those
of the first kind. -/
theorem norm_contraction_le
    (B : ∀ v, ((Fin (P v) → ι) × (Fin (P' v) → ι)) × ((Fin (P v) → ι) × (Fin (P' v) → ι)) → ℂ)
    (hrow : ∀ (v : V) (r : Fin (P v)) (s : Fin (P' v)) (I : Fin (P v) → ι) (I' : Fin (P' v) → ι)
      (y : (Fin (P v) → ι) × (Fin (P' v) → ι)), ∑ c : ι, B v ((Function.update I r c, Function.update I' s c), y) = 0)
    (hcol : ∀ (v : V) (r : Fin (P v)) (s : Fin (P' v)) (x : (Fin (P v) → ι) × (Fin (P' v) → ι)) (I : Fin (P v) → ι)
      (I' : Fin (P' v) → ι), ∑ c : ι, B v (x, (Function.update I r c, Function.update I' s c)) = 0)
    (τ σ : (Σ v, Fin (P' v)) ≃ (Σ v, Fin (P v))) :
    ‖∑ i : (Σ v, Fin (P v)) → ι, ∑ j : (Σ v, Fin (P v)) → ι,
      ∏ v, B v ((fun m => i ⟨v, m⟩, fun m => i (τ ⟨v, m⟩)), (fun m => j ⟨v, m⟩, fun m => j (σ ⟨v, m⟩)))‖ ≤
      ∏ v, √(∑ s, ‖B v s‖ ^ 2) := by
  have h0 : 0 ≤ ∏ v, √(∑ s, ‖B v s‖ ^ 2) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  by_cases h1 : ∃ b, (τ b).1 = b.1
  · obtain ⟨b, hb⟩ := h1
    refine (norm_eq_zero.2 ?_).le.trans h0
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => ?_)
    exact sum_prod_eq_zero_of_loop
      (fun v I I' => B v ((I, I'), (fun m => j ⟨v, m⟩, fun m => j (σ ⟨v, m⟩)))) (fun v r s I I' => hrow v r s I I' _) τ hb
  by_cases h2 : ∃ b, (σ b).1 = b.1
  · obtain ⟨b, hb⟩ := h2
    refine (norm_eq_zero.2 ?_).le.trans h0
    refine Finset.sum_eq_zero fun i _ => ?_
    exact sum_prod_eq_zero_of_loop
      (fun v I I' => B v ((fun m => i ⟨v, m⟩, fun m => i (τ ⟨v, m⟩)), (I, I'))) (fun v r s I I' => hcol v r s _ I I') σ hb
  rw [← sum_slotVal_eq τ σ B]
  exact norm_sum_slotVal_le τ σ B (slotFst_ne_slotSnd h1 h2)

end Slots

/-! ## The Weingarten function for large dimension -/

/-- The sum of the entries of the Gram matrix in one row, without the diagonal and divided by `d ^ k`, is at most `1 / 2` for
large `d`. -/
theorem glueGamma_le_half {d k : ℕ} (h : 2 * k ^ 2 + k + 1 ≤ d) : Rqc.Weingarten.glueGamma d k ≤ 1 / 2 := by
  have hd : ((2 * k ^ 2 + k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast h
  push_cast at hd
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 := sq_nonneg (k : ℝ)
  have hd0 : (0 : ℝ) < d := by linarith only [hd, hk0, hk2]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (k : ℝ) * (k - 1) / (2 * d) := ⟨_, rfl⟩
  have h1 := Rqc.Weingarten.glueGamma_le_exp d k
  rw [← ht] at h1
  have h2 : t ≤ 1 / 4 := by
    rw [ht, div_le_iff₀ (by linarith only [hd0])]
    nlinarith only [hd, hk0]
  have h3 := Real.add_one_le_exp (-t)
  have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h5 := Real.exp_pos t
  have h6 : 3 / 4 * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
    mul_le_mul_of_nonneg_right (by linarith only [h2, h3]) h5.le
  rw [h4] at h6
  linarith only [h1, h6]

/-- The sum of the absolute values in one row of the Gram matrix. -/
theorem sum_norm_gram {d : ℕ} (hd : 0 < d) (k : ℕ) (ρ : Equiv.Perm (Fin k)) :
    ∑ τ, ‖Rqc.Weingarten.gram d k ρ τ‖ = (d : ℝ) ^ k * (1 + Rqc.Weingarten.glueGamma d k) :=
  calc ∑ τ, ‖Rqc.Weingarten.gram d k ρ τ‖ = ∑ τ, (d : ℝ) ^ Rqc.Weingarten.numCycles (Equiv.mulLeft ρ⁻¹ τ) := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [Rqc.Weingarten.gram_eq_pow_numCycles, norm_pow, Complex.norm_natCast, Equiv.coe_mulLeft]
    _ = ∑ τ, (d : ℝ) ^ Rqc.Weingarten.numCycles τ :=
        Equiv.sum_comp (Equiv.mulLeft ρ⁻¹) fun τ => (d : ℝ) ^ Rqc.Weingarten.numCycles τ
    _ = _ := Rqc.Weingarten.sum_pow_numCycles_eq hd k

/-- The rows of the Weingarten matrix are summable with the bound `C / d ^ k`: the Gram matrix is `d ^ k (1 + E)` and the
sum of the absolute values in each row of `E` is at most `1 / 2` for large `d`. -/
theorem exists_sum_norm_Wg_le (k : ℕ) : ∃ (C : ℝ) (d₀ : ℕ), 0 ≤ C ∧ ∀ d, d₀ ≤ d → ∀ σ : Equiv.Perm (Fin k),
    ∑ τ, ‖Rqc.Weingarten.Wg d k σ τ‖ ≤ C / (d : ℝ) ^ k := by
  refine ⟨2, 2 * k ^ 2 + k + 1, by norm_num, fun d hd σ => ?_⟩
  have hkd : k ≤ d := (Nat.le_succ_of_le (Nat.le_add_left k (2 * k ^ 2))).trans hd
  have hd1 : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hd
  have hdk : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (by exact_mod_cast hd1) k
  have hγ := glueGamma_le_half hd
  -- the equation `Wg · gram = 1` in the row `σ`
  have h1 : ∀ τ, 2 * (‖Rqc.Weingarten.Wg d k σ τ‖ * (d : ℝ) ^ k) ≤ (if σ = τ then 1 else 0 : ℝ) +
      ∑ ρ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖ := by
    intro τ
    have h := congrFun (congrFun (Rqc.Weingarten.Wg_mul_gram_of_le hkd) σ) τ
    rw [Matrix.mul_apply, Matrix.one_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ τ),
      Rqc.Weingarten.gram_self] at h
    have h2 := eq_sub_of_add_eq h
    have h3 : ‖Rqc.Weingarten.Wg d k σ τ‖ * (d : ℝ) ^ k = ‖Rqc.Weingarten.Wg d k σ τ * (d : ℂ) ^ k‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h4 : ‖if σ = τ then (1 : ℂ) else 0‖ ≤ (if σ = τ then 1 else 0 : ℝ) := by
      by_cases hστ : σ = τ
      · rw [ite_eq_left hστ, ite_eq_left hστ, norm_one]
      · rw [ite_eq_right hστ, ite_eq_right hστ, norm_zero]
    have h5 : ‖∑ ρ ∈ Finset.univ.erase τ, Rqc.Weingarten.Wg d k σ ρ * Rqc.Weingarten.gram d k ρ τ‖ ≤
        ∑ ρ ∈ Finset.univ.erase τ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => (norm_mul _ _).le)
    have h6 : ‖Rqc.Weingarten.Wg d k σ τ‖ * (d : ℝ) ^ k ≤ (if σ = τ then 1 else 0 : ℝ) +
        ∑ ρ ∈ Finset.univ.erase τ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖ := by
      rw [h3, h2]
      exact (norm_sub_le _ _).trans (add_le_add h4 h5)
    have h7 : ‖Rqc.Weingarten.Wg d k σ τ‖ * (d : ℝ) ^ k +
        ∑ ρ ∈ Finset.univ.erase τ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖ =
        ∑ ρ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖ := by
      have h8 : ‖Rqc.Weingarten.gram d k τ τ‖ = (d : ℝ) ^ k := by
        rw [Rqc.Weingarten.gram_self, norm_pow, Complex.norm_natCast]
      rw [← h8]
      exact Finset.add_sum_erase _ (fun ρ => ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖)
        (Finset.mem_univ τ)
    linarith only [h6, h7]
  -- the sum over the row
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ τ, ‖Rqc.Weingarten.Wg d k σ τ‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 2 * (S * (d : ℝ) ^ k) ≤ 1 + S * ((d : ℝ) ^ k * (1 + Rqc.Weingarten.glueGamma d k)) := by
    calc 2 * (S * (d : ℝ) ^ k) = ∑ τ, 2 * (‖Rqc.Weingarten.Wg d k σ τ‖ * (d : ℝ) ^ k) := by
          rw [hS, Finset.sum_mul, Finset.mul_sum]
      _ ≤ ∑ τ, ((if σ = τ then 1 else 0 : ℝ) +
            ∑ ρ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖) := Finset.sum_le_sum fun τ _ => h1 τ
      _ = 1 + ∑ τ, ∑ ρ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ‖Rqc.Weingarten.gram d k ρ τ‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ σ)]
      _ = 1 + ∑ ρ, ‖Rqc.Weingarten.Wg d k σ ρ‖ * ∑ τ, ‖Rqc.Weingarten.gram d k ρ τ‖ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ = _ := by
          simp only [sum_norm_gram hd1]
          rw [← Finset.sum_mul, ← hS]
  have h3 : S * (d : ℝ) ^ k * Rqc.Weingarten.glueGamma d k ≤ S * (d : ℝ) ^ k * (1 / 2) :=
    mul_le_mul_of_nonneg_left hγ (mul_nonneg hS0 hdk.le)
  rw [← hS, le_div_iff₀ hdk]
  linarith only [h2, h3]

end StrongKDesign.MatchingStrongRelative

end
