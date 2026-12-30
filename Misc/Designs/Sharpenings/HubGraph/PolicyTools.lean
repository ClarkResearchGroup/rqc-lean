import Misc.Designs.Sharpenings.HubGraph.Defs

/-!
# Random edges of a hub graph: means over the lists of a policy

Rules for `polMean`, and the comparison of the support chain with a function that decreases on average (`polMean_state_le`).
-/

open Matrix MeasureTheory Finset

noncomputable section

namespace StrongDesign.HubGraph

open BlockEquilibration StrongKDesign Graphical WeakPairs WeakPairs.Cover

variable {n N m q : ℕ}

/-! ## Linearity and monotonicity -/

private theorem polMean_cons (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (f : List (Edge N) → ℝ) :
    polMean v s (k + 1) U f = ∑ e, v (s + k) U e * polMean v s k (del U e) fun S => f (e :: S) := rfl

theorem polMean_mono {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (s k : ℕ) (U : Finset (Fin N))
    {f g : List (Edge N) → ℝ} (h : ∀ S, S.length = k → f S ≤ g S) : polMean v s k U f ≤ polMean v s k U g := by
  have key : ∀ (k : ℕ) (U : Finset (Fin N)) (f g : List (Edge N) → ℝ), (∀ S, S.length = k → f S ≤ g S) →
      polMean v s k U f ≤ polMean v s k U g := by
    intro k
    induction k with
    | zero => exact fun U f g h => h [] rfl
    | succ k ih =>
      intro U f g h
      rw [polMean_cons, polMean_cons]
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hv _ _ _)
      exact ih (del U e) (fun S => f (e :: S)) (fun S => g (e :: S)) fun S hS =>
        h (e :: S) (by rw [List.length_cons, hS])
  exact key k U f g h

theorem polMean_add (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (f g : List (Edge N) → ℝ) :
    polMean v s k U (fun S => f S + g S) = polMean v s k U f + polMean v s k U g := by
  induction k generalizing U f g with
  | zero => rfl
  | succ k ih =>
    rw [polMean_cons, polMean_cons, polMean_cons, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    exact (congrArg (fun x => v (s + k) U e * x) (ih (del U e) (fun S => f (e :: S)) fun S => g (e :: S))).trans
      (mul_add _ _ _)

theorem polMean_const_mul (v : Policy N) (s k : ℕ) (U : Finset (Fin N)) (a : ℝ) (f : List (Edge N) → ℝ) :
    polMean v s k U (fun S => a * f S) = a * polMean v s k U f := by
  induction k generalizing U f with
  | zero => rfl
  | succ k ih =>
    rw [polMean_cons, polMean_cons, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    exact (congrArg (fun x => v (s + k) U e * x) (ih (del U e) fun S => f (e :: S))).trans (mul_left_comm _ _ _)

theorem polMean_sum {ι : Type*} (I : Finset ι) (v : Policy N) (s k : ℕ) (U : Finset (Fin N))
    (f : ι → List (Edge N) → ℝ) : polMean v s k U (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, polMean v s k U (f i) := by
  induction k generalizing U f with
  | zero => rfl
  | succ k ih =>
    have h1 : polMean v s (k + 1) U (fun S => ∑ i ∈ I, f i S) =
        ∑ e, v (s + k) U e * ∑ i ∈ I, polMean v s k (del U e) fun S => f i (e :: S) := by
      rw [polMean_cons]
      exact sum_congr rfl fun e _ => congrArg (fun x => v (s + k) U e * x) (ih (del U e) fun i S => f i (e :: S))
    have h2 : ∑ e, v (s + k) U e * ∑ i ∈ I, polMean v s k (del U e) (fun S => f i (e :: S)) =
        ∑ i ∈ I, ∑ e, v (s + k) U e * polMean v s k (del U e) fun S => f i (e :: S) :=
      (sum_congr rfl fun e _ => mul_sum _ _ _).trans sum_comm
    exact h1.trans h2

/-- The total mass is at most one. -/
theorem polMean_le_const {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (h1 : ∀ t U, ∑ e, v t U e ≤ 1) (s k : ℕ)
    (U : Finset (Fin N)) {f : List (Edge N) → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ S, S.length = k → f S ≤ a) :
    polMean v s k U f ≤ a := by
  have key : ∀ (k : ℕ) (U : Finset (Fin N)) (f : List (Edge N) → ℝ), (∀ S, S.length = k → f S ≤ a) →
      polMean v s k U f ≤ a := by
    intro k
    induction k with
    | zero => exact fun U f h => h [] rfl
    | succ k ih =>
      intro U f h
      rw [polMean_cons]
      have h2 : ∀ e, polMean v s k (del U e) (fun S => f (e :: S)) ≤ a := fun e =>
        ih (del U e) (fun S => f (e :: S)) fun S hS => h (e :: S) (by rw [List.length_cons, hS])
      calc ∑ e, v (s + k) U e * polMean v s k (del U e) (fun S => f (e :: S))
          ≤ ∑ e, v (s + k) U e * a := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h2 e) (hv _ _ _)
        _ = (∑ e, v (s + k) U e) * a := (sum_mul _ _ _).symm
        _ ≤ a := mul_le_of_le_one_left ha (h1 _ _)
  exact key k U f h

/-! ## Splitting the list -/

theorem polMean_comp (v : Policy N) (s a b : ℕ) (U : Finset (Fin N)) (f : List (Edge N) → ℝ) :
    polMean v s (a + b) U f =
      polMean v (s + b) a U fun S₁ => polMean v s b (Cover.rest U S₁) fun S₂ => f (S₁ ++ S₂) := by
  induction a generalizing U f with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    have h1 : a + 1 + b = a + b + 1 := by omega
    have h2 : s + (a + b) = s + b + a := by omega
    rw [h1, polMean_cons v s (a + b), polMean_cons v (s + b) a, h2]
    exact sum_congr rfl fun e _ => congrArg (fun x => v (s + b + a) U e * x) (ih (del U e) fun S => f (e :: S))

/-- The number of the sites in `U` that no gate of the list touches does not increase, and `rest` is compatible with `++`. -/
theorem rest_append (U : Finset (Fin N)) (S₁ S₂ : List (Edge N)) :
    Cover.rest U (S₁ ++ S₂) = Cover.rest (Cover.rest U S₁) S₂ := by
  induction S₁ generalizing U with
  | nil => rfl
  | cons e S₁ ih => exact ih (del U e)

/-! ## Functions of the state that decrease on average -/

/-- The first gate of the list `e :: S` acts first. -/
private theorem suppEx_reverse_cons (e : Edge N) (S : List (Edge N)) (F : (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    suppEx q (e :: S).reverse F = ∑ mk, wt q mk * suppEx q S.reverse fun φ => F (φ ∘ gateS e mk) := by
  rw [List.reverse_cons, suppEx_append, suppEx_cons]
  simp only [suppEx_nil, Function.comp_id]

/-- `P t U B B'` is a function of the number `t` of the gates to come, of the untouched sites and of two supports that are
driven by the same outcomes. If no gate raises it on average, its mean at the end is at most its value at the start. `I` is
a property of the two supports that every gate keeps, for example `B ⊆ B'`. -/
theorem polMean_state_le {v : Policy N} (hv : ∀ t U e, 0 ≤ v t U e) (hq : 1 ≤ q)
    (I : Finset (Fin N) → Finset (Fin N) → Prop)
    (hI : ∀ (e : Edge N) (mk : Mark) (B B' : Finset (Fin N)), I B B' → I (gateS e mk B) (gateS e mk B'))
    (P : ℕ → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → ℝ) (s k : ℕ)
    (hstep : ∀ t, s ≤ t → t < s + k → ∀ U B B', I B B' →
      ∑ e, v t U e * ∑ mk, wt q mk * P t (del U e) (gateS e mk B) (gateS e mk B') ≤ P (t + 1) U B B')
    (U B B' : Finset (Fin N)) (h : I B B') :
    polMean v s k U (fun S => suppEx q S.reverse fun φ => P s (Cover.rest U S) (φ B) (φ B')) ≤ P (s + k) U B B' := by
  have key : ∀ k : ℕ, (∀ t, s ≤ t → t < s + k → ∀ U B B', I B B' →
      ∑ e, v t U e * ∑ mk, wt q mk * P t (del U e) (gateS e mk B) (gateS e mk B') ≤ P (t + 1) U B B') →
      ∀ U B B' : Finset (Fin N), I B B' →
        polMean v s k U (fun S => suppEx q S.reverse fun φ => P s (Cover.rest U S) (φ B) (φ B')) ≤ P (s + k) U B B' := by
    intro k
    induction k with
    | zero =>
      intro _ U B B' _
      have h2 : polMean v s 0 U (fun S => suppEx q S.reverse fun φ => P s (Cover.rest U S) (φ B) (φ B')) =
          suppEx q [] fun φ => P s U (φ B) (φ B') := rfl
      rw [h2, suppEx_nil]
      exact le_rfl
    | succ k ih =>
      intro hst U B B' h
      have hlast := hst (s + k) (Nat.le_add_right s k) (by omega) U B B' h
      have hst' : ∀ t, s ≤ t → t < s + k → ∀ U B B', I B B' →
          ∑ e, v t U e * ∑ mk, wt q mk * P t (del U e) (gateS e mk B) (gateS e mk B') ≤ P (t + 1) U B B' :=
        fun t h2 h3 => hst t h2 (by omega)
      refine le_trans ?_ hlast
      rw [polMean_cons]
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hv _ _ _)
      obtain ⟨G, hG⟩ : ∃ G : Mark → List (Edge N) → ℝ, G = fun mk S => suppEx q S.reverse fun φ =>
        P s (Cover.rest (del U e) S) (φ (gateS e mk B)) (φ (gateS e mk B')) := ⟨_, rfl⟩
      have h2 : ∀ S : List (Edge N), (suppEx q (e :: S).reverse fun φ => P s (Cover.rest U (e :: S)) (φ B) (φ B')) =
          ∑ mk, wt q mk * G mk S := by
        intro S
        rw [hG]
        exact suppEx_reverse_cons e S fun φ => P s (Cover.rest U (e :: S)) (φ B) (φ B')
      have h3 : polMean v s k (del U e)
          (fun S => suppEx q (e :: S).reverse fun φ => P s (Cover.rest U (e :: S)) (φ B) (φ B')) =
            ∑ mk, wt q mk * polMean v s k (del U e) (G mk) := by
        rw [funext h2, polMean_sum]
        exact sum_congr rfl fun mk _ => polMean_const_mul v s k (del U e) (wt q mk) (G mk)
      refine h3.trans_le (sum_le_sum fun mk _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hq mk))
      rw [hG]
      exact ih hst' (del U e) (gateS e mk B) (gateS e mk B') (hI e mk B B' h)
  exact key k hstep U B B' h

/-- The support chain after the list `S₁ ++ S₂`: first `S₁`, then `S₂`. -/
theorem suppEx_append_reverse (S₁ S₂ : List (Edge N)) (F : (Finset (Fin N) → Finset (Fin N)) → ℝ) :
    suppEx q (S₁ ++ S₂).reverse F = suppEx q S₁.reverse fun φ₁ => suppEx q S₂.reverse fun φ₂ => F (φ₂ ∘ φ₁) := by
  rw [List.reverse_append, suppEx_append]

/-! ## The law `w` and a policy -/

/-- While `t` is large, every edge has a probability close to `w e`. -/
theorem IsPolicy.le_of_large {ε ξ : ℝ} {w : Edge N → ℝ} {v : Policy N} (h : IsPolicy ε w v) (hw : ∀ e, 0 ≤ w e)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) {t : ℕ} (hN : 1 ≤ N) (ht : 6 * (N : ℝ) ≤ ξ * t) (U : Finset (Fin N)) (e : Edge N) :
    v t U e ≤ (1 + ξ) * w e := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h2 : ξ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hξ1 ht0
  have ht6 : (6 : ℝ) ≤ t := by linarith only [h2, ht, hN']
  have htpos : (0 : ℝ) < t := by linarith only [ht6]
  have ht1 : 1 ≤ t := by
    have h3 : (1 : ℝ) ≤ t := by linarith only [ht6]
    exact_mod_cast h3
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * N / t := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have hy1 : y ≤ ξ / 3 := by
    rw [hy, div_le_iff₀ htpos]
    linarith only [ht]
  have h3 := h.upper_two t U e ht1
  rw [← hy] at h3
  have h4 : (1 + y) ^ 2 ≤ 1 + ξ := by
    have h5 : (1 + y) ^ 2 ≤ (1 + ξ / 3) ^ 2 := pow_le_pow_left₀ (by linarith only [hy0]) (by linarith only [hy1]) 2
    have h6 : ξ * ξ ≤ 1 * ξ := mul_le_mul_of_nonneg_right hξ1 hξ.le
    have h7 : (1 + ξ / 3) ^ 2 = 1 + 2 / 3 * ξ + ξ * ξ / 9 := by ring
    linarith only [h5, h6, h7, hξ]
  have h5 := mul_le_mul_of_nonneg_left h4 (hw e)
  linarith only [h3, h5]

/-- The constants `(ε₀, L)` of a `GoodWeight` can be replaced by weaker ones. -/
theorem GoodWeight.mono {c C ε₀ ε₀' L L' : ℝ} {blk : Fin N → Fin m} {w : Edge N → ℝ} (h : GoodWeight c C ε₀ L blk w)
    (hε : ε₀ ≤ ε₀') (hL : L' ≤ L) : GoodWeight c C ε₀' L' blk w := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨h.nonneg, h.sum_one, h.blocks, h.symm, h.card_ge, h.le, h.ge, fun x => ?_, h.conn, ?_⟩
  · have h2 : (0 : ℝ) ≤ 2 / N := div_nonneg zero_le_two hN
    have h3 := mul_le_mul_of_nonneg_right hε h2
    have h4 := h.rate_ge x
    linarith only [h3, h4]
  · obtain ⟨a, ha⟩ := h.hub
    exact ⟨a, fun x hx => ⟨(div_le_div_of_nonneg_right hL hN).trans (ha x hx).1, (ha x hx).2⟩⟩

end StrongDesign.HubGraph

end
