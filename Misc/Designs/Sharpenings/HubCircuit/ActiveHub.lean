import Misc.Designs.Sharpenings.HubCircuit.ActiveAlgebra

/-!
# The chain of active sets on the whole circuit

Proof of the statement `ActiveHub` (`Misc/Designs/Sharpenings/HubCircuit/Defs.lean`): if the scramblers of a cell and of the hub mix
and the layers in the middle bring the sites outside the hub to equilibrium, then the circuit mixes.

The proof goes backwards in time and compares the mean of a test function with a number that does not depend on the start.
Write `ε = 2^(-a)`; an equilibrium state has no active site in a given set of `a` sites with probability at most `ε`.

## Main results

* `mix_prod`: from a nonempty start, the law at the end is close to the product law.
* `run_hub_le`: the gates of the hub, from a state with an active site in the hub.
* `run_rest`, `cellLaw_dist`: the law of the sites outside the hub after the gates in the cells.
* `run_hubEmpty_le`: after the gates in the cells the hub is empty with small probability.
* `hub_core`: the comparison for the whole circuit.
* `activeHub`: the statement `ActiveHub`.
-/

noncomputable section

namespace StrongDesign

namespace HubCircuit

namespace Active

/-! ## Averages -/

theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ≤ 1 :=
  abs_le.2 ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

theorem avg_mem {β : Type} [Fintype β] (p h : β → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hh : ∀ y, 0 ≤ h y ∧ h y ≤ 1) : 0 ≤ ∑ y, p y * h y ∧ ∑ y, p y * h y ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (hh y).1
  · rw [← hp1]
    exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hp0 y) (hh y).2

section Runs

variable {V : Type} [DecidableEq V]

theorem run_const_add (C : PairChain) (S : List (V × V)) (B : ℝ) (u : (V → Bool) → ℝ) (x : V → Bool) :
    run C S (fun y => B + u y) x = B + run C S u x :=
  (run_add C S (fun _ => B) u x).trans (congrArg (fun r => r + run C S u x) (run_const C S B x))

/-- Two functions that differ by at most `B + u`. -/
theorem run_near (C : PairChain) (S : List (V × V)) {f f' u : (V → Bool) → ℝ} {B : ℝ}
    (h : ∀ y, |f y - f' y| ≤ B + u y) (x : V → Bool) : |run C S f x - run C S f' x| ≤ B + run C S u x := by
  have h1 := run_abs_sub_le C S (f := f) (f' := f') (u := fun y => B + u y) h x
  rw [run_const_add] at h1
  exact h1

/-- A function that differs from a constant by at most `B + u`. -/
theorem run_near_const (C : PairChain) (S : List (V × V)) {f u : (V → Bool) → ℝ} {B c : ℝ}
    (h : ∀ y, |f y - c| ≤ B + u y) (x : V → Bool) : |run C S f x - c| ≤ B + run C S u x := by
  have h1 := run_near C S (f := f) (f' := fun _ => c) h x
  rw [run_const] at h1
  exact h1

/-! ## The chain does not leave the nonempty states -/

/-- A pair with an active site keeps an active site. -/
def Keeps (C : PairChain) : Prop := ∀ x y b₁ b₂ : Bool, (x || y) = true → C.K x y b₁ b₂ ≠ 0 → (b₁ || b₂) = true

/-- A gate with both sites in `P`, or both outside `P`, does not remove the last active site of `P`. -/
theorem keeps_update {C : PairChain} (hC : Keeps C) (P : V → Prop) {e : V × V} (he : e.1 ≠ e.2) (hPe : P e.1 ↔ P e.2)
    (x : V → Bool) (hx : ∃ v, P v ∧ x v = true) (b₁ b₂ : Bool) (hK : C.K (x e.1) (x e.2) b₁ b₂ ≠ 0) :
    ∃ v, P v ∧ Function.update (Function.update x e.1 b₁) e.2 b₂ v = true := by
  obtain ⟨v, hv, hxv⟩ := hx
  have key : P e.1 → (x e.1 || x e.2) = true →
      ∃ v, P v ∧ Function.update (Function.update x e.1 b₁) e.2 b₂ v = true := by
    intro h1 h2
    have h3 : (b₁ || b₂) = true := hC _ _ _ _ h2 hK
    by_cases hb : b₂ = true
    · exact ⟨e.2, hPe.1 h1, (Function.update_self _ _ _).trans hb⟩
    · have ha : b₁ = true := by
        by_contra ha
        have ha' : b₁ = false := by
          by_contra h
          exact ha (eq_true_of_ne h)
        have hb' : b₂ = false := by
          by_contra h
          exact hb (eq_true_of_ne h)
        rw [ha', hb'] at h3
        exact absurd h3 (by decide)
      exact ⟨e.1, h1, (Function.update_of_ne he _ _).trans ((Function.update_self _ _ _).trans ha)⟩
  by_cases h1 : v = e.1
  · rw [h1] at hv hxv
    refine key hv ?_
    rw [hxv, Bool.true_or]
  by_cases h2 : v = e.2
  · rw [h2] at hv hxv
    refine key (hPe.2 hv) ?_
    rw [hxv, Bool.or_true]
  · exact ⟨v, hv, (Function.update_of_ne h2 _ _).trans ((Function.update_of_ne h1 _ _).trans hxv)⟩

end Runs

/-! ## The product law -/

section Product

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem prodW_zf (C : PairChain) : prodW C (zf V) = C.w false ^ Fintype.card V := by
  have h : prodW C (zf V) = ∏ _v : V, C.w false := rfl
  rw [h, Finset.prod_const, Finset.card_univ]

theorem pow_w_le {C : PairChain} (hw : C.w false ≤ 1 / 2) {k l : ℕ} (hk : k ≤ l) : C.w false ^ l ≤ (1 / 2) ^ k :=
  (pow_le_pow_left₀ (C.w_pos false).le hw l).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

/-- From a nonempty start, the law at the end is close to the product law. -/
theorem mix_prod {C : PairChain} (hw : C.w false ≤ 1 / 2) {S : List (V × V)} {z : ℝ} (hS : ∀ e ∈ S, e.1 ≠ e.2)
    (h : MixesActive C S z) {k : ℕ} (hk : k ≤ Fintype.card V) (f : (V → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (x : V → Bool) (hx : ∃ v, x v = true) : |run C S f x - ∑ y, prodW C y * f y| ≤ z + (1 / 2) ^ k := by
  have hz : 0 ≤ z := (abs_nonneg _).trans (h f hf x x hx hx)
  have e1 : run C S f x - ∑ y, prodW C y * f y = ∑ y, prodW C y * (run C S f x - run C S f y) := by
    have h1 : ∑ y : V → Bool, prodW C y * run C S f x = run C S f x := by
      rw [← Finset.sum_mul, sum_prodW, one_mul]
    have h2 : ∑ y, prodW C y * (run C S f x - run C S f y) =
        ∑ y : V → Bool, prodW C y * run C S f x - ∑ y, prodW C y * run C S f y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => mul_sub _ _ _
    rw [h2, h1, sum_prodW_run C S hS f]
  have pt : ∀ y : V → Bool, |prodW C y * (run C S f x - run C S f y)| ≤
      prodW C y * z + (if y = zf V then prodW C (zf V) else 0) := by
    intro y
    rw [abs_mul, abs_of_nonneg (prodW_pos C y).le]
    by_cases hy : y = zf V
    · rw [ite_eq_left hy, hy]
      have h1 := mul_le_mul_of_nonneg_left (abs_sub_le_one (run_mem C S hf x) (run_mem C S hf (zf V)))
        (prodW_pos C (zf V)).le
      have h2 := mul_nonneg (prodW_pos C (zf V)).le hz
      linarith only [h1, h2]
    · rw [ite_eq_right hy, add_zero]
      exact mul_le_mul_of_nonneg_left (h f hf x y hx (exists_true_of_ne hy)) (prodW_pos C y).le
  have s1 : ∑ y : V → Bool, prodW C y * z = z := by
    rw [← Finset.sum_mul, sum_prodW, one_mul]
  have s2 : ∑ y : V → Bool, (if y = zf V then prodW C (zf V) else 0) = prodW C (zf V) := by
    refine (Finset.sum_eq_single (zf V) (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
    · exact ite_eq_right hy
    · exact ite_eq_left rfl
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => pt y).trans ?_)
  rw [Finset.sum_add_distrib, s1, s2, prodW_zf]
  exact add_le_add le_rfl (pow_w_le hw hk)

/-- The probability that all sites of a set are inactive, under the product law. -/
theorem ind_event (C : PairChain) (p : V → Bool) :
    ∑ u : V → Bool, prodW C u * (if ∀ v, p v = true → u v = false then 1 else 0) =
      ∏ v, (if p v = true then C.w false else 1) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V → Bool → ℝ,
      ∀ v b, ψ v b = if p v = true then (if b = true then 0 else C.w false) else C.w b :=
    ⟨fun v b => if p v = true then (if b = true then 0 else C.w false) else C.w b, fun _ _ => rfl⟩
  have h1 : ∀ u : V → Bool, prodW C u * (if ∀ v, p v = true → u v = false then 1 else 0) = ∏ v, ψ v (u v) := by
    intro u
    by_cases h : ∀ v, p v = true → u v = false
    · rw [ite_eq_left h, mul_one]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [hψ]
      by_cases hp : p v = true
      · rw [ite_eq_left hp, h v hp, ite_eq_right false_ne]
      · rw [ite_eq_right hp]
    · rw [ite_eq_right h, mul_zero]
      obtain ⟨v, hv⟩ := not_forall.1 h
      have hp : p v = true := by
        by_contra hp
        exact hv fun h' => absurd h' hp
      have hu : u v = true := eq_true_of_ne fun h' => hv fun _ => h'
      have h0 : ψ v (u v) = 0 := by rw [hψ, ite_eq_left hp, ite_eq_left hu]
      exact (Finset.prod_eq_zero (f := fun v => ψ v (u v)) (Finset.mem_univ v) h0).symm
  refine (Finset.sum_congr rfl fun u _ => h1 u).trans ((sum_fn_prod ψ).trans ?_)
  refine Finset.prod_congr rfl fun v _ => ?_
  have h2 := C.w_sum
  rw [Fintype.sum_bool] at h2
  rw [Fintype.sum_bool, hψ, hψ]
  by_cases hp : p v = true
  · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, ite_eq_left rfl, ite_eq_right false_ne, zero_add]
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp]
    exact h2

end Product

/-! ## The sites of the circuit -/

section Sites

variable {T m N a : ℕ}

/-- The slots of the hub. -/
def slotHub (v : Slot N a) : Bool := Sum.elim (fun _ => false) (fun _ => true) v

theorem prod_slotHub (c : ℝ) : ∏ v : Slot N a, (if slotHub v = true then c else 1) = c ^ a := by
  rw [Fintype.prod_sum_type]
  have h1 : ∏ i : Fin N, (if slotHub (Sum.inl i : Slot N a) = true then c else 1) = 1 :=
    Finset.prod_eq_one fun i _ => ite_eq_right false_ne
  have h2 : ∏ k : Fin a, (if slotHub (Sum.inr k : Slot N a) = true then c else 1) = ∏ _k : Fin a, c :=
    Finset.prod_congr rfl fun k _ => ite_eq_left rfl
  rw [h1, h2, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem prod_hubCell (c : ℝ) (l : Cell T m) :
    ∏ h : Hub T m a, (if decide (h.1 = l) = true then c else 1) = c ^ a := by
  calc ∏ h : Hub T m a, (if decide (h.1 = l) = true then c else 1)
      = ∏ l' : Cell T m, ∏ _k : Fin a, (if decide (l' = l) = true then c else 1) :=
        Fintype.prod_prod_type fun h : Cell T m × Fin a => if decide (h.1 = l) = true then c else 1
    _ = ∏ _k : Fin a, (if decide (l = l) = true then c else 1) :=
        Finset.prod_eq_single l
          (fun l' _ hl => Finset.prod_eq_one fun _ _ => ite_eq_right fun h => hl (of_decide_eq_true h))
          fun h => absurd (Finset.mem_univ l) h
    _ = ∏ _k : Fin a, c := Finset.prod_congr rfl fun _ _ => ite_eq_left (decide_eq_true rfl)
    _ = c ^ a := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem le_card_slot : a ≤ Fintype.card (Slot N a) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact Nat.le_add_left a N

theorem le_card_hub : a ≤ Fintype.card (Hub T m a) := by
  rw [Fintype.card_prod, card_cell, Fintype.card_fin]
  exact Nat.le_mul_of_pos_left a (pow_pos two_pos _)

/-! ### Gates on the hub -/

/-- The hub has an active site. -/
def HubOn (x : Site T m N a → Bool) : Prop := ∃ h : Hub T m a, x (hubSite h) = true

theorem hubOn_iff (x : Site T m N a → Bool) :
    HubOn x ↔ ∃ v : Site T m N a, (∃ k : Fin a, v.2 = Sum.inr k) ∧ x v = true := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨hubSite h, ⟨h.2, rfl⟩, hh⟩
  · rintro ⟨⟨c, u⟩, ⟨k, hk⟩, hx⟩
    have hk' : u = Sum.inr k := hk
    rw [hk'] at hx
    exact ⟨(c, k), hx⟩

/-- Gates that act inside the hub or outside it do not empty the hub. -/
theorem hubOn_keep {C : PairChain} (hC : Keeps C) {S : List (Site T m N a × Site T m N a)}
    (hS : ∀ e ∈ S, e.1 ≠ e.2 ∧ ((∃ k : Fin a, e.1.2 = Sum.inr k) ↔ ∃ k : Fin a, e.2.2 = Sum.inr k)) :
    ∀ e ∈ S, ∀ x : Site T m N a → Bool, HubOn x → ∀ b₁ b₂, C.K (x e.1) (x e.2) b₁ b₂ ≠ 0 →
      HubOn (Function.update (Function.update x e.1 b₁) e.2 b₂) := by
  intro e he x hx b₁ b₂ hK
  rw [hubOn_iff] at hx ⊢
  exact keeps_update hC (fun v : Site T m N a => ∃ k : Fin a, v.2 = Sum.inr k) (hS e he).1 (hS e he).2 x hx b₁ b₂ hK

theorem hubPart_keep {r : List (Hub T m a × Hub T m a)} (hr : ∀ e ∈ r, e.1 ≠ e.2) :
    ∀ e ∈ (hubPart r : List (Site T m N a × Site T m N a)),
      e.1 ≠ e.2 ∧ ((∃ k : Fin a, e.1.2 = Sum.inr k) ↔ ∃ k : Fin a, e.2.2 = Sum.inr k) := by
  intro e he
  unfold hubPart at he
  obtain ⟨e', he', h⟩ := List.mem_map.1 he
  rw [← h]
  have hinj : (hubSite e'.1 : Site T m N a) = hubSite e'.2 → e'.1 = e'.2 := fun h' => hubSite_injective h'
  exact ⟨fun h' => hr e' he' (hinj h'), ⟨fun _ => ⟨e'.2.2, rfl⟩, fun _ => ⟨e'.1.2, rfl⟩⟩⟩

theorem ne_hubSite (c : Cell T m) (i : Fin N) (h : Hub T m a) : ((c, Sum.inl i) : Site T m N a) ≠ hubSite h :=
  fun h' => Sum.inl_ne_inr (congrArg Prod.snd h')

/-- The gates of the hub do not change the sites outside it. -/
theorem run_hub_rest (C : PairChain) (r : List (Hub T m a × Hub T m a)) (G : (Cell T m → Fin N → Bool) → ℝ) :
    run C (hubPart r) (fun y : Site T m N a → Bool => G (rest y)) = fun y => G (rest y) := by
  refine run_of_indep C (hubPart r) fun e he x b₁ b₂ => ?_
  unfold hubPart at he
  obtain ⟨e', _, h⟩ := List.mem_map.1 he
  have h1 : e.1 = hubSite e'.1 := (congrArg Prod.fst h).symm
  have h2 : e.2 = hubSite e'.2 := (congrArg Prod.snd h).symm
  refine congrArg G (funext fun c => funext fun i => ?_)
  change Function.update (Function.update x e.1 b₁) e.2 b₂ (c, Sum.inl i) = x (c, Sum.inl i)
  rw [h1, h2, Function.update_of_ne (ne_hubSite c i e'.2), Function.update_of_ne (ne_hubSite c i e'.1)]

/-- The state with the values `Y` outside the hub and `y` on the hub. -/
def build (Y : Cell T m → Fin N → Bool) (y : Hub T m a → Bool) (v : Site T m N a) : Bool :=
  Sum.elim (fun i => Y v.1 i) (fun k => y (v.1, k)) v.2

theorem extend_hubSite (x : Site T m N a → Bool) (y : Hub T m a → Bool) :
    Function.extend hubSite y x = build (rest x) y := by
  funext v
  obtain ⟨c, u⟩ := v
  cases u with
  | inl i =>
    have h : ¬∃ h : Hub T m a, (hubSite h : Site T m N a) = (c, Sum.inl i) := by
      rintro ⟨h, hh⟩
      exact ne_hubSite c i h hh.symm
    exact Function.extend_apply' _ _ _ h
  | inr k => exact hubSite_injective.extend_apply y x (c, k)

/-- The mean over the hub in equilibrium. -/
def hubAvg (C : PairChain) (F : (Site T m N a → Bool) → ℝ) (Y : Cell T m → Fin N → Bool) : ℝ :=
  ∑ y : Hub T m a → Bool, prodW C y * F (build Y y)

theorem hubAvg_mem (C : PairChain) {F : (Site T m N a → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (Y : Cell T m → Fin N → Bool) : 0 ≤ hubAvg C F Y ∧ hubAvg C F Y ≤ 1 :=
  avg_mem (fun y : Hub T m a → Bool => prodW C y) (fun y => F (build Y y)) (fun y => (prodW_pos C y).le) (sum_prodW C)
    fun y => hF _

/-- The gates of the hub, from a state with an active site in the hub. -/
theorem run_hub_le {C : PairChain} (hw : C.w false ≤ 1 / 2) {r : List (Hub T m a × Hub T m a)} {z : ℝ}
    (hr : ∀ e ∈ r, e.1 ≠ e.2) (h : MixesActive C r z) {F : (Site T m N a → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (x : Site T m N a → Bool) (hx : HubOn x) : |run C (hubPart r) F x - hubAvg C F (rest x)| ≤ z + (1 / 2) ^ a := by
  have h1 : run C (hubPart r) F x = run C r (fun y => F (build (rest x) y)) (x ∘ hubSite) := by
    have h2 : (fun y : Hub T m a → Bool => F (Function.extend hubSite y x)) = fun y => F (build (rest x) y) :=
      funext fun y => congrArg F (extend_hubSite x y)
    exact (run_embed C hubSite_injective r F x).trans (congrArg (fun F' => run C r F' (x ∘ hubSite)) h2)
  rw [h1]
  exact mix_prod hw hr h le_card_hub (fun y => F (build (rest x) y)) (fun y => hF _) (x ∘ hubSite) hx

/-! ### Gates in the cells -/

/-- A function of one cell. -/
theorem run_one_cell (C : PairChain) (s : List (Slot N a × Slot N a)) (c : Cell T m) (φ : (Slot N a → Bool) → ℝ)
    (x : Site T m N a → Bool) :
    run C (cellPart s) (fun y : Site T m N a → Bool => φ fun u => y (c, u)) x = run C s φ fun u => x (c, u) := by
  have h1 := run_prod C (cellPart s : List (Site T m N a × Site T m N a)) (cellPart_block s)
    (fun l => if l = c then φ else fun _ => 1) x
  have h2 : (fun y : Site T m N a → Bool => ∏ l : Cell T m, (if l = c then φ else fun _ => 1) fun u => y (l, u)) =
      fun y => φ fun u => y (c, u) := by
    funext y
    refine (Finset.prod_eq_single c (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ c) h).trans ?_
    · rw [ite_eq_right hl]
    · rw [ite_eq_left rfl]
  have h3 : ∏ l : Cell T m, run C (blockOf l (cellPart s : List (Site T m N a × Site T m N a)))
      (if l = c then φ else fun _ => 1) (fun u => x (l, u)) = run C s φ fun u => x (c, u) := by
    refine (Finset.prod_eq_single c (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ c) h).trans ?_
    · rw [ite_eq_right hl, run_const]
    · rw [ite_eq_left rfl, blockOf_cellPart]
  exact ((congrArg (fun F => run C (cellPart s) F x) h2).symm.trans h1).trans h3

/-- The law of the sites of a cell outside the hub, after the gates `s`. -/
def cellLaw (C : PairChain) (s : List (Slot N a × Slot N a)) (x₀ : Slot N a → Bool) (Y : Fin N → Bool) : ℝ :=
  run C s (fun u => if (fun i => u (Sum.inl i)) = Y then 1 else 0) x₀

theorem cellLaw_nonneg (C : PairChain) (s : List (Slot N a × Slot N a)) (x₀ : Slot N a → Bool) (Y : Fin N → Bool) :
    0 ≤ cellLaw C s x₀ Y := by
  have h : ∀ u : Slot N a → Bool, (0 : ℝ) ≤ (if (fun i => u (Sum.inl i)) = Y then 1 else 0) ∧
      (if (fun i => u (Sum.inl i)) = Y then (1 : ℝ) else 0) ≤ 1 := fun u => by split_ifs <;> norm_num
  exact (run_mem C s h x₀).1

/-- Means under `cellLaw`. -/
theorem sum_cellLaw (C : PairChain) (s : List (Slot N a × Slot N a)) (x₀ : Slot N a → Bool) (h : (Fin N → Bool) → ℝ) :
    ∑ Y, cellLaw C s x₀ Y * h Y = run C s (fun u => h fun i => u (Sum.inl i)) x₀ := by
  have hf : (fun u : Slot N a → Bool => h fun i => u (Sum.inl i)) =
      fun u => ∑ Y, h Y * (if (fun i => u (Sum.inl i)) = Y then (1 : ℝ) else 0) := by
    funext u
    refine Eq.symm ((Finset.sum_eq_single (fun i => u (Sum.inl i)) (fun Y _ hY => ?_)
      fun h' => absurd (Finset.mem_univ _) h').trans ?_)
    · rw [ite_eq_right (Ne.symm hY), mul_zero]
    · rw [ite_eq_left rfl, mul_one]
  have h1 := (congrArg (fun F => run C s F x₀) hf).trans
    (run_sum_mul C s h (fun Y u => if (fun i => u (Sum.inl i)) = Y then (1 : ℝ) else 0) x₀)
  calc ∑ Y, cellLaw C s x₀ Y * h Y = ∑ Y, h Y * cellLaw C s x₀ Y := Finset.sum_congr rfl fun Y _ => mul_comm _ _
    _ = run C s (fun u => h fun i => u (Sum.inl i)) x₀ := h1.symm

/-- The values on the slots as two functions. -/
def slotEquiv (N a : ℕ) : (Fin N → Bool) × (Fin a → Bool) ≃ (Slot N a → Bool) where
  toFun p := Sum.elim p.1 p.2
  invFun u := (fun i => u (Sum.inl i), fun k => u (Sum.inr k))
  left_inv _ := rfl
  right_inv u := funext fun v => by cases v <;> rfl

/-- The product law on the slots, for a function of the sites outside the hub. -/
theorem sum_prodW_inl (C : PairChain) (h : (Fin N → Bool) → ℝ) :
    ∑ u : Slot N a → Bool, prodW C u * h (fun i => u (Sum.inl i)) = ∑ Y, prodW C Y * h Y := by
  have h1 : ∀ p : (Fin N → Bool) × (Fin a → Bool),
      prodW C (Sum.elim p.1 p.2 : Slot N a → Bool) = prodW C p.1 * prodW C p.2 := fun p =>
    Fintype.prod_sum_type fun v : Fin N ⊕ Fin a => C.w ((Sum.elim p.1 p.2 : Slot N a → Bool) v)
  calc ∑ u : Slot N a → Bool, prodW C u * h (fun i => u (Sum.inl i))
      = ∑ p : (Fin N → Bool) × (Fin a → Bool), prodW C (Sum.elim p.1 p.2 : Slot N a → Bool) * h p.1 :=
        (Equiv.sum_comp (slotEquiv N a) fun u : Slot N a → Bool => prodW C u * h fun i => u (Sum.inl i)).symm
    _ = ∑ p : (Fin N → Bool) × (Fin a → Bool), prodW C p.1 * h p.1 * prodW C p.2 :=
        Finset.sum_congr rfl fun p _ => by
          rw [h1 p]
          ring
    _ = (∑ Y : Fin N → Bool, prodW C Y * h Y) * ∑ w : Fin a → Bool, prodW C w :=
        sum_pair_mul (fun Y : Fin N → Bool => prodW C Y * h Y) fun w : Fin a → Bool => prodW C w
    _ = ∑ Y, prodW C Y * h Y := by rw [sum_prodW, mul_one]

/-- After the gates `s`, a nonempty cell is close to equilibrium outside the hub. -/
theorem cellLaw_dist {C : PairChain} (hw : C.w false ≤ 1 / 2) {s : List (Slot N a × Slot N a)} {z : ℝ}
    (hs : ∀ e ∈ s, e.1 ≠ e.2) (h : MixesActive C s z) (x₀ : Slot N a → Bool) (hx : ∃ u, x₀ u = true) :
    ∑ Y, |cellLaw C s x₀ Y - prodW C Y| ≤ 2 * (z + (1 / 2) ^ a) := by
  refine sum_abs_sub_le_of_test (cellLaw C s x₀) (prodW C) fun f hf => ?_
  rw [sum_cellLaw C s x₀ f, ← sum_prodW_inl (a := a) C f]
  exact mix_prod hw hs h le_card_slot (fun u => f fun i => u (Sum.inl i)) (fun u => hf _) x₀ hx

/-- A function of the sites outside the hub, after the gates in the cells: the cells are independent. -/
theorem run_rest (C : PairChain) (s : List (Slot N a × Slot N a)) (G : (Cell T m → Fin N → Bool) → ℝ)
    (x : Site T m N a → Bool) :
    run C (cellPart s) (fun y : Site T m N a → Bool => G (rest y)) x =
      ∑ Y : Cell T m → Fin N → Bool, (∏ c, cellLaw C s (fun u => x (c, u)) (Y c)) * G Y := by
  have hf : (fun y : Site T m N a → Bool => G (rest y)) = fun y => ∑ Y : Cell T m → Fin N → Bool, G Y *
      ∏ c, (if (fun i => y (c, Sum.inl i)) = Y c then (1 : ℝ) else 0) := by
    funext y
    refine Eq.symm
      ((Finset.sum_eq_single (rest y) (fun Y _ hY => ?_) fun h' => absurd (Finset.mem_univ _) h').trans ?_)
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 hY
      have hc' : ¬(fun i => y (c, Sum.inl i)) = Y c := fun h => hc h.symm
      have h0 : ∏ c, (if (fun i => y (c, Sum.inl i)) = Y c then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc')
      rw [h0, mul_zero]
    · have h0 : ∏ c, (if (fun i => y (c, Sum.inl i)) = rest y c then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun c _ => ite_eq_left rfl
      rw [h0, mul_one]
  refine ((congrArg (fun F => run C (cellPart s) F x) hf).trans
    (run_sum_mul C (cellPart s : List (Site T m N a × Site T m N a)) G
    (fun Y y => ∏ c, (if (fun i => y (c, Sum.inl i)) = Y c then (1 : ℝ) else 0)) x)).trans ?_
  refine Finset.sum_congr rfl fun Y _ => ?_
  have h2 := run_prod C (cellPart s : List (Site T m N a × Site T m N a)) (cellPart_block s)
    (fun c u => if (fun i => u (Sum.inl i)) = Y c then (1 : ℝ) else 0) x
  have h3 : ∏ c : Cell T m, run C (blockOf c (cellPart s : List (Site T m N a × Site T m N a)))
      (fun u => if (fun i => u (Sum.inl i)) = Y c then (1 : ℝ) else 0) (fun u => x (c, u)) =
        ∏ c, cellLaw C s (fun u => x (c, u)) (Y c) :=
    Finset.prod_congr rfl fun c _ => congrArg (fun S => run C S
      (fun u => if (fun i => u (Sum.inl i)) = Y c then (1 : ℝ) else 0) fun u => x (c, u)) (blockOf_cellPart c s)
  exact (congrArg (fun r => G Y * r) (h2.trans h3)).trans (mul_comm _ _)

/-! ### An empty hub, or a cell without an active hub site -/

/-- The indicator of the states with an empty hub. -/
def hubEmpty (x : Site T m N a → Bool) : ℝ := if ∀ h : Hub T m a, x (hubSite h) = false then 1 else 0

/-- The indicator of the states in which some cell has no active site in the hub. -/
def cellEmpty (x : Site T m N a → Bool) : ℝ := if ∃ c : Cell T m, ∀ k : Fin a, x (c, Sum.inr k) = false then 1 else 0

theorem hubEmpty_nonneg (x : Site T m N a → Bool) : 0 ≤ hubEmpty x := by
  unfold hubEmpty
  split_ifs <;> norm_num

theorem cellEmpty_mem (x : Site T m N a → Bool) : 0 ≤ cellEmpty x ∧ cellEmpty x ≤ 1 := by
  unfold cellEmpty
  split_ifs <;> norm_num

theorem hubOn_or (x : Site T m N a → Bool) : HubOn x ∨ hubEmpty x = 1 := by
  by_cases h : ∀ h : Hub T m a, x (hubSite h) = false
  · exact Or.inr (ite_eq_left h)
  · obtain ⟨h', hh⟩ := not_forall.1 h
    exact Or.inl ⟨h', eq_true_of_ne hh⟩

theorem cells_or (x : Site T m N a → Bool) :
    (∀ c : Cell T m, ∃ u : Slot N a, x (c, u) = true) ∨ cellEmpty x = 1 := by
  by_cases h : ∃ c : Cell T m, ∀ k : Fin a, x (c, Sum.inr k) = false
  · exact Or.inr (ite_eq_left h)
  · refine Or.inl fun c => ?_
    by_contra hc
    refine h ⟨c, fun k => ?_⟩
    by_contra hk
    exact hc ⟨Sum.inr k, eq_true_of_ne hk⟩

/-- After the gates in the cells the hub is empty with small probability, if some cell was not empty. -/
theorem run_hubEmpty_le {C : PairChain} (hw : C.w false ≤ 1 / 2) {s : List (Slot N a × Slot N a)} {z : ℝ}
    (hs : ∀ e ∈ s, e.1 ≠ e.2) (h : MixesActive C s z) (x : Site T m N a → Bool) (c : Cell T m)
    (hx : ∃ u, x (c, u) = true) : run C (cellPart s) hubEmpty x ≤ z + 2 * (1 / 2) ^ a := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (Slot N a → Bool) → ℝ,
      ∀ u, φ u = if ∀ v, slotHub v = true → u v = false then 1 else 0 :=
    ⟨fun u => if ∀ v, slotHub v = true → u v = false then 1 else 0, fun _ => rfl⟩
  have hφ1 : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1 := fun u => by
    rw [hφ]
    split_ifs <;> norm_num
  have h1 : ∀ y : Site T m N a → Bool, hubEmpty y ≤ φ fun u => y (c, u) := by
    intro y
    by_cases hy : ∀ h : Hub T m a, y (hubSite h) = false
    · have h2 : ∀ v : Slot N a, slotHub v = true → y (c, v) = false := by
        intro v hv
        cases v with
        | inl i => exact absurd hv false_ne
        | inr k => exact hy (c, k)
      have h3 : hubEmpty y = 1 := ite_eq_left hy
      have h4 : φ (fun u => y (c, u)) = 1 := (hφ _).trans (ite_eq_left h2)
      exact (h3.trans h4.symm).le
    · have h3 : hubEmpty y = 0 := ite_eq_right hy
      rw [h3]
      exact (hφ1 _).1
  have h4 : run C (cellPart s) hubEmpty x ≤ run C (cellPart s) (fun y : Site T m N a → Bool => φ fun u => y (c, u)) x :=
    run_mono C (cellPart s) h1 x
  rw [run_one_cell C s c φ x] at h4
  have h5 := mix_prod hw hs h le_card_slot φ hφ1 (fun u => x (c, u)) hx
  have h6 : ∑ u, prodW C u * φ u = C.w false ^ a := by
    refine (Finset.sum_congr rfl fun u _ => ?_).trans ((ind_event C slotHub).trans (prod_slotHub (C.w false)))
    rw [hφ]
  have h7 : C.w false ^ a ≤ (1 / 2) ^ a := pow_w_le hw le_rfl
  rw [h6] at h5
  have h8 := (abs_le.1 h5).2
  linarith only [h4, h7, h8]

/-- In equilibrium, some cell has no active site in the hub with probability at most `2^(T+m) 2^(-a)`. -/
theorem hubAvg_cellEmpty_le {C : PairChain} (hw : C.w false ≤ 1 / 2) (Y : Cell T m → Fin N → Bool) :
    hubAvg C (cellEmpty : (Site T m N a → Bool) → ℝ) Y ≤ 2 ^ (T + m) * (1 / 2) ^ a := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Cell T m → (Hub T m a → Bool) → ℝ,
      ∀ c y, φ c y = if ∀ h : Hub T m a, decide (h.1 = c) = true → y h = false then 1 else 0 :=
    ⟨fun c y => if ∀ h : Hub T m a, decide (h.1 = c) = true → y h = false then 1 else 0, fun _ _ => rfl⟩
  have hφ0 : ∀ c y, 0 ≤ φ c y := fun c y => by
    rw [hφ]
    split_ifs <;> norm_num
  have h1 : ∀ y : Hub T m a → Bool, cellEmpty (build Y y : Site T m N a → Bool) ≤ ∑ c, φ c y := by
    intro y
    by_cases hy : ∃ c : Cell T m, ∀ k : Fin a, (build Y y : Site T m N a → Bool) (c, Sum.inr k) = false
    · have h3 : cellEmpty (build Y y : Site T m N a → Bool) = 1 := ite_eq_left hy
      obtain ⟨c, hc⟩ := hy
      have h2 : ∀ h : Hub T m a, decide (h.1 = c) = true → y h = false := by
        rintro ⟨c', k⟩ hh
        have hcc : c' = c := of_decide_eq_true hh
        rw [hcc]
        exact hc k
      have h4 : φ c y = 1 := (hφ c y).trans (ite_eq_left h2)
      rw [h3, ← h4]
      exact Finset.single_le_sum (f := fun c => φ c y) (fun c _ => hφ0 c y) (Finset.mem_univ c)
    · have h3 : cellEmpty (build Y y : Site T m N a → Bool) = 0 := ite_eq_right hy
      rw [h3]
      exact Finset.sum_nonneg fun c _ => hφ0 c y
  have h5 : ∀ c, ∑ y : Hub T m a → Bool, prodW C y * φ c y = C.w false ^ a := by
    intro c
    refine (Finset.sum_congr rfl fun y _ => ?_).trans
      ((ind_event C fun h : Hub T m a => decide (h.1 = c)).trans (prod_hubCell (C.w false) c))
    rw [hφ]
  have hcard : ((Fintype.card (Cell T m) : ℕ) : ℝ) = 2 ^ (T + m) := by
    rw [card_cell, Nat.cast_pow, Nat.cast_ofNat]
  calc hubAvg C (cellEmpty : (Site T m N a → Bool) → ℝ) Y
      = ∑ y : Hub T m a → Bool, prodW C y * cellEmpty (build Y y : Site T m N a → Bool) := rfl
    _ ≤ ∑ y : Hub T m a → Bool, prodW C y * ∑ c, φ c y :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h1 y) (prodW_pos C y).le
    _ = ∑ y : Hub T m a → Bool, ∑ c, prodW C y * φ c y := Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
    _ = ∑ c, ∑ y : Hub T m a → Bool, prodW C y * φ c y := Finset.sum_comm
    _ = ∑ _c : Cell T m, C.w false ^ a := Finset.sum_congr rfl fun c _ => h5 c
    _ = 2 ^ (T + m) * C.w false ^ a := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ ≤ 2 ^ (T + m) * (1 / 2) ^ a := mul_le_mul_of_nonneg_left (pow_w_le hw le_rfl) (pow_nonneg zero_le_two _)

/-! ## The whole circuit -/

/-- The comparison value: the sites in equilibrium. -/
def eqValue (C : PairChain) (F : (Site T m N a → Bool) → ℝ) : ℝ :=
  ∑ Y : Cell T m → Fin N → Bool, (∏ c, prodW C (Y c)) * hubAvg C F Y

theorem eqValue_mem (C : PairChain) {F : (Site T m N a → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    0 ≤ eqValue C F ∧ eqValue C F ≤ 1 := by
  refine avg_mem (fun Y : Cell T m → Fin N → Bool => ∏ c, prodW C (Y c)) (hubAvg C F)
    (fun Y => Finset.prod_nonneg fun c _ => (prodW_pos C (Y c)).le) ?_ (hubAvg_mem C hF)
  refine (sum_fn_prod fun (_ : Cell T m) (Y : Fin N → Bool) => prodW C Y).trans ?_
  exact Finset.prod_eq_one fun c _ => sum_prodW C

/-- The last four parts: a state in which every cell has an active site. -/
theorem second_half {C : PairChain} (hC : Keeps C) (hw : C.w false ≤ 1 / 2) {s : List (Slot N a × Slot N a)}
    {r r' : List (Hub T m a × Hub T m a)} {M : List (Site T m N a × Site T m N a)} {z₁ z₂ z₃ δ : ℝ}
    (hs : ∀ e ∈ s, e.1 ≠ e.2) (hr : ∀ e ∈ r, e.1 ≠ e.2) (hr' : ∀ e ∈ r', e.1 ≠ e.2)
    (hM : ∀ e ∈ M, e.1 ≠ e.2 ∧ e.1.2 = e.2.2) (h₁ : MixesActive C s z₁) (h₂' : MixesActive C r' z₂)
    (hz₂ : 0 ≤ z₂) (h₃ : 2 * (z₁ + (1 / 2) ^ a) ≤ z₃) (hmid : MidMixes C M z₃ δ) {F : (Site T m N a → Bool) → ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (x : Site T m N a → Bool) (hx : ∀ c : Cell T m, ∃ u : Slot N a, x (c, u) = true) :
    |run C (cellPart s) (run C (hubPart r) (run C M (run C (hubPart r') F))) x - eqValue C F| ≤
      z₁ + z₂ + δ + 3 * (1 / 2) ^ a := by
  have hH := hubAvg_mem C hF
  obtain ⟨G, hG, hGδ⟩ := hmid (fun c => cellLaw C s fun u => x (c, u)) (fun c Y => cellLaw_nonneg C s _ Y)
    (fun c => by
      have h := sum_cellLaw C s (fun u => x (c, u)) fun _ => 1
      rw [run_const] at h
      simp only [mul_one] at h
      exact h)
    (fun c => (cellLaw_dist hw hs h₁ (fun u => x (c, u)) (hx c)).trans h₃) (hubAvg C F) hH
  -- the hub in equilibrium
  have hMk : ∀ e ∈ M, e.1 ≠ e.2 ∧ ((∃ k : Fin a, e.1.2 = Sum.inr k) ↔ ∃ k : Fin a, e.2.2 = Sum.inr k) :=
    fun e he => ⟨(hM e he).1, by rw [(hM e he).2]⟩
  have a1 : ∀ y : Site T m N a → Bool, HubOn y →
      |run C M (run C (hubPart r') F) y - G (rest y)| ≤ z₂ + (1 / 2) ^ a := by
    intro y hy
    have h := run_abs_sub_le_on C M HubOn (hubOn_keep hC hMk) (f := run C (hubPart r') F)
      (f' := fun y => hubAvg C F (rest y)) (u := fun _ => z₂ + (1 / 2) ^ a)
      (fun y hy => run_hub_le hw hr' h₂' hF y hy) y hy
    rw [run_const C M (z₂ + (1 / 2) ^ a) y, hG y] at h
    exact h
  have a2 : ∀ y : Site T m N a → Bool, HubOn y →
      |run C (hubPart r) (run C M (run C (hubPart r') F)) y - G (rest y)| ≤ z₂ + (1 / 2) ^ a := by
    intro y hy
    have h := run_abs_sub_le_on C (hubPart r) HubOn (hubOn_keep hC (hubPart_keep hr))
      (f := run C M (run C (hubPart r') F)) (f' := fun y => G (rest y)) (u := fun _ => z₂ + (1 / 2) ^ a) a1 y hy
    rw [run_const C (hubPart r) (z₂ + (1 / 2) ^ a) y, run_hub_rest C r G] at h
    exact h
  -- all states
  have hG1 : ∀ y : Site T m N a → Bool, 0 ≤ G (rest y) ∧ G (rest y) ≤ 1 := fun y => by
    rw [← hG y]
    exact run_mem C M (fun y => hH _) y
  have hg1 : ∀ y : Site T m N a → Bool, 0 ≤ run C (hubPart r) (run C M (run C (hubPart r') F)) y ∧
      run C (hubPart r) (run C M (run C (hubPart r') F)) y ≤ 1 :=
    run_mem C _ (run_mem C _ (run_mem C _ hF))
  have hz₂' : 0 ≤ z₂ + (1 / 2) ^ a := add_nonneg hz₂ (pow_nonneg (by norm_num) a)
  have a3 : ∀ y : Site T m N a → Bool, |run C (hubPart r) (run C M (run C (hubPart r') F)) y - G (rest y)| ≤
      z₂ + (1 / 2) ^ a + hubEmpty y := by
    intro y
    rcases hubOn_or y with hy | hy
    · linarith only [a2 y hy, hubEmpty_nonneg y]
    · rw [hy]
      linarith only [abs_sub_le_one (hg1 y) (hG1 y), hz₂']
  have a4 := run_near C (cellPart s) (f := run C (hubPart r) (run C M (run C (hubPart r') F)))
    (f' := fun y => G (rest y)) (u := hubEmpty) a3 x
  have a5 := run_hubEmpty_le hw hs h₁ x ((fun _ => false), ⟨0, pow_pos two_pos m⟩) (hx _)
  rw [run_rest C s G x] at a4
  have a6 := abs_sub_le (run C (cellPart s) (run C (hubPart r) (run C M (run C (hubPart r') F))) x)
    (∑ Y : Cell T m → Fin N → Bool, (∏ c, cellLaw C s (fun u => x (c, u)) (Y c)) * G Y) (eqValue C F)
  have a7 : |∑ Y : Cell T m → Fin N → Bool, (∏ c, cellLaw C s (fun u => x (c, u)) (Y c)) * G Y - eqValue C F| ≤ δ :=
    hGδ
  linarith only [a4, a5, a6, a7]

/-- **The comparison for the whole circuit**, from any nonempty start. -/
theorem hub_core {C : PairChain} (hC : Keeps C) (hw : C.w false ≤ 1 / 2) {s : List (Slot N a × Slot N a)}
    {r r' : List (Hub T m a × Hub T m a)} {M : List (Site T m N a × Site T m N a)} {z₁ z₂ z₃ δ : ℝ} (ha : 1 ≤ a)
    (hs : ∀ e ∈ s, e.1 ≠ e.2) (hr : ∀ e ∈ r, e.1 ≠ e.2) (hr' : ∀ e ∈ r', e.1 ≠ e.2)
    (hM : ∀ e ∈ M, e.1 ≠ e.2 ∧ e.1.2 = e.2.2) (h₁ : MixesActive C s z₁) (h₂ : MixesActive C r z₂)
    (h₂' : MixesActive C r' z₂) (h₃ : 2 * (z₁ + (1 / 2) ^ a) ≤ z₃) (hmid : MidMixes C M z₃ δ)
    {F : (Site T m N a → Bool) → ℝ} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (x : Site T m N a → Bool)
    (hx : ∃ v, x v = true) :
    |run C (cellPart s) (run C (hubPart r)
        (run C (cellPart s) (run C (hubPart r) (run C M (run C (hubPart r') F))))) x - eqValue C F| ≤
      2 * z₁ + 2 * z₂ + δ + 7 * 2 ^ (T + m) * (1 / 2) ^ a := by
  obtain ⟨⟨c, u⟩, hcu⟩ := hx
  have k₀ : Fin a := ⟨0, ha⟩
  have hon : ∃ h : Hub T m a, (fun _ : Hub T m a => true) h = true := ⟨(c, k₀), rfl⟩
  have hz₂ : 0 ≤ z₂ :=
    (abs_nonneg _).trans (h₂ (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => true) (fun _ => true) hon hon)
  have hε : (0 : ℝ) ≤ (1 / 2) ^ a := pow_nonneg (by norm_num) a
  obtain ⟨g, hg⟩ : ∃ g : (Site T m N a → Bool) → ℝ,
      g = run C (cellPart s) (run C (hubPart r) (run C M (run C (hubPart r') F))) := ⟨_, rfl⟩
  have hg1 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := by
    rw [hg]
    exact run_mem C _ (run_mem C _ (run_mem C _ (run_mem C _ hF)))
  have hcells : ∀ y : Site T m N a → Bool, (∀ c : Cell T m, ∃ u : Slot N a, y (c, u) = true) →
      |g y - eqValue C F| ≤ z₁ + z₂ + δ + 3 * (1 / 2) ^ a := by
    intro y hy
    rw [hg]
    exact second_half hC hw hs hr hr' hM h₁ h₂' hz₂ h₃ hmid hF y hy
  have hB : 0 ≤ z₁ + z₂ + δ + 3 * (1 / 2) ^ a :=
    (abs_nonneg _).trans (hcells (fun _ => true) fun _ => ⟨Sum.inr k₀, rfl⟩)
  have hc₀ := eqValue_mem C hF
  rw [← hg]
  have b1 : ∀ y : Site T m N a → Bool,
      |g y - eqValue C F| ≤ z₁ + z₂ + δ + 3 * (1 / 2) ^ a + cellEmpty y := by
    intro y
    rcases cells_or y with hy | hy
    · linarith only [hcells y hy, (cellEmpty_mem y).1]
    · rw [hy]
      linarith only [abs_sub_le_one (hg1 y) hc₀, hB]
  have b2 : ∀ y : Site T m N a → Bool, HubOn y → |run C (hubPart r) g y - eqValue C F| ≤
      z₁ + 2 * z₂ + δ + 4 * (1 / 2) ^ a + 2 ^ (T + m) * (1 / 2) ^ a := by
    intro y hy
    have h1 := run_near_const C (hubPart r) (f := g) (u := cellEmpty) b1 y
    have h2 := (abs_le.1 (run_hub_le hw hr h₂ (F := cellEmpty) cellEmpty_mem y hy)).2
    have h3 := hubAvg_cellEmpty_le (a := a) hw (rest y)
    linarith only [h1, h2, h3]
  have hB' : 0 ≤ z₁ + 2 * z₂ + δ + 4 * (1 / 2) ^ a + 2 ^ (T + m) * (1 / 2) ^ a :=
    (abs_nonneg _).trans (b2 (fun _ => true) ⟨(c, k₀), rfl⟩)
  have b3 : ∀ y : Site T m N a → Bool, |run C (hubPart r) g y - eqValue C F| ≤
      z₁ + 2 * z₂ + δ + 4 * (1 / 2) ^ a + 2 ^ (T + m) * (1 / 2) ^ a + hubEmpty y := by
    intro y
    rcases hubOn_or y with hy | hy
    · linarith only [b2 y hy, hubEmpty_nonneg y]
    · rw [hy]
      linarith only [abs_sub_le_one (run_mem C (hubPart r) hg1 y) hc₀, hB']
  have b4 := run_near_const C (cellPart s) (f := run C (hubPart r) g) (u := hubEmpty) b3 x
  have b5 := run_hubEmpty_le hw hs h₁ x c ⟨u, hcu⟩
  have h1 : (1 : ℝ) ≤ 2 ^ (T + m) := one_le_pow₀ one_le_two
  have h2 := mul_le_mul_of_nonneg_right h1 hε
  linarith only [b4, b5, h2]

end Sites

/-! ## The chain of active sets -/

theorem activeK_keeps (A B : ℝ) (x y b₁ b₂ : Bool) (h : (x || y) = true) (hK : activeK A B x y b₁ b₂ ≠ 0) :
    (b₁ || b₂) = true := by
  cases x <;> cases y <;> cases b₁ <;> cases b₂ <;>
    first
      | rfl
      | exact absurd h (by decide)
      | exact absurd (by simp [activeK, activeOut]) hK

theorem keeps_activeChain {q : ℕ} (hq : 2 ≤ q) : Keeps (activeChain q hq) := fun x y b₁ b₂ h hK =>
  activeK_keeps (rh q ^ 2 * rt q ^ 2) (rh q ^ 2) x y b₁ b₂ h hK

theorem w_false_le {q : ℕ} (hq : 2 ≤ q) : (activeChain q hq).w false ≤ 1 / 2 := by
  have h0 : (activeChain q hq).w false = (q : ℝ)⁻¹ ^ 2 :=
    (ite_eq_right false_ne : (if (false : Bool) = true then rt q ^ 2 * (q : ℝ)⁻¹ ^ 2 else (q : ℝ)⁻¹ ^ 2) =
      (q : ℝ)⁻¹ ^ 2)
  have h1 := cast_mul_inv hq
  have h2 := inv_cast_pos hq
  have h3 := mul_le_mul_of_nonneg_right (two_le_cast hq) h2.le
  rw [h1] at h3
  have h4 : (q : ℝ)⁻¹ * (q : ℝ)⁻¹ ≤ 1 * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (inv_cast_lt_one hq).le h2.le
  rw [h0, sq]
  linarith only [h3, h4]

end Active

open Active in
/-- **The circuit mixes if its pieces do**, for the chain of active sets. -/
theorem activeHub (q : ℕ) (hq : 2 ≤ q) : ActiveHub q hq := by
  intro T m N a s r r' M Rest z₁ z₂ z₃ δ ha hs hr hr' hM h₁ h₂ h₂' h₃ hmid f hf x y hx hy
  have hε : (0 : ℝ) ≤ (1 / 2) ^ a := pow_nonneg (by norm_num) a
  have h₃' : 2 * (z₁ + (1 / 2) ^ a) ≤ z₃ := by linarith only [h₃, hε]
  have hF : ∀ x, 0 ≤ run (activeChain q hq) Rest f x ∧ run (activeChain q hq) Rest f x ≤ 1 :=
    run_mem (activeChain q hq) Rest hf
  have h1 := hub_core (keeps_activeChain hq) (w_false_le hq) ha hs hr hr' hM h₁ h₂ h₂' h₃' hmid
    (F := run (activeChain q hq) Rest f) hF x hx
  have h2 := hub_core (keeps_activeChain hq) (w_false_le hq) ha hs hr hr' hM h₁ h₂ h₂' h₃' hmid
    (F := run (activeChain q hq) Rest f) hF y hy
  rw [abs_sub_comm] at h2
  simp only [run_append]
  unfold hubErr
  refine (abs_sub_le _ (eqValue (activeChain q hq) (run (activeChain q hq) Rest f)) _).trans ?_
  linarith only [h1, h2]

end HubCircuit

end StrongDesign

end
