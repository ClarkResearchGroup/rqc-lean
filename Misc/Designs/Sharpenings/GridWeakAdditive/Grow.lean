import Misc.Designs.Sharpenings.GridWeakAdditive.FaceDefs

/-!
# The growing process

* **`weight_le_image`**: a map `Φ` of the sites that carries every layer `p` to a layer `p'` bounds the weight of a
  set `A` by the largest weight of one site of the image, up to the factor `2 q ^ |A|`.

The proof uses a second process, in which sets grow: in a layer every gate with an end in the set `S` is replaced by one
of its ends (probability `v = 1/(q² + 1)` each) or by both ends (probability `1 - 2 v`); sites without a gate stay.
`gstep v β p F S` is the expectation of `F` after one layer, with `β² = 1 - 2 v`.

* `step_val`, `run_val`: the set process acts on the functions `val q F` as the growing process acts on `F`.
* `gstep_couple`, `grun_couple`: the growing process on the image stays below the image of the growing process.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open StrongKDesign (layerStep)
open TorusWeak (run ne hop cf step_eq mem_cf)

section Grow

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-! ## One layer of the growing process -/

/-- The factor of the site `x` in the probability that a layer leaves the set `K`. The two factors of a gate have the
product `v` if `K` contains one end, `β ^ 2` if it contains both ends and `0` if it contains none. -/
private def fac (v β : ℝ) (p : V → V) (K : Finset V) (x : V) : ℝ :=
  if p x = x then (if x ∈ K then 1 else 0)
  else if x ∈ K then (if p x ∈ K then β else v) else (if p x ∈ K then 1 else 0)

/-- The expectation of `F` after a layer in which exactly the gates in `C` are hit. -/
private def grow (v β : ℝ) (p : V → V) (F : Finset V → ℝ) (C : Finset V) : ℝ :=
  ∑ K ∈ C.powerset, (∏ x ∈ C, fac v β p K x) * F K

/-- The expectation of `F` after a layer of the growing process from `S`. -/
private def gstep (v β : ℝ) (p : V → V) (F : Finset V → ℝ) (S : Finset V) : ℝ := grow v β p F (S ∪ S.image p)

variable {v β : ℝ} {p : V → V}

private theorem fac_nonneg (hv : 0 ≤ v) (hβ : 0 ≤ β) (K : Finset V) (x : V) : 0 ≤ fac v β p K x := by
  unfold fac
  split_ifs <;> first | exact zero_le_one | exact le_refl 0 | assumption

/-- The factors outside a gate do not depend on what happens at the gate. -/
private theorem prod_fac (hp : Function.Involutive p) {x : V} {C K K' : Finset V} (hx : x ∉ C) (hx' : p x ∉ C)
    (h : ∀ z, z ≠ x → z ≠ p x → (z ∈ K' ↔ z ∈ K)) : ∏ z ∈ C, fac v β p K' z = ∏ z ∈ C, fac v β p K z :=
  prod_congr rfl fun z hz => by
    have h1 : z ≠ x := fun e => hx (e ▸ hz)
    have h2 : z ≠ p x := fun e => hx' (e ▸ hz)
    have h3 : p z ≠ x := fun e => h2 ((hp z).symm.trans (congrArg p e))
    have h4 : p z ≠ p x := fun e => h1 (hp.injective e)
    simp only [fac, h z h1 h2, h (p z) h3 h4]

private theorem grow_fix (hp : Function.Involutive p) {x : V} (hx : p x = x) {C : Finset V} (hC : x ∉ C)
    (F : Finset V → ℝ) : grow v β p F (insert x C) = grow v β p (fun K => F (insert x K)) C := by
  have hC' : p x ∉ C := hx.symm ▸ hC
  have h1 : ∀ K ∈ C.powerset, (∏ y ∈ insert x C, fac v β p K y) * F K = 0 := fun K hK => by
    have h2 : x ∉ K := fun h => hC (mem_powerset.1 hK h)
    have h : fac v β p K x = 0 := by simp [fac, hx, h2]
    rw [prod_insert hC, h, zero_mul, zero_mul]
  have h2 : ∀ K ∈ C.powerset, (∏ y ∈ insert x C, fac v β p (insert x K) y) * F (insert x K) =
      (∏ y ∈ C, fac v β p K y) * F (insert x K) := fun K _ => by
    have h : fac v β p (insert x K) x = 1 := by simp [fac, hx]
    have h' : ∏ y ∈ C, fac v β p (insert x K) y = ∏ y ∈ C, fac v β p K y :=
      prod_fac hp hC hC' fun z hz _ => by simp [hz]
    rw [prod_insert hC, h, one_mul, h']
  rw [grow, sum_powerset_insert hC, sum_eq_zero h1, zero_add, sum_congr rfl h2, grow]

private theorem grow_pair (hp : Function.Involutive p) {x : V} (hx : p x ≠ x) {C : Finset V} (hC : x ∉ C)
    (hC' : p x ∉ C) (F : Finset V → ℝ) : grow v β p F (insert x (insert (p x) C)) =
      v * grow v β p (fun K => F (insert x K)) C + v * grow v β p (fun K => F (insert (p x) K)) C +
        β ^ 2 * grow v β p (fun K => F (insert x (insert (p x) K))) C := by
  have hx1 : x ∉ insert (p x) C := fun h => (mem_insert.1 h).elim (fun e => hx e.symm) hC
  have hpp : p (p x) = x := hp x
  have key : ∀ K' K : Finset V, (∀ z, z ≠ x → z ≠ p x → (z ∈ K' ↔ z ∈ K)) →
      ∏ y ∈ insert x (insert (p x) C), fac v β p K' y =
        fac v β p K' x * fac v β p K' (p x) * ∏ y ∈ C, fac v β p K y := fun K' K h => by
    rw [prod_insert hx1, prod_insert hC', prod_fac hp hC hC' h, mul_assoc]
  have h0 : ∀ K ∈ C.powerset, (∏ y ∈ insert x (insert (p x) C), fac v β p K y) * F K = 0 := fun K hK => by
    have h1 : x ∉ K := fun h => hC (mem_powerset.1 hK h)
    have h2 : p x ∉ K := fun h => hC' (mem_powerset.1 hK h)
    have h : fac v β p K x = 0 := by simp [fac, hx, h1, h2]
    rw [key K K fun _ _ _ => Iff.rfl, h, zero_mul, zero_mul, zero_mul]
  have h1 : ∀ K ∈ C.powerset, (∏ y ∈ insert x (insert (p x) C), fac v β p (insert (p x) K) y) * F (insert (p x) K) =
      v * ((∏ y ∈ C, fac v β p K y) * F (insert (p x) K)) := fun K hK => by
    have h1 : x ∉ K := fun h => hC (mem_powerset.1 hK h)
    have h : fac v β p (insert (p x) K) x = 1 := by simp [fac, hx, hx.symm, h1]
    have h' : fac v β p (insert (p x) K) (p x) = v := by simp [fac, hpp, hx.symm, h1]
    rw [key (insert (p x) K) K fun z _ hz => by simp [hz], h, h', one_mul, mul_assoc]
  have h2 : ∀ K ∈ C.powerset, (∏ y ∈ insert x (insert (p x) C), fac v β p (insert x K) y) * F (insert x K) =
      v * ((∏ y ∈ C, fac v β p K y) * F (insert x K)) := fun K hK => by
    have h1 : p x ∉ K := fun h => hC' (mem_powerset.1 hK h)
    have h : fac v β p (insert x K) x = v := by simp [fac, hx, h1]
    have h' : fac v β p (insert x K) (p x) = 1 := by simp [fac, hpp, hx, hx.symm, h1]
    rw [key (insert x K) K fun z hz _ => by simp [hz], h, h', mul_one, mul_assoc]
  have h3 : ∀ K ∈ C.powerset, (∏ y ∈ insert x (insert (p x) C), fac v β p (insert x (insert (p x) K)) y) *
      F (insert x (insert (p x) K)) = β ^ 2 * ((∏ y ∈ C, fac v β p K y) * F (insert x (insert (p x) K))) :=
    fun K _ => by
    have h : fac v β p (insert x (insert (p x) K)) x = β := by simp [fac, hx]
    have h' : fac v β p (insert x (insert (p x) K)) (p x) = β := by simp [fac, hpp, hx.symm]
    rw [key (insert x (insert (p x) K)) K fun z hz hz' => by simp [hz, hz'], h, h', mul_assoc, sq]
  rw [grow, sum_powerset_insert hx1, sum_powerset_insert hC', sum_powerset_insert hC', sum_eq_zero h0,
    sum_congr rfl h1, sum_congr rfl h2, sum_congr rfl h3, ← mul_sum, ← mul_sum, ← mul_sum]
  unfold grow
  ring

private theorem notMem_cl (hp : Function.Involutive p) {x : V} {S : Finset V} (h : x ∉ S) (h' : p x ∉ S) :
    x ∉ S ∪ S.image p := fun hx => by
  rcases mem_union.1 hx with hx | hx
  · exact h hx
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact h' ((hp y).symm ▸ hy)

private theorem gstep_empty (F : Finset V → ℝ) : gstep v β p F ∅ = F ∅ := by
  simp [gstep, grow]

private theorem gstep_congr {F G : Finset V → ℝ} {S : Finset V} (h : ∀ K ⊆ S ∪ S.image p, F K = G K) :
    gstep v β p F S = gstep v β p G S :=
  sum_congr rfl fun K hK => by rw [h K (mem_powerset.1 hK)]

private theorem gstep_mul (a : ℝ) (F : Finset V → ℝ) (S : Finset V) :
    gstep v β p (fun K => a * F K) S = a * gstep v β p F S := by
  unfold gstep grow
  rw [mul_sum]
  exact sum_congr rfl fun K _ => mul_left_comm _ _ _

private theorem gstep_sub (F G : Finset V → ℝ) (S : Finset V) :
    gstep v β p (fun K => F K - G K) S = gstep v β p F S - gstep v β p G S := by
  unfold gstep grow
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun K _ => mul_sub _ _ _

/-- A set that is not empty never becomes empty. -/
private theorem gstep_mono (hv : 0 ≤ v) (hβ : 0 ≤ β) {F G : Finset V → ℝ} (h : ∀ K : Finset V, K.Nonempty → F K ≤ G K)
    {S : Finset V} (hS : S.Nonempty) : gstep v β p F S ≤ gstep v β p G S := by
  refine sum_le_sum fun K _ => ?_
  rcases K.eq_empty_or_nonempty with rfl | hK
  · obtain ⟨x, hx⟩ := hS
    have h0 : ∏ y ∈ S ∪ S.image p, fac v β p ∅ y = 0 :=
      prod_eq_zero (mem_union_left _ hx) (by simp [fac])
    rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h K hK) (prod_nonneg fun y _ => fac_nonneg hv hβ K y)

private theorem gstep_fix (hp : Function.Involutive p) {x : V} (hx : p x = x) {S : Finset V} (hS : x ∉ S)
    (F : Finset V → ℝ) : gstep v β p F (insert x S) = gstep v β p (fun K => F (insert x K)) S := by
  have h : insert x S ∪ (insert x S).image p = insert x (S ∪ S.image p) := by
    rw [image_insert, hx, insert_union, union_insert, insert_idem]
  rw [gstep, h]
  exact grow_fix hp hx (notMem_cl hp hS (hx.symm ▸ hS)) F

/-- The three outcomes of the gate at `x`, for a set `T` that contains one or both of its ends. -/
private theorem gstep_pair (hp : Function.Involutive p) {x : V} (hx : p x ≠ x) {S T : Finset V} (hS : x ∉ S)
    (hS' : p x ∉ S) (hT : T = insert x S ∨ T = insert (p x) S ∨ T = insert x (insert (p x) S)) (F : Finset V → ℝ) :
    gstep v β p F T = v * gstep v β p (fun K => F (insert x K)) S + v * gstep v β p (fun K => F (insert (p x) K)) S +
      β ^ 2 * gstep v β p (fun K => F (insert x (insert (p x) K))) S := by
  have h : T ∪ T.image p = insert x (insert (p x) (S ∪ S.image p)) := by
    have hpp : p (p x) = x := hp x
    ext z
    rcases hT with rfl | rfl | rfl
    · simp only [image_insert, mem_union, mem_insert]
      tauto
    · simp only [image_insert, mem_union, mem_insert, hpp]
      tauto
    · simp only [image_insert, mem_union, mem_insert, hpp]
      tauto
  rw [gstep, h]
  exact grow_pair hp hx (notMem_cl hp hS hS') (notMem_cl hp hS' ((hp x).symm ▸ hS)) F

/-- Remove the gate at `x`. -/
private theorem exists_rest (p : V → V) {x : V} {S : Finset V} (hx : x ∈ S) : ∃ S' : Finset V, x ∉ S' ∧ p x ∉ S' ∧
    S' ⊂ S ∧ (∀ z ∈ S, z ≠ x → z ≠ p x → z ∈ S') ∧ (S = insert x S' ∨ S = insert x (insert (p x) S')) := by
  refine ⟨(S.erase x).erase (p x), fun h => notMem_erase x S (mem_of_mem_erase h), notMem_erase _ _,
    (erase_subset _ _).trans_ssubset (erase_ssubset hx),
    fun z hz h1 h2 => mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hz⟩⟩, ?_⟩
  by_cases h : p x ∈ S.erase x
  · exact Or.inr (by rw [insert_erase h, insert_erase hx])
  · exact Or.inl (by rw [erase_eq_of_notMem h, insert_erase hx])

/-- Induction over the gates of a set. -/
private theorem gate_induction (p : V → V) {P : Finset V → Prop} (h0 : P ∅)
    (h1 : ∀ (x : V) (S : Finset V), p x = x → x ∉ S → P S → P (insert x S))
    (h2 : ∀ (x : V) (S T : Finset V), p x ≠ x → x ∉ S → p x ∉ S → (T = insert x S ∨ T = insert x (insert (p x) S)) →
      P S → P T) (S : Finset V) : P S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact h0
    · obtain ⟨S', hx1, hx2, hlt, -, hS⟩ := exists_rest p hx
      by_cases h : p x = x
      · have hS1 : S = insert x S' := by
          rcases hS with e | e
          · exact e
          · rw [h, insert_idem] at e
            exact e
        rw [hS1]
        exact h1 x S' h hx1 (ih S' hlt)
      · exact h2 x S' S h hx1 hx2 hS (ih S' hlt)

/-! ## The two processes are dual -/

/-- The function of the set process that belongs to the function `F` of the growing process. -/
private def val (q : ℝ) (F : Finset V → ℝ) (A : Finset V) : ℝ :=
  q⁻¹ ^ A.card * ∑ S ∈ A.powerset, (q ^ 2 - 1) ^ S.card * F S

omit [DecidableEq V] in
private theorem val_empty (q : ℝ) (F : Finset V → ℝ) : val q F ∅ = F ∅ := by simp [val]

omit [DecidableEq V] in
private theorem val_congr (q : ℝ) {F G : Finset V → ℝ} {A : Finset V} (h : ∀ S ⊆ A, F S = G S) :
    val q F A = val q G A := by
  unfold val
  exact congrArg _ (sum_congr rfl fun S hS => by rw [h S (mem_powerset.1 hS)])

private theorem val_insert (q : ℝ) (F : Finset V → ℝ) {x : V} {A : Finset V} (hx : x ∉ A) :
    val q F (insert x A) = q⁻¹ * (val q F A + (q ^ 2 - 1) * val q (fun S => F (insert x S)) A) := by
  have h : ∑ S ∈ A.powerset, (q ^ 2 - 1) ^ (insert x S).card * F (insert x S) =
      (q ^ 2 - 1) * ∑ S ∈ A.powerset, (q ^ 2 - 1) ^ S.card * F (insert x S) := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [card_insert_of_notMem fun h => hx (mem_powerset.1 hS h)]
    ring
  unfold val
  rw [card_insert_of_notMem hx, sum_powerset_insert hx, h]
  ring

private theorem val_insert₂ (q : ℝ) (F : Finset V → ℝ) {x y : V} {A : Finset V} (hxy : x ≠ y) (hx : x ∉ A)
    (hy : y ∉ A) : val q F (insert x (insert y A)) = q⁻¹ ^ 2 * val q F A +
      q⁻¹ ^ 2 * (q ^ 2 - 1) * val q (fun S => F (insert x S)) A +
      q⁻¹ ^ 2 * (q ^ 2 - 1) * val q (fun S => F (insert y S)) A +
      q⁻¹ ^ 2 * (q ^ 2 - 1) ^ 2 * val q (fun S => F (insert x (insert y S))) A := by
  have h : x ∉ insert y A := fun h => (mem_insert.1 h).elim hxy hx
  rw [val_insert q F h, val_insert q F hy, val_insert q (fun S => F (insert x S)) hy]
  ring

omit [DecidableEq V] in
private theorem val_lin (q a b d : ℝ) (F G H : Finset V → ℝ) (A : Finset V) :
    val q (fun S => a * F S + b * G S + d * H S) A = a * val q F A + b * val q G A + d * val q H A := by
  unfold val
  have h : ∀ S : Finset V, (q ^ 2 - 1) ^ S.card * (a * F S + b * G S + d * H S) = a * ((q ^ 2 - 1) ^ S.card * F S) +
      b * ((q ^ 2 - 1) ^ S.card * G S) + d * ((q ^ 2 - 1) ^ S.card * H S) := fun S => by ring
  simp only [h, sum_add_distrib, ← mul_sum]
  ring

omit [DecidableEq V] in
private theorem val_mono {q : ℝ} (hq : 1 ≤ q) {F G : Finset V → ℝ} {A : Finset V} (h : ∀ S ⊆ A, F S ≤ G S) :
    val q F A ≤ val q G A := by
  have h1 : 0 ≤ q ^ 2 - 1 := by nlinarith only [hq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun S hS => ?_) (pow_nonneg (inv_nonneg.2 (zero_le_one.trans hq)) _)
  exact mul_le_mul_of_nonneg_left (h S (mem_powerset.1 hS)) (pow_nonneg h1 _)

omit [DecidableEq V] in
private theorem val_pow (q a : ℝ) (A : Finset V) :
    val q (fun S => a ^ S.card) A = (q⁻¹ * (1 + (q ^ 2 - 1) * a)) ^ A.card := by
  have h : ∑ S ∈ A.powerset, (q ^ 2 - 1) ^ S.card * a ^ S.card = ((q ^ 2 - 1) * a + 1) ^ A.card := by
    rw [← sum_pow_mul_eq_add_pow]
    exact sum_congr rfl fun S _ => by rw [one_pow, mul_one, mul_pow]
  rw [val, h, ← mul_pow, add_comm]

private theorem step_lin (c a₀ a₁ a₂ a₃ : ℝ) (p : V → V) (f₀ f₁ f₂ f₃ : Finset V → ℝ) (A : Finset V) :
    layerStep c p (fun B => a₀ * f₀ B + a₁ * f₁ B + a₂ * f₂ B + a₃ * f₃ B) A =
      a₀ * layerStep c p f₀ A + a₁ * layerStep c p f₁ A + a₂ * layerStep c p f₂ A + a₃ * layerStep c p f₃ A := by
  simp only [step_eq, sum_add_distrib, ← mul_sum]
  ring

/-- A layer does not see how two functions differ on sets that meet the gate at `x`. -/
private theorem step_congr {c : ℝ} (hc : 0 ≤ c) (hp : Function.Involutive p) {x : V} {f g : Finset V → ℝ}
    (h : ∀ B : Finset V, x ∉ B → p x ∉ B → f B = g B) {A : Finset V} (hx : x ∉ A) (hx' : p x ∉ A) :
    layerStep c p f A = layerStep c p g A := by
  refine run_congr_on hc (I := fun z => z ≠ x ∧ z ≠ p x) [p] (fun p' hp' z hz => ?_) (fun B hB => ?_) A fun z hz => ?_
  · rw [List.mem_singleton.1 hp']
    exact ⟨fun e => hz.2 ((hp z).symm.trans (congrArg p e)), fun e => hz.1 (hp.injective e)⟩
  · exact h B (fun h1 => (hB x h1).1 rfl) fun h1 => (hB (p x) h1).2 rfl
  · exact ⟨fun e => hx (e ▸ hz), fun e => hx' (e ▸ hz)⟩

private theorem step_fix (c : ℝ) (hp : Function.Involutive p) {x : V} (hx : p x = x) {A : Finset V} (hA : x ∉ A)
    (f : Finset V → ℝ) : layerStep c p f (insert x A) = layerStep c p (fun B => f (insert x B)) A := by
  have h : cf p (insert x A) = cf p A := by
    ext z
    have h1 : p z = x → z = x := fun e => (hp z).symm.trans ((congrArg p e).trans hx)
    have h2 : z = x → z ∉ A := fun e => e ▸ hA
    simp only [mem_cf, mem_insert]
    constructor
    · rintro ⟨rfl | h3, h4⟩
      · exact absurd (Or.inl hx) h4
      · exact ⟨h3, fun h5 => h4 (Or.inr h5)⟩
    · rintro ⟨h3, h4⟩
      exact ⟨Or.inr h3, fun h5 => h5.elim (fun e => h2 (h1 e) h3) h4⟩
  have hx' : x ∉ cf p A := fun h => hA (mem_cf.1 h).1
  rw [step_eq, step_eq, h, insert_sdiff_of_notMem _ hx']
  simp only [insert_union]

private theorem step_both (c : ℝ) (hp : Function.Involutive p) {x : V} {A : Finset V} (hA : x ∉ A)
    (hA' : p x ∉ A) (f : Finset V → ℝ) :
    layerStep c p f (insert x (insert (p x) A)) = layerStep c p (fun B => f (insert x (insert (p x) B))) A := by
  have hpp : p (p x) = x := hp x
  have h : cf p (insert x (insert (p x) A)) = cf p A := by
    ext z
    have h1 : p z = x → z = p x := fun e => (hp z).symm.trans (congrArg p e)
    have h2 : p z = p x → z = x := fun e => hp.injective e
    simp only [mem_cf, mem_insert]
    constructor
    · rintro ⟨rfl | rfl | h3, h4⟩
      · exact absurd (Or.inr (Or.inl rfl)) h4
      · exact absurd (Or.inl hpp) h4
      · exact ⟨h3, fun h5 => h4 (Or.inr (Or.inr h5))⟩
    · rintro ⟨h3, h4⟩
      refine ⟨Or.inr (Or.inr h3), ?_⟩
      rintro (h5 | h5 | h5)
      · exact hA' (h1 h5 ▸ h3)
      · exact hA (h2 h5 ▸ h3)
      · exact h4 h5
  have hx : x ∉ cf p A := fun h => hA (mem_cf.1 h).1
  have hx' : p x ∉ cf p A := fun h => hA' (mem_cf.1 h).1
  rw [step_eq, step_eq, h, insert_sdiff_of_notMem _ hx, insert_sdiff_of_notMem _ hx']
  simp only [insert_union]

private theorem step_one_end (c : ℝ) (hp : Function.Involutive p) {x : V} (hx : p x ≠ x) {A : Finset V} (hA : x ∉ A)
    (hA' : p x ∉ A) (f : Finset V → ℝ) : layerStep c p f (insert x A) =
      c * (layerStep c p f A + layerStep c p (fun B => f (insert x (insert (p x) B))) A) := by
  have h : cf p (insert x A) = insert x (cf p A) := by
    ext z
    have h1 : p z = x → z = p x := fun e => (hp z).symm.trans (congrArg p e)
    simp only [mem_cf, mem_insert]
    constructor
    · rintro ⟨h3 | h3, h4⟩
      · exact Or.inl h3
      · exact Or.inr ⟨h3, fun h5 => h4 (Or.inr h5)⟩
    · rintro (rfl | ⟨h3, h4⟩)
      · exact ⟨Or.inl rfl, fun h5 => h5.elim hx hA'⟩
      · exact ⟨Or.inr h3, fun h5 => h5.elim (fun e => hA' (h1 e ▸ h3)) h4⟩
  have hx' : x ∉ cf p A := fun h => hA (mem_cf.1 h).1
  have hs : insert x A \ insert x (cf p A) = A \ cf p A := by
    ext z
    have h2 : z = x → z ∉ A := fun e => e ▸ hA
    simp only [mem_sdiff, mem_insert]
    tauto
  have hi : ∀ S : Finset V, (A \ cf p A) ∪ insert x S ∪ (insert x S).image p =
      insert x (insert (p x) ((A \ cf p A) ∪ S ∪ S.image p)) := fun S => by
    ext z
    simp only [image_insert, mem_union, mem_insert]
    tauto
  rw [step_eq, step_eq, step_eq, h, hs, card_insert_of_notMem hx', sum_powerset_insert hx']
  simp only [hi]
  ring

section Dual

variable {q c : ℝ}

private theorem step_val_fix (hc : 0 ≤ c) (hp : Function.Involutive p) {x : V} (hx : p x = x) {A : Finset V}
    (hA : x ∉ A) (ih : ∀ F : Finset V → ℝ, layerStep c p (val q F) A = val q (gstep v β p F) A) (F : Finset V → ℝ) :
    layerStep c p (val q F) (insert x A) = val q (gstep v β p F) (insert x A) := by
  have h1 : layerStep c p (fun B => val q F (insert x B)) A = layerStep c p (fun B => q⁻¹ * val q F B +
      q⁻¹ * (q ^ 2 - 1) * val q (fun S => F (insert x S)) B + 0 * val q F B + 0 * val q F B) A :=
    step_congr hc hp (x := x) (fun B hB _ => by
      rw [val_insert q F hB]
      ring) hA (hx.symm ▸ hA)
  have h2 : val q (fun S => gstep v β p F (insert x S)) A = val q (gstep v β p fun S => F (insert x S)) A :=
    val_congr q fun S hS => gstep_fix hp hx (fun h => hA (hS h)) F
  rw [step_fix c hp hx hA, h1, step_lin, ih, ih, val_insert q _ hA, h2]
  ring

/-- The values of the growing process if the gate at `x` is hit. -/
private theorem val_hit (hp : Function.Involutive p) {x : V} (hx : p x ≠ x) {A : Finset V} (hA : x ∉ A)
    (hA' : p x ∉ A) (F : Finset V → ℝ) {T : Finset V → Finset V}
    (hT : ∀ S, T S = insert x S ∨ T S = insert (p x) S ∨ T S = insert x (insert (p x) S)) :
    val q (fun S => gstep v β p F (T S)) A = v * val q (gstep v β p fun S => F (insert x S)) A +
      v * val q (gstep v β p fun S => F (insert (p x) S)) A +
      β ^ 2 * val q (gstep v β p fun S => F (insert x (insert (p x) S))) A := by
  rw [← val_lin]
  exact val_congr q fun S hS => gstep_pair hp hx (fun h => hA (hS h)) (fun h => hA' (hS h)) (hT S) F

private theorem step_val_both (hc : 0 ≤ c) (hv : v * (q ^ 2 + 1) = 1) (hβ : 2 * v + β ^ 2 = 1)
    (hp : Function.Involutive p) {x : V} (hx : p x ≠ x) {A : Finset V} (hA : x ∉ A) (hA' : p x ∉ A)
    (ih : ∀ F : Finset V → ℝ, layerStep c p (val q F) A = val q (gstep v β p F) A) (F : Finset V → ℝ) :
    layerStep c p (val q F) (insert x (insert (p x) A)) = val q (gstep v β p F) (insert x (insert (p x) A)) := by
  rw [step_both c hp hA hA', step_congr hc hp (fun B hB hB' => val_insert₂ q F hx.symm hB hB') hA hA', step_lin,
    ih, ih, ih, ih, val_insert₂ q _ hx.symm hA hA', val_hit hp hx hA hA' F fun _ => Or.inl rfl,
    val_hit hp hx hA hA' F fun _ => Or.inr (Or.inl rfl), val_hit hp hx hA hA' F fun _ => Or.inr (Or.inr rfl)]
  generalize val q (gstep v β p fun S => F (insert x S)) A = a₁
  generalize val q (gstep v β p fun S => F (insert (p x) S)) A = a₂
  generalize val q (gstep v β p fun S => F (insert x (insert (p x) S))) A = a₃
  linear_combination -(q⁻¹ ^ 2 * (q ^ 2 - 1) * (a₁ + a₂ - 2 * a₃)) * hv -
    q⁻¹ ^ 2 * (q ^ 2 - 1) * (q ^ 2 + 1) * a₃ * hβ

private theorem step_val_one (hq : q ≠ 0) (hc : 0 ≤ c) (hcv : c = q * v) (hv : v * (q ^ 2 + 1) = 1)
    (hβ : 2 * v + β ^ 2 = 1) (hp : Function.Involutive p) {x : V} (hx : p x ≠ x) {A : Finset V} (hA : x ∉ A)
    (hA' : p x ∉ A) (ih : ∀ F : Finset V → ℝ, layerStep c p (val q F) A = val q (gstep v β p F) A)
    (F : Finset V → ℝ) : layerStep c p (val q F) (insert x A) = val q (gstep v β p F) (insert x A) := by
  rw [step_one_end c hp hx hA hA', step_congr hc hp (fun B hB hB' => val_insert₂ q F hx.symm hB hB') hA hA', step_lin,
    ih, ih, ih, ih, val_insert q _ hA, val_hit hp hx hA hA' F fun _ => Or.inl rfl, hcv]
  generalize val q (gstep v β p F) A = a₀
  generalize val q (gstep v β p fun S => F (insert x S)) A = a₁
  generalize val q (gstep v β p fun S => F (insert (p x) S)) A = a₂
  generalize val q (gstep v β p fun S => F (insert x (insert (p x) S))) A = a₃
  have hi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have e1 : q * v * q⁻¹ ^ 2 = q⁻¹ * v := by linear_combination q⁻¹ * v * hi
  have e2 : q * v + q⁻¹ * v = q⁻¹ := by linear_combination q⁻¹ * hv - q * v * hi
  have e3 : v * (q ^ 2 - 1) = β ^ 2 := by linear_combination hv - hβ
  linear_combination (a₀ + (q ^ 2 - 1) * a₁ + (q ^ 2 - 1) * a₂ + (q ^ 2 - 1) ^ 2 * a₃) * e1 + a₀ * e2 +
    q⁻¹ * (q ^ 2 - 1) * a₃ * e3

/-- One layer of the set process acts on `val q F` as one layer of the growing process on `F`. -/
private theorem step_val (hq : q ≠ 0) (hc : 0 ≤ c) (hcv : c = q * v) (hv : v * (q ^ 2 + 1) = 1)
    (hβ : 2 * v + β ^ 2 = 1) (hp : Function.Involutive p) (A : Finset V) :
    ∀ F : Finset V → ℝ, layerStep c p (val q F) A = val q (gstep v β p F) A := by
  refine gate_induction p (P := fun A => ∀ F : Finset V → ℝ, layerStep c p (val q F) A = val q (gstep v β p F) A)
    (fun F => ?_) (fun x S hx hS ih F => ?_) (fun x S T hx hS hS' hT ih F => ?_) A
  · rw [val_empty, gstep_empty]
    exact (TorusWeak.run_empty c [p] (val q F)).trans (val_empty q F)
  · exact step_val_fix hc hp hx hS ih F
  · rcases hT with rfl | rfl
    · exact step_val_one hq hc hcv hv hβ hp hx hS hS' ih F
    · exact step_val_both hc hv hβ hp hx hS hS' ih F

end Dual

/-! ## Coupling -/

private theorem gstep_const (hβ : 2 * v + β ^ 2 = 1) (hp : Function.Involutive p) (a : ℝ) (S : Finset V) :
    gstep v β p (fun _ => a) S = a := by
  refine gate_induction p (P := fun S => gstep v β p (fun _ => a) S = a) (gstep_empty _)
    (fun x S hx hS ih => (gstep_fix hp hx hS _).trans ih) (fun x S T hx hS hS' hT ih => ?_) S
  rw [gstep_pair hp hx hS hS' (hT.imp_right Or.inr), ih]
  linear_combination a * hβ

/-- One layer: the process on the image stays below the image of the process. -/
private theorem gstep_couple (hv : 0 ≤ v) (hβ0 : 0 ≤ β) (hβ : 2 * v + β ^ 2 = 1) {Φ : V → W} {p' : W → W}
    (hp : Function.Involutive p) (hp' : Function.Involutive p') (hΦ : ∀ x, Φ (p x) = p' (Φ x)) (Y : Finset W) :
    ∀ (S : Finset V) (g : Finset V → ℝ) (h : Finset W → ℝ), (∀ S' Y', Y' ⊆ S'.image Φ → g S' ≤ h Y') →
      Y ⊆ S.image Φ → gstep v β p g S ≤ gstep v β p' h Y := by
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have ins : ∀ (x : V) {S' : Finset V} {Y' : Finset W}, Y' ⊆ S'.image Φ →
      insert (Φ x) Y' ⊆ (insert x S').image Φ := fun x S' Y' hs => by
    rw [image_insert]
    exact insert_subset_insert _ hs
  have ins₂ : ∀ (x : V) {S' : Finset V} {Y' : Finset W}, Y' ⊆ S'.image Φ → Y' ⊆ (insert x S').image Φ :=
    fun x S' Y' hs => hs.trans (image_subset_image (subset_insert x S'))
  have rest : ∀ {x : V} {S S' : Finset V} {Y T : Finset W}, (∀ z ∈ S, z ≠ x → z ≠ p x → z ∈ S') → Φ x ∉ Y →
      Φ (p x) ∉ Y → Y ⊆ T → T ⊆ S.image Φ → Y ⊆ S'.image Φ := fun {x S S' Y T} hS h1 h2 hYT hT w hw => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 (hT (hYT hw))
    exact mem_image_of_mem Φ (hS z hz (fun e => h1 (e ▸ hw)) fun e => h2 (e ▸ hw))
  refine gate_induction p' (P := fun Y => ∀ (S : Finset V) (g : Finset V → ℝ) (h : Finset W → ℝ),
    (∀ S' Y', Y' ⊆ S'.image Φ → g S' ≤ h Y') → Y ⊆ S.image Φ → gstep v β p g S ≤ gstep v β p' h Y)
    (fun S g h hgh _ => ?_) (fun y Y hy hY ih S g h hgh hYS => ?_)
    (fun y Y T hy hY hY' hT ih S g h hgh hTS => ?_) Y
  · rw [gstep_empty]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [gstep_empty]
      exact hgh ∅ ∅ (empty_subset _)
    · exact (gstep_mono hv hβ0 (G := fun _ => h ∅) (fun K _ => hgh K ∅ (empty_subset _)) hS).trans_eq
        (gstep_const hβ hp (h ∅) S)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 (hYS (mem_insert_self y Y))
    obtain ⟨S', h1, h2, -, hS', hS⟩ := exists_rest p hx
    have e : Φ (p x) = Φ x := (hΦ x).trans hy
    have hsub : Y ⊆ S'.image Φ := rest hS' hY (e.symm ▸ hY) (subset_insert _ _) hYS
    have a1 := ih S' (fun K => g (insert x K)) (fun K => h (insert (Φ x) K)) (fun K K' hK => hgh _ _ (ins x hK)) hsub
    rw [gstep_fix hp' hy hY]
    by_cases hpx : p x = x
    · have hS1 : S = insert x S' := by
        rcases hS with e | e
        · exact e
        · rw [hpx, insert_idem] at e
          exact e
      rw [hS1, gstep_fix hp hpx h1]
      exact a1
    · have a2 := ih S' (fun K => g (insert (p x) K)) (fun K => h (insert (Φ x) K))
        (fun K K' hK => hgh _ _ (e ▸ ins (p x) hK)) hsub
      have a3 := ih S' (fun K => g (insert x (insert (p x) K))) (fun K => h (insert (Φ x) K))
        (fun K K' hK => hgh _ _ (ins x (ins₂ (p x) hK))) hsub
      rw [gstep_pair hp hpx h1 h2 (hS.imp_right Or.inr)]
      refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a1 hv) (mul_le_mul_of_nonneg_left a2 hv))
        (mul_le_mul_of_nonneg_left a3 hβ2)).trans_eq ?_
      linear_combination gstep v β p' (fun K => h (insert (Φ x) K)) Y * hβ
  · have hyT : y ∈ T := by
      rcases hT with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_self _ _
    have hYT : Y ⊆ T := by
      rcases hT with rfl | rfl
      · exact subset_insert _ _
      · exact (subset_insert _ _).trans (subset_insert _ _)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hTS hyT)
    obtain ⟨S', h1, h2, -, hS', hS⟩ := exists_rest p hx
    have hpx : p x ≠ x := fun e => hy ((hΦ x).symm.trans (congrArg Φ e))
    have hsub : Y ⊆ S'.image Φ := rest hS' hY ((hΦ x).symm ▸ hY') hYT hTS
    rw [gstep_pair hp hpx h1 h2 (hS.imp_right Or.inr), gstep_pair hp' hy hY hY' (hT.imp_right Or.inr), ← hΦ x]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih S' _ _ (fun K K' hK => hgh _ _ (ins x hK)) hsub) hv)
      (mul_le_mul_of_nonneg_left (ih S' _ _ (fun K K' hK => hgh _ _ (ins (p x) hK)) hsub) hv))
      (mul_le_mul_of_nonneg_left (ih S' _ _ (fun K K' hK => hgh _ _ (ins x (ins (p x) hK))) hsub) hβ2)

/-! ## Several layers -/

/-- The expectation of `F` after the layers `ps` of the growing process. -/
private def grun (v β : ℝ) (ps : List (V → V)) (F : Finset V → ℝ) : Finset V → ℝ := ps.foldr (gstep v β) F

private theorem grun_empty (ps : List (V → V)) (F : Finset V → ℝ) : grun v β ps F ∅ = F ∅ := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change gstep v β p (grun v β ps F) ∅ = F ∅
    rw [gstep_empty]
    exact ih

private theorem grun_mul (ps : List (V → V)) (a : ℝ) (F : Finset V → ℝ) :
    grun v β ps (fun K => a * F K) = fun K => a * grun v β ps F K := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change gstep v β p (grun v β ps fun K => a * F K) = fun K => a * gstep v β p (grun v β ps F) K
    rw [ih]
    exact funext fun S => gstep_mul a _ S

private theorem grun_mono (hv : 0 ≤ v) (hβ : 0 ≤ β) (ps : List (V → V)) {F G : Finset V → ℝ}
    (h : ∀ K : Finset V, K.Nonempty → F K ≤ G K) : ∀ S : Finset V, S.Nonempty → grun v β ps F S ≤ grun v β ps G S := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact fun S hS => gstep_mono hv hβ ih hS

private theorem grun_couple (hv : 0 ≤ v) (hβ0 : 0 ≤ β) (hβ : 2 * v + β ^ 2 = 1) {Φ : V → W} {ps : List (V → V)}
    {ps' : List (W → W)} (hps : List.Forall₂ (fun p p' => Function.Involutive p ∧ Function.Involutive p' ∧
      ∀ x, Φ (p x) = p' (Φ x)) ps ps') {g : Finset V → ℝ} {h : Finset W → ℝ}
    (hgh : ∀ S Y, Y ⊆ S.image Φ → g S ≤ h Y) : ∀ S Y, Y ⊆ S.image Φ → grun v β ps g S ≤ grun v β ps' h Y := by
  induction hps with
  | nil => exact hgh
  | cons h1 _ ih => exact fun S Y hY => gstep_couple hv hβ0 hβ h1.1 h1.2.1 h1.2.2 Y S _ _ ih hY

private theorem run_val {q c : ℝ} (hq : q ≠ 0) (hc : 0 ≤ c) (hcv : c = q * v) (hv : v * (q ^ 2 + 1) = 1)
    (hβ : 2 * v + β ^ 2 = 1) (F : Finset V → ℝ) : ∀ ps : List (V → V), (∀ p ∈ ps, Function.Involutive p) →
      run c ps (val q F) = val q (grun v β ps F)
  | [], _ => rfl
  | p :: ps, hp => by
    change layerStep c p (run c ps (val q F)) = val q (gstep v β p (grun v β ps F))
    rw [run_val hq hc hcv hv hβ F ps fun p' h' => hp p' (List.mem_cons_of_mem _ h')]
    exact funext fun A => step_val hq hc hcv hv hβ (hp p List.mem_cons_self) A _

/-- In a layer that hits `k` gates and has no other sites, `a ^ |S|` becomes the `k`-th power of its value for one
gate. -/
private theorem gstep_pow (hp : Function.Involutive p) (hfix : ∀ x, p x ≠ x) (S : Finset V) :
    ∃ k : ℕ, (S.Nonempty → 1 ≤ k) ∧
      ∀ a : ℝ, gstep v β p (fun K => a ^ K.card) S = (2 * v * a + β ^ 2 * a ^ 2) ^ k := by
  refine gate_induction p (P := fun S => ∃ k : ℕ, (S.Nonempty → 1 ≤ k) ∧
    ∀ a : ℝ, gstep v β p (fun K => a ^ K.card) S = (2 * v * a + β ^ 2 * a ^ 2) ^ k)
    ⟨0, fun h => absurd h not_nonempty_empty, fun a => ?_⟩ (fun x S hx _ _ => absurd hx (hfix x))
    (fun x S T hx hS hS' hT ih => ?_) S
  · rw [gstep_empty, card_empty, pow_zero, pow_zero]
  · obtain ⟨k, -, hk⟩ := ih
    refine ⟨k + 1, fun _ => Nat.le_add_left 1 k, fun a => ?_⟩
    have h1 : ∀ K ⊆ S ∪ S.image p, x ∉ K := fun K hK h => notMem_cl hp hS hS' (hK h)
    have h2 : ∀ K ⊆ S ∪ S.image p, p x ∉ K := fun K hK h => notMem_cl hp hS' ((hp x).symm ▸ hS) (hK h)
    have e1 : gstep v β p (fun K => a ^ (insert x K).card) S = a * gstep v β p (fun K => a ^ K.card) S := by
      rw [← gstep_mul]
      exact gstep_congr fun K hK => by rw [card_insert_of_notMem (h1 K hK), pow_succ']
    have e2 : gstep v β p (fun K => a ^ (insert (p x) K).card) S = a * gstep v β p (fun K => a ^ K.card) S := by
      rw [← gstep_mul]
      exact gstep_congr fun K hK => by rw [card_insert_of_notMem (h2 K hK), pow_succ']
    have e3 : gstep v β p (fun K => a ^ (insert x (insert (p x) K)).card) S =
        a ^ 2 * gstep v β p (fun K => a ^ K.card) S := by
      rw [← gstep_mul]
      refine gstep_congr fun K hK => ?_
      have h3 : x ∉ insert (p x) K := fun h => (mem_insert.1 h).elim (fun e => hx e.symm) (h1 K hK)
      rw [card_insert_of_notMem h3, card_insert_of_notMem (h2 K hK)]
      ring
    rw [gstep_pair hp hx hS hS' (hT.imp_right Or.inr), e1, e2, e3, hk a]
    ring

/-! ## The weight -/

omit [DecidableEq V] in
private theorem val_sub (q : ℝ) (F G : Finset V → ℝ) (A : Finset V) :
    val q (fun S => F S - G S) A = val q F A - val q G A := by
  unfold val
  rw [← mul_sub, ← sum_sub_distrib]
  exact congrArg _ (sum_congr rfl fun S _ => mul_sub _ _ _)

private theorem val_singleton (q : ℝ) (F : Finset V → ℝ) (y : V) :
    val q F {y} = q⁻¹ * (F ∅ + (q ^ 2 - 1) * F {y}) := by
  have h := val_insert q F (notMem_empty y)
  rw [val_empty, val_empty] at h
  exact h

/-- The function of the growing process that gives the weight. -/
private def psi (q : ℝ) (S : Finset V) : ℝ := (q + 1)⁻¹ ^ S.card - (-(q ^ 2 - 1)⁻¹) ^ S.card

section Numbers

variable {q : ℝ}

omit [DecidableEq V] in
private theorem one_eq_val (hq : 2 ≤ q) : (fun _ : Finset V => (1 : ℝ)) = val q fun S => (q + 1)⁻¹ ^ S.card := by
  funext A
  have h0 : q ≠ 0 := by linarith only [hq]
  have h1 : q + 1 ≠ 0 := by linarith only [hq]
  have h : q⁻¹ * (1 + (q ^ 2 - 1) * (q + 1)⁻¹) = 1 := by
    field_simp
    ring
  rw [val_pow, h, one_pow]

private theorem ne_eq_val (hq : 2 ≤ q) : (ne : Finset V → ℝ) = val q (psi q) := by
  funext A
  have h1 : q ^ 2 - 1 ≠ 0 := by nlinarith only [hq]
  have h : q⁻¹ * (1 + (q ^ 2 - 1) * -(q ^ 2 - 1)⁻¹) = 0 := by
    rw [mul_neg, mul_inv_cancel₀ h1]
    ring
  have h2 : val q (psi q) A = 1 - 0 ^ A.card := by
    have h3 := val_sub q (fun S => (q + 1)⁻¹ ^ S.card) (fun S => (-(q ^ 2 - 1)⁻¹) ^ S.card) A
    rw [← one_eq_val hq, val_pow, h] at h3
    exact h3
  rw [h2]
  by_cases hA : A = ∅
  · rw [hA, card_empty, pow_zero, sub_self]
    exact ite_eq_left rfl
  · rw [zero_pow (card_ne_zero.2 (nonempty_iff_ne_empty.2 hA)), sub_zero]
    exact ite_eq_right hA

private theorem neg_pow_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {k : ℕ} (hk : 1 ≤ k) : (-t) ^ k ≤ t ^ 2 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have e : k = 1 := by omega
    rw [e, pow_one]
    exact (neg_nonpos.2 h0).trans (sq_nonneg t)
  · refine (le_abs_self _).trans ?_
    rw [abs_pow, abs_neg, abs_of_nonneg h0]
    exact pow_le_pow_of_le_one h0 h1 h

omit [DecidableEq V] in
/-- Above: `psi` is at most a multiple of `(q + 1) ^ (-|S|)`. -/
private theorem psi_le (hq : 2 ≤ q) {S : Finset V} (hS : S.Nonempty) :
    psi q S ≤ q / (q - 1) * (q + 1)⁻¹ ^ S.card := by
  have h1 : 0 < q - 1 := by linarith only [hq]
  have h2 : 0 < q + 1 := by linarith only [hq]
  have e : (q ^ 2 - 1)⁻¹ = (q - 1)⁻¹ * (q + 1)⁻¹ := by
    rw [← mul_inv]
    congr 1
    ring
  have h3 : 0 ≤ (q - 1)⁻¹ := (inv_pos.2 h1).le
  have h4 : (q - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hq])
  have h5 : (q - 1)⁻¹ ^ S.card ≤ (q - 1)⁻¹ := pow_le_of_le_one h3 h4 (card_ne_zero.2 hS)
  have h6 : 0 ≤ (q + 1)⁻¹ ^ S.card := pow_nonneg (inv_pos.2 h2).le _
  have h7 : -(-(q ^ 2 - 1)⁻¹) ^ S.card ≤ (q - 1)⁻¹ * (q + 1)⁻¹ ^ S.card := by
    refine (neg_le_abs _).trans ?_
    rw [abs_pow, abs_neg, e, abs_of_nonneg (mul_nonneg h3 (inv_pos.2 h2).le), mul_pow]
    exact mul_le_mul_of_nonneg_right h5 h6
  have h8 : q / (q - 1) = 1 + (q - 1)⁻¹ := by
    field_simp
    ring
  rw [psi, h8]
  linarith only [h7]

/-- Below: after a layer without fixed points `psi` keeps a fixed part of `(q + 1) ^ (-|S|)`. -/
private theorem le_gstep_psi (hq : 2 ≤ q) (hv : v * (q ^ 2 + 1) = 1) (hβ : 2 * v + β ^ 2 = 1)
    (hp : Function.Involutive p) (hfix : ∀ x, p x ≠ x) {S : Finset V} (hS : S.Nonempty) :
    (1 - (q ^ 2 - 1)⁻¹ ^ 2) * gstep v β p (fun K => (q + 1)⁻¹ ^ K.card) S ≤ gstep v β p (psi q) S := by
  obtain ⟨k, hk, h⟩ := gstep_pow (v := v) (β := β) hp hfix S
  have h1 : 3 ≤ q ^ 2 - 1 := by nlinarith only [hq]
  have h2 : q + 1 ≠ 0 := by linarith only [hq]
  have h3 : q ^ 2 - 1 ≠ 0 := by linarith only [h1]
  have hv0 : 0 ≤ v := by
    by_contra hv'
    nlinarith only [hv, hv', sq_nonneg q]
  have e1 : 2 * v * (q + 1)⁻¹ + β ^ 2 * (q + 1)⁻¹ ^ 2 = v := by
    have hb : β ^ 2 = v * (q ^ 2 - 1) := by linear_combination hβ - hv
    rw [hb]
    field_simp
    ring
  have e2 : 2 * v * -(q ^ 2 - 1)⁻¹ + β ^ 2 * (-(q ^ 2 - 1)⁻¹) ^ 2 = v * -(q ^ 2 - 1)⁻¹ := by
    have hb : β ^ 2 = v * (q ^ 2 - 1) := by linear_combination hβ - hv
    rw [hb]
    field_simp
    ring
  have h4 : gstep v β p (psi q) S = v ^ k - (v * -(q ^ 2 - 1)⁻¹) ^ k := by
    have h5 := gstep_sub (v := v) (β := β) (p := p) (fun K : Finset V => (q + 1)⁻¹ ^ K.card)
      (fun K => (-(q ^ 2 - 1)⁻¹) ^ K.card) S
    rw [h, h, e1, e2] at h5
    exact h5
  have h6 : (-(q ^ 2 - 1)⁻¹) ^ k ≤ (q ^ 2 - 1)⁻¹ ^ 2 :=
    neg_pow_le (inv_nonneg.2 (by linarith only [h1])) (inv_le_one_of_one_le₀ (by linarith only [h1])) (hk hS)
  rw [h4, h, e1, mul_pow]
  have h7 := mul_le_mul_of_nonneg_left h6 (pow_nonneg hv0 k)
  linarith only [h7]

/-- The constant `(q + 1) / (q² - 2)` of the paper proof is at most `2`. -/
private theorem const_le (hq : 2 ≤ q) :
    q / (q - 1) ≤ 2 * (q⁻¹ * ((q ^ 2 - 1) * (1 - (q ^ 2 - 1)⁻¹ ^ 2))) := by
  have h0 : 0 < q := by linarith only [hq]
  have h1 : 0 < q - 1 := by linarith only [hq]
  have h3 : 0 < q ^ 2 - 1 := by nlinarith only [hq]
  have e : 2 * (q⁻¹ * ((q ^ 2 - 1) * (1 - (q ^ 2 - 1)⁻¹ ^ 2))) = 2 * q * (q ^ 2 - 2) / (q ^ 2 - 1) := by
    field_simp
    ring
  rw [e, div_le_div_iff₀ h1 h3]
  have h4 : 0 ≤ q * (q - 1) * (2 * (q ^ 2 - 2) - (q + 1)) :=
    mul_nonneg (mul_nonneg h0.le h1.le) (by nlinarith only [hq])
  linarith only [h4]

end Numbers

/-- The weight of one site bounds the expectation of `(q + 1) ^ (-|S|)` in the growing process from this site. -/
private theorem site_bound {q c : ℝ} (hq : 2 ≤ q) (hc : 0 ≤ c) (hc2 : 2 * c ≤ 1) (hv0 : 0 ≤ v) (hβ0 : 0 ≤ β)
    (hcv : c = q * v) (hv : v * (q ^ 2 + 1) = 1) (hβ : 2 * v + β ^ 2 = 1) {qs rs : List (V → V)}
    (hp : ∀ p' ∈ qs ++ p :: rs, Function.Involutive p') (hfix : ∀ x, p x ≠ x) (y : V) :
    q / (q - 1) * grun v β (qs ++ p :: rs) (fun K => (q + 1)⁻¹ ^ K.card) {y} ≤ 2 * run c (qs ++ [p]) ne {y} := by
  have hq0 : 0 < q := by linarith only [hq]
  have h1 : 0 < q - 1 := by linarith only [hq]
  have h3 : 0 < q ^ 2 - 1 := by nlinarith only [hq]
  have hl : qs ++ p :: rs = (qs ++ [p]) ++ rs := by rw [List.append_assoc, List.singleton_append]
  have hp1 : ∀ p' ∈ qs ++ [p], Function.Involutive p' := fun p' h => hp p' (by
    rw [hl]
    exact List.mem_append_left _ h)
  -- the total weight does not grow in the layers `rs`
  have h4 : run c (qs ++ p :: rs) (fun _ => 1) {y} ≤ run c (qs ++ [p]) (fun _ => 1) {y} := by
    rw [hl, TorusWeak.run_append]
    exact TorusWeak.run_mono hc (qs ++ [p]) (g := fun _ => 1) (TorusWeak.run_one_le hc hc2 rs) {y}
  rw [one_eq_val hq, run_val hq0.ne' hc hcv hv hβ _ _ hp, run_val hq0.ne' hc hcv hv hβ _ _ hp1, val_singleton,
    val_singleton, grun_empty, grun_empty] at h4
  have h5 : grun v β (qs ++ p :: rs) (fun K => (q + 1)⁻¹ ^ K.card) {y} ≤
      grun v β (qs ++ [p]) (fun K => (q + 1)⁻¹ ^ K.card) {y} :=
    le_of_mul_le_mul_left (le_of_add_le_add_left (le_of_mul_le_mul_left h4 (inv_pos.2 hq0))) h3
  -- the layer `p` compares the two functions
  have h6 : (1 - (q ^ 2 - 1)⁻¹ ^ 2) * grun v β (qs ++ [p]) (fun K => (q + 1)⁻¹ ^ K.card) {y} ≤
      grun v β (qs ++ [p]) (psi q) {y} := by
    have e : ∀ F : Finset V → ℝ, grun v β (qs ++ [p]) F = grun v β qs (gstep v β p F) := fun F => by
      unfold grun
      rw [List.foldr_append]
      rfl
    rw [e, e]
    have h7 := grun_mono hv0 hβ0 qs (fun K hK => le_gstep_psi hq hv hβ (hp1 p (by simp)) hfix hK) {y}
      (singleton_nonempty y)
    rw [grun_mul] at h7
    exact h7
  have h0 : psi q (∅ : Finset V) = 0 := by simp [psi]
  have h8 : run c (qs ++ [p]) ne {y} = q⁻¹ * ((q ^ 2 - 1) * grun v β (qs ++ [p]) (psi q) {y}) := by
    rw [ne_eq_val hq, run_val hq0.ne' hc hcv hv hβ _ _ hp1, val_singleton, grun_empty, h0, zero_add]
  have h9 : 0 ≤ grun v β (qs ++ [p]) (fun K => (q + 1)⁻¹ ^ K.card) {y} := by
    have h := grun_mono hv0 hβ0 (qs ++ [p]) (F := fun K => 0 * (q + 1)⁻¹ ^ K.card)
      (G := fun K => (q + 1)⁻¹ ^ K.card) (fun K _ => by
        rw [zero_mul]
        exact pow_nonneg (inv_nonneg.2 (by linarith only [hq])) _) {y} (singleton_nonempty y)
    rw [grun_mul] at h
    exact (zero_mul _).symm.trans_le h
  calc q / (q - 1) * grun v β (qs ++ p :: rs) (fun K => (q + 1)⁻¹ ^ K.card) {y}
      ≤ q / (q - 1) * grun v β (qs ++ [p]) (fun K => (q + 1)⁻¹ ^ K.card) {y} :=
        mul_le_mul_of_nonneg_left h5 (div_pos hq0 h1).le
    _ ≤ 2 * (q⁻¹ * ((q ^ 2 - 1) * (1 - (q ^ 2 - 1)⁻¹ ^ 2))) *
          grun v β (qs ++ [p]) (fun K => (q + 1)⁻¹ ^ K.card) {y} := mul_le_mul_of_nonneg_right (const_le hq) h9
    _ = 2 * (q⁻¹ * ((q ^ 2 - 1) * ((1 - (q ^ 2 - 1)⁻¹ ^ 2) *
          grun v β (qs ++ [p]) (fun K => (q + 1)⁻¹ ^ K.card) {y}))) := by ring
    _ ≤ 2 * run c (qs ++ [p]) ne {y} := by
        rw [h8]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 h3.le)
          (inv_pos.2 hq0).le) zero_le_two

end Grow

/-- **Forgetting and folding.** The map `Φ` carries the partner in each layer of `ps` to the partner in the layer of
`ps'`. A layer of `ps'` may leave sites without a gate, and gates of `ps` may be mapped to one point. The bound `θ` is
for the first layers of `ps'`, up to a layer `p'` without fixed points. -/
theorem weight_le_image {V W : Type} [DecidableEq V] [DecidableEq W] {q : ℕ} (hq : 2 ≤ q) (Φ : V → W)
    {ps : List (V → V)} {ps' : List (W → W)}
    (h : List.Forall₂ (fun p p' => Function.Involutive p ∧ Function.Involutive p' ∧ ∀ x, Φ (p x) = p' (Φ x)) ps ps')
    {qs rs : List (W → W)} {p' : W → W} (hps : ps' = qs ++ p' :: rs) (hp : ∀ y, p' y ≠ y) {A : Finset V}
    (hA : A.Nonempty) {θ : ℝ} (hθ : ∀ x ∈ A, run (hop q) (qs ++ [p']) ne {Φ x} ≤ θ) :
    run (hop q) ps ne A ≤ 2 * (q : ℝ) ^ A.card * θ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith only [hq2]
  have hs : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  obtain ⟨v, hv'⟩ : ∃ v : ℝ, v = ((q : ℝ) ^ 2 + 1)⁻¹ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := hv' ▸ (inv_pos.2 hs).le
  have hv : v * ((q : ℝ) ^ 2 + 1) = 1 := by rw [hv', inv_mul_cancel₀ hs.ne']
  have hv2 : 2 * v ≤ 1 := by nlinarith only [hv, hv0, hq2]
  have hβ : 2 * v + √(1 - 2 * v) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith only [hv2])]
    ring
  have hcv : hop q = q * v := by rw [hop, hv', div_eq_mul_inv]
  have hc : 0 ≤ hop q := by
    rw [hcv]
    exact mul_nonneg hq0.le hv0
  have hc2 : 2 * hop q ≤ 1 := by
    rw [hcv]
    nlinarith only [hv, hv0, hq2]
  have hinv : (∀ p ∈ ps, Function.Involutive p) ∧ ∀ p ∈ ps', Function.Involutive p := by
    clear hps hθ
    induction h with
    | nil => exact ⟨fun p hp => absurd hp List.not_mem_nil, fun p hp => absurd hp List.not_mem_nil⟩
    | cons h1 _ ih =>
      exact ⟨List.forall_mem_cons.2 ⟨h1.1, ih.1⟩, List.forall_mem_cons.2 ⟨h1.2.1, ih.2⟩⟩
  have hθ0 : 0 ≤ θ := by
    obtain ⟨x, hx⟩ := hA
    exact (TorusWeak.run_nonneg hc _ TorusWeak.ne_nonneg _).trans (hθ x hx)
  have hx0 : (0 : ℝ) ≤ ((q : ℝ) + 1)⁻¹ := inv_nonneg.2 (by linarith only [hq2])
  have hx1 : ((q : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hq2])
  have key : ∀ S ⊆ A, grun v (√(1 - 2 * v)) ps (psi (q : ℝ)) S ≤ 2 * θ * 1 ^ S.card := fun S hS => by
    rw [one_pow, mul_one]
    rcases S.eq_empty_or_nonempty with rfl | hS0
    · rw [grun_empty]
      simpa [psi] using hθ0
    obtain ⟨x, hx⟩ := hS0
    have h1 := grun_mono hv0 (Real.sqrt_nonneg (1 - 2 * v)) ps (fun K hK => psi_le hq2 hK) S ⟨x, hx⟩
    rw [grun_mul] at h1
    have h2 := grun_couple hv0 (Real.sqrt_nonneg (1 - 2 * v)) hβ h (g := fun K => ((q : ℝ) + 1)⁻¹ ^ K.card)
      (h := fun K => ((q : ℝ) + 1)⁻¹ ^ K.card)
      (fun K Y hY => pow_le_pow_of_le_one hx0 hx1 ((card_le_card hY).trans card_image_le)) S {Φ x}
      (singleton_subset_iff.2 (mem_image_of_mem Φ hx))
    rw [hps] at h2
    have h3 := site_bound hq2 hc hc2 hv0 (Real.sqrt_nonneg (1 - 2 * v)) hcv hv hβ (hps ▸ hinv.2) hp (Φ x)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hq0.le (by linarith only [hq2])))).trans
      (h3.trans (mul_le_mul_of_nonneg_left (hθ x (hS hx)) zero_le_two))
  have h4 : val (q : ℝ) (fun S : Finset V => 2 * θ * 1 ^ S.card) A = 2 * θ * (q : ℝ) ^ A.card := by
    have h5 : (q : ℝ)⁻¹ * (1 + ((q : ℝ) ^ 2 - 1) * 1) = q := by
      field_simp
      ring
    have h6 := val_lin (q : ℝ) (2 * θ) 0 0 (fun S => 1 ^ S.card) (fun _ => 0) (fun _ => 0) A
    rw [val_pow, h5] at h6
    simpa only [mul_zero, zero_mul, add_zero] using h6
  rw [ne_eq_val hq2, run_val hq0.ne' hc hcv hv hβ _ ps hinv.1]
  exact ((val_mono (by linarith only [hq2]) key).trans_eq h4).trans_eq (by ring)

end StrongDesign.GridAdditive.Side

end
