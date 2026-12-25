import Designs.TwoCopies.ConnectedBlocks.GateMoment

/-!
# From the moment maps to the chain

`siteE k` projects site `k` onto `span{1, S}`, keeping `tr` and `tr(S ·)`. A gate does not see this
projection on its own sites, so a schedule touching every site factors through the commutative
algebra spanned by the `Q_x`, where its moment map is the chain.
-/

open Matrix Finset

noncomputable section

namespace BlockEquilibration

variable {n q : ℕ}

/-- `schedMoment S = M_{e₁} ∘ ⋯ ∘ M_{e_m}`. -/
def schedMoment : List (Gate n) → (Op n q →ₗ[ℂ] Op n q)
  | [] => LinearMap.id
  | e :: S => gateMoment e ∘ₗ schedMoment S

/-- Projection of a site operator onto `span{1, S}`. -/
def siteCE (q : ℕ) (X : SiteOp q) : SiteOp q :=
  (((q : ℂ) * X.trace - (siteSwap q * X).trace) / ((q : ℂ) * ((q : ℂ) ^ 2 - 1))) • 1 +
  (((q : ℂ) * (siteSwap q * X).trace - X.trace) / ((q : ℂ) * ((q : ℂ) ^ 2 - 1))) • siteSwap q

/-- `siteCE` on site `k`. -/
def siteE (k : Fin n) : Op n q →ₗ[ℂ] Op n q where
  toFun Z := fun f g => ∑ s, ∑ s',
    Z (Function.update f k s) (Function.update g k s') * siteCE q (Matrix.single s s' 1) (f k) (g k)
  map_add' Z Z' := by
    ext f g
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' c Z := by
    ext f g
    change ∑ s, ∑ s', (c • Z) (Function.update f k s) (Function.update g k s') *
      siteCE q (Matrix.single s s' 1) (f k) (g k) = c * ∑ s, ∑ s',
        Z (Function.update f k s) (Function.update g k s') *
          siteCE q (Matrix.single s s' 1) (f k) (g k)
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `siteCE` as a linear map. -/
private def siteCEL (q : ℕ) : SiteOp q →ₗ[ℂ] SiteOp q where
  toFun := siteCE q
  map_add' X Y := by
    ext a b
    simp only [siteCE, Matrix.mul_add, Matrix.trace_add, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  map_smul' c X := by
    ext a b
    simp only [siteCE, Matrix.mul_smul, Matrix.trace_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

private lemma siteCE_expand (X : SiteOp q) :
    siteCE q X = ∑ s, ∑ s', X s s' • siteCE q (Matrix.single s s' 1) := by
  have h : siteCEL q X = siteCE q X := rfl
  rw [← h]
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  have h2 : Matrix.single s s' (X s s') = X s s' • Matrix.single s s' (1 : ℂ) := by
    simp [Matrix.smul_single]
  rw [h2, map_smul]
  rfl

theorem siteE_prodOp (k : Fin n) (X : Fin n → SiteOp q) :
    siteE k (prodOp X) = prodOp (Function.update X k (siteCE q (X k))) := by
  ext f g
  have hR : ∏ j ∈ univ.erase k, Function.update X k (siteCE q (X k)) j (f j) (g j) =
      ∏ j ∈ univ.erase k, X j (f j) (g j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hL : ∀ s s', ∏ j, X j (Function.update f k s j) (Function.update g k s' j) =
      X k s s' * ∏ j ∈ univ.erase k, X j (f j) (g j) := fun s s' => by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne this, Function.update_of_ne this]
  have hE := congrFun (congrFun (siteCE_expand (X k)) (f k)) (g k)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hE
  change ∑ s, ∑ s', (∏ j, X j (Function.update f k s j) (Function.update g k s' j)) *
    siteCE q (Matrix.single s s' 1) (f k) (g k) =
    ∏ j, Function.update X k (siteCE q (X k)) j (f j) (g j)
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ k), hR, Function.update_self, hE,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [hL]
  ring

private lemma cast_ne (hq : 2 ≤ q) :
    (q : ℂ) ≠ 0 ∧ (q : ℂ) + 1 ≠ 0 ∧ (q : ℂ) - 1 ≠ 0 ∧ (q : ℂ) ^ 2 + 1 ≠ 0 := by
  refine ⟨Nat.cast_ne_zero.2 (by omega), ?_, ?_, ?_⟩
  · exact_mod_cast Nat.succ_ne_zero q
  · refine sub_ne_zero.2 ?_
    exact_mod_cast (by omega : q ≠ 1)
  · exact_mod_cast Nat.succ_ne_zero (q ^ 2)

private lemma swap_mul_one_trace : (siteSwap q * 1).trace = (q : ℂ) := by
  rw [mul_one, siteSwap_trace]

private lemma swap_mul_swap_trace : (siteSwap q * siteSwap q).trace = (q : ℂ) ^ 2 := by
  rw [siteSwap_mul_self, siteOne_trace]

private lemma siteCE_trace (hq : 2 ≤ q) (X : SiteOp q) : (siteCE q X).trace = X.trace := by
  obtain ⟨h0, h1, h2, -⟩ := cast_ne hq
  simp only [siteCE, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, siteOne_trace,
    siteSwap_trace]
  have h3 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (q : ℂ) ^ 2 - 1 = ((q : ℂ) - 1) * ((q : ℂ) + 1) := by ring
    rw [this]; exact mul_ne_zero h2 h1
  field_simp
  ring

private lemma siteCE_trace_swap (hq : 2 ≤ q) (X : SiteOp q) :
    (siteSwap q * siteCE q X).trace = (siteSwap q * X).trace := by
  obtain ⟨h0, h1, h2, -⟩ := cast_ne hq
  simp only [siteCE, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, swap_mul_one_trace, swap_mul_swap_trace]
  have h3 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (q : ℂ) ^ 2 - 1 = ((q : ℂ) - 1) * ((q : ℂ) + 1) := by ring
    rw [this]; exact mul_ne_zero h2 h1
  field_simp
  ring

private lemma trace_update (hq : 2 ≤ q) (X : Fin n → SiteOp q) (k j : Fin n) :
    (Function.update X k (siteCE q (X k)) j).trace = (X j).trace := by
  by_cases h : j = k
  · subst h; rw [Function.update_self, siteCE_trace hq]
  · rw [Function.update_of_ne h]

private lemma trace_swap_update (hq : 2 ≤ q) (X : Fin n → SiteOp q) (k j : Fin n) :
    (siteSwap q * Function.update X k (siteCE q (X k)) j).trace = (siteSwap q * X j).trace := by
  by_cases h : j = k
  · subst h; rw [Function.update_self, siteCE_trace_swap hq]
  · rw [Function.update_of_ne h]

private lemma onPair_update_mem (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) {k : Fin n}
    (hk : k = e.fst ∨ k = e.snd) (Z : SiteOp q) :
    onPair e Y (Function.update X k Z) = onPair e Y X := by
  funext j
  by_cases h : j = e.fst ∨ j = e.snd
  · simp only [onPair, h, ite_true]
  · have hj : j ≠ k := fun hjk => h (hjk ▸ hk)
    simp only [onPair, h, ite_false, Function.update_of_ne hj]

private lemma onPair_update_off (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) {k : Fin n}
    (hk : k ≠ e.fst ∧ k ≠ e.snd) (Z : SiteOp q) :
    onPair e Y (Function.update X k Z) = Function.update (onPair e Y X) k Z := by
  funext j
  by_cases h : j = k
  · subst h
    have : ¬ (j = e.fst ∨ j = e.snd) := by simpa using hk
    simp only [onPair, this, ite_false, Function.update_self]
  · by_cases h' : j = e.fst ∨ j = e.snd
    · simp only [onPair, h', ite_true, Function.update_of_ne h]
    · simp only [onPair, h', ite_false, Function.update_of_ne h]

private lemma onPair_off (e : Gate n) (Y : SiteOp q) (X : Fin n → SiteOp q) {k : Fin n}
    (hk : k ≠ e.fst ∧ k ≠ e.snd) : onPair e Y X k = X k := by
  have : ¬ (k = e.fst ∨ k = e.snd) := by simpa using hk
  simp only [onPair, this, ite_false]

/-- A gate does not see `siteE` on its own sites. -/
theorem gateMoment_siteE (hq : 2 ≤ q) (e : Gate n) {k : Fin n} (hk : k = e.fst ∨ k = e.snd) :
    gateMoment e ∘ₗ siteE k = (gateMoment e : Op n q →ₗ[ℂ] Op n q) := by
  refine linearMap_ext_prodOp fun X => ?_
  rw [LinearMap.comp_apply, siteE_prodOp, gateMoment_prodOp hq, gateMoment_prodOp hq]
  simp only [trace_update hq, trace_swap_update hq, onPair_update_mem e _ X hk]

/-- Gates commute with `siteE` off their sites. -/
theorem gateMoment_comm_siteE (hq : 2 ≤ q) (e : Gate n) {k : Fin n}
    (hk : k ≠ e.fst ∧ k ≠ e.snd) :
    gateMoment e ∘ₗ siteE k = siteE k ∘ₗ (gateMoment e : Op n q →ₗ[ℂ] Op n q) := by
  refine linearMap_ext_prodOp fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, siteE_prodOp, gateMoment_prodOp hq,
    gateMoment_prodOp hq, map_add, map_smul, map_smul, siteE_prodOp, siteE_prodOp]
  simp only [trace_update hq, trace_swap_update hq, onPair_update_off e _ X hk, onPair_off e _ X hk]

private lemma schedMoment_comm_siteE (hq : 2 ≤ q) (S : List (Gate n)) {k : Fin n}
    (h : ∀ e ∈ S, k ≠ e.fst ∧ k ≠ e.snd) :
    schedMoment S ∘ₗ siteE k = siteE k ∘ₗ (schedMoment S : Op n q →ₗ[ℂ] Op n q) := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    have ih' := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    change (gateMoment e ∘ₗ schedMoment S) ∘ₗ siteE k = siteE k ∘ₗ gateMoment e ∘ₗ schedMoment S
    rw [LinearMap.comp_assoc, ih', ← LinearMap.comp_assoc,
      gateMoment_comm_siteE hq e (h e List.mem_cons_self), LinearMap.comp_assoc]

theorem schedMoment_siteE (hq : 2 ≤ q) {S : List (Gate n)} {k : Fin n}
    (hk : ∃ e ∈ S, k = e.fst ∨ k = e.snd) :
    schedMoment S ∘ₗ siteE k = (schedMoment S : Op n q →ₗ[ℂ] Op n q) := by
  induction S with
  | nil => obtain ⟨e, he, -⟩ := hk; simp at he
  | cons e S ih =>
    change (gateMoment e ∘ₗ schedMoment S) ∘ₗ siteE k = gateMoment e ∘ₗ schedMoment S
    by_cases hS : ∃ e' ∈ S, k = e'.fst ∨ k = e'.snd
    · rw [LinearMap.comp_assoc, ih hS]
    · have hoff : ∀ e' ∈ S, k ≠ e'.fst ∧ k ≠ e'.snd := fun e' he' => by
        have : ¬ (k = e'.fst ∨ k = e'.snd) := fun h => hS ⟨e', he', h⟩
        simpa using this
      have hke : k = e.fst ∨ k = e.snd := by
        obtain ⟨e', he', h⟩ := hk
        rcases List.mem_cons.1 he' with rfl | h'
        · exact h
        · exact absurd ⟨e', h', h⟩ hS
      rw [LinearMap.comp_assoc, schedMoment_comm_siteE hq S hoff, ← LinearMap.comp_assoc,
        gateMoment_siteE hq e hke]

/-- `siteE` on each site of a list. -/
private def allE (l : List (Fin n)) : Op n q →ₗ[ℂ] Op n q :=
  l.foldr (fun k L => siteE k ∘ₗ L) LinearMap.id

private lemma allE_prodOp (l : List (Fin n)) (hl : l.Nodup) (X : Fin n → SiteOp q) :
    allE l (prodOp X) = prodOp (fun k => if k ∈ l then siteCE q (X k) else X k) := by
  induction l with
  | nil => simp [allE]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    change siteE a (allE l (prodOp X)) = _
    rw [ih hl', siteE_prodOp]
    congr 1
    funext j
    by_cases h : j = a
    · subst h
      simp [ha]
    · rw [Function.update_of_ne h]
      simp [h]

private lemma siteProj_mul_trace (b : Bool) (X : SiteOp q) :
    (siteProj q b * X).trace = (X.trace + (spin b : ℂ) * (siteSwap q * X).trace) / 2 := by
  simp only [siteProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul]
  ring

private lemma siteProj_trace (b : Bool) :
    (siteProj q b).trace = ((q : ℂ) ^ 2 + (spin b : ℂ) * q) / 2 := by
  simp only [siteProj, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, siteOne_trace,
    siteSwap_trace]
  ring

private lemma siteCE_eq_proj (hq : 2 ≤ q) (X : SiteOp q) :
    siteCE q X = ∑ b, ((siteProj q b * X).trace / (siteProj q b).trace) • siteProj q b := by
  obtain ⟨h0, h1, h2, -⟩ := cast_ne hq
  have h3 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have : (q : ℂ) ^ 2 - 1 = ((q : ℂ) - 1) * ((q : ℂ) + 1) := by ring
    rw [this]; exact mul_ne_zero h2 h1
  have st : spin true = 1 := by simp [spin]
  have sf : spin false = -1 := by simp [spin]
  rw [Fintype.sum_bool]
  simp only [siteProj_mul_trace, siteProj_trace]
  simp only [siteCE, siteProj, st, sf, Complex.ofReal_one, Complex.ofReal_neg]
  generalize X.trace = t
  generalize (siteSwap q * X).trace = s
  have hpos : (q : ℂ) ^ 2 + 1 * q ≠ 0 := by
    have : (q : ℂ) ^ 2 + 1 * q = q * (q + 1) := by ring
    rw [this]; exact mul_ne_zero h0 h1
  have hneg : (q : ℂ) ^ 2 + -1 * q ≠ 0 := by
    have : (q : ℂ) ^ 2 + -1 * q = q * (q - 1) := by ring
    rw [this]; exact mul_ne_zero h0 h2
  have hA : ((q : ℂ) * t - s) / ((q : ℂ) * ((q : ℂ) ^ 2 - 1)) =
      ((t + 1 * s) / 2 / (((q : ℂ) ^ 2 + 1 * q) / 2) +
        (t + -1 * s) / 2 / (((q : ℂ) ^ 2 + -1 * q) / 2)) / 2 := by
    rw [show (q : ℂ) ^ 2 + 1 * q = q * (q + 1) by ring,
      show (q : ℂ) ^ 2 + -1 * q = q * (q - 1) by ring,
      show (q : ℂ) ^ 2 - 1 = (q - 1) * (q + 1) by ring]
    field_simp
    ring
  have hB : ((q : ℂ) * s - t) / ((q : ℂ) * ((q : ℂ) ^ 2 - 1)) =
      ((t + 1 * s) / 2 / (((q : ℂ) ^ 2 + 1 * q) / 2) -
        (t + -1 * s) / 2 / (((q : ℂ) ^ 2 + -1 * q) / 2)) / 2 := by
    rw [show (q : ℂ) ^ 2 + 1 * q = q * (q + 1) by ring,
      show (q : ℂ) ^ 2 + -1 * q = q * (q - 1) by ring,
      show (q : ℂ) ^ 2 - 1 = (q - 1) * (q + 1) by ring]
    field_simp
    ring
  rw [hA, hB]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma qCoeff_prodOp (τ : Config n) (X : Fin n → SiteOp q) :
    qCoeff τ (prodOp X) =
      ∏ k, (siteProj q (τ k) * X k).trace / (siteProj q (τ k)).trace := by
  rw [qCoeff, Qop, prodOp_mul, prodOp_trace, prodOp_trace, Finset.prod_div_distrib]

/-- `Z ↦ ∑_τ qCoeff τ Z • Q_τ` as a linear map. -/
private def expandL : Op n q →ₗ[ℂ] Op n q where
  toFun Z := ∑ τ : Config n, qCoeff τ Z • Qop τ
  map_add' Z Z' := by
    simp only [qCoeff, Matrix.mul_add, Matrix.trace_add, add_div, add_smul,
      Finset.sum_add_distrib]
  map_smul' c Z := by
    simp only [qCoeff, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul, mul_div_assoc]

/-- Applying `siteE` on all sites gives the expansion in the `Q_x`. -/
theorem allSites_expansion (hq : 2 ≤ q) (Z : Op n q) :
    ((List.finRange n).foldr (fun k L => siteE k ∘ₗ L) LinearMap.id) Z =
      ∑ τ : Config n, qCoeff τ Z • Qop τ := by
  have h : allE (List.finRange n) = (expandL : Op n q →ₗ[ℂ] Op n q) := by
    refine linearMap_ext_prodOp fun X => ?_
    rw [allE_prodOp _ (List.nodup_finRange n)]
    change _ = ∑ τ : Config n, qCoeff τ (prodOp X) • Qop τ
    simp only [List.mem_finRange, ite_true]
    ext f g
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    change ∏ k, siteCE q (X k) (f k) (g k) =
      ∑ τ : Config n, qCoeff τ (prodOp X) * ∏ k, siteProj q (τ k) (f k) (g k)
    simp only [siteCE_eq_proj hq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_mul_distrib, qCoeff_prodOp]
  exact LinearMap.congr_fun h Z

/-- `f ↦ ∑ₓ f x Q_x`. -/
private def Phi (f : Config n → ℝ) : Op n q := ∑ x, (f x : ℂ) • Qop x

/-- `S` on the sites of `T`, the identity elsewhere. -/
private def swapSet (T : Finset (Fin n)) : Fin n → SiteOp q :=
  fun k => if k ∈ T then siteSwap q else 1

private lemma Phi_char (T : Finset (Fin n)) :
    Phi (q := q) (charF T) = prodOp (swapSet T) := sum_char_Qop T

private lemma Phi_comb (c : ℝ) (f g : Config n → ℝ) :
    Phi (q := q) (fun x => c * ((f x + g x) / 2)) = ((c : ℂ) / 2) • (Phi f + Phi g) := by
  simp only [Phi, ← Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← add_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  push_cast
  ring

private lemma Phi_lin (c : Finset (Fin n) → ℝ) (g : Finset (Fin n) → Config n → ℝ) :
    Phi (q := q) (fun y => ∑ T, c T * g T y) = ∑ T, (c T : ℂ) • Phi (g T) := by
  simp only [Phi, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, mul_smul,
    Finset.smul_sum]
  exact Finset.sum_comm

private lemma tr_swapSet (T : Finset (Fin n)) (k : Fin n) :
    (swapSet (q := q) T k).trace = if k ∈ T then (q : ℂ) else (q : ℂ) ^ 2 := by
  by_cases h : k ∈ T <;> simp only [swapSet, h, ite_true, ite_false, siteSwap_trace, siteOne_trace]

private lemma tr_swap_swapSet (T : Finset (Fin n)) (k : Fin n) :
    (siteSwap q * swapSet T k).trace = if k ∈ T then (q : ℂ) ^ 2 else (q : ℂ) := by
  by_cases h : k ∈ T <;>
    simp only [swapSet, h, ite_true, ite_false, swap_mul_one_trace, swap_mul_swap_trace]

private lemma swapSet_pullback (e : Gate n) (T : Finset (Fin n)) {u v : Fin n}
    (hu : u = e.fst ∧ v = e.snd ∨ u = e.snd ∧ v = e.fst) :
    swapSet (q := q) (pullback T u v) = onPair e (if v ∈ T then siteSwap q else 1) (swapSet T) := by
  have huv : (u = e.fst ∨ u = e.snd) ∧ (v = e.fst ∨ v = e.snd) := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hne : u ≠ v := by
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact e.ne
    · rw [h1, h2]; exact e.ne.symm
  have hm : ∀ i, i ∈ pullback T u v ↔ relabel u v i ∈ T := fun i => by simp [pullback]
  funext k
  simp only [swapSet, onPair, hm]
  by_cases hk : k = u
  · have hr : relabel u v k = v := by rw [hk, relabel, Function.update_self]
    have h' : k = e.fst ∨ k = e.snd := by rw [hk]; exact huv.1
    rw [hr]
    simp only [h', ite_true]
  · have hr : relabel u v k = k := by rw [relabel, Function.update_of_ne hk, id]
    rw [hr]
    by_cases hk2 : k = v
    · have h' : k = e.fst ∨ k = e.snd := by rw [hk2]; exact huv.2
      simp only [h', ite_true]
      rw [hk2]
    · have : ¬ (k = e.fst ∨ k = e.snd) := by
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]; simp [hk, hk2]
        · rw [← h1, ← h2]; simp [hk, hk2]
      simp only [this, ite_false]

private lemma gateCoeff_one (hq : 2 ≤ q) {a b : ℂ} (ha : a = (q : ℂ) ^ 4) (hb : b = (q : ℂ) ^ 2) :
    gateCoeffA a b q = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := cast_ne hq
  have h4 : (q : ℂ) ^ 4 - 1 = ((q : ℂ) ^ 2 + 1) * (((q : ℂ) - 1) * ((q : ℂ) + 1)) := by ring
  have h5 : (q : ℂ) ^ 2 * ((q : ℂ) ^ 4 - 1) ≠ 0 := by
    rw [h4]; exact mul_ne_zero (pow_ne_zero 2 h0) (mul_ne_zero h3 (mul_ne_zero h2 h1))
  rw [gateCoeffA, ha, hb, div_eq_one_iff_eq h5]
  ring

private lemma gateCoeff_zero {a b : ℂ} (ha : a = (q : ℂ) ^ 2) (hb : b = (q : ℂ) ^ 4) :
    gateCoeffA a b q = 0 := by
  rw [gateCoeffA, ha, hb, show (q : ℂ) ^ 2 * (q : ℂ) ^ 2 - (q : ℂ) ^ 4 = 0 by ring, zero_div]

private lemma gateCoeff_cross (hq : 2 ≤ q) {a b : ℂ} (ha : a = (q : ℂ) ^ 3)
    (hb : b = (q : ℂ) ^ 3) : gateCoeffA a b q = (q : ℂ) / ((q : ℂ) ^ 2 + 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := cast_ne hq
  have h4 : (q : ℂ) ^ 4 - 1 = ((q : ℂ) ^ 2 + 1) * (((q : ℂ) - 1) * ((q : ℂ) + 1)) := by ring
  have h5 : (q : ℂ) ^ 2 * ((q : ℂ) ^ 4 - 1) ≠ 0 := by
    rw [h4]; exact mul_ne_zero (pow_ne_zero 2 h0) (mul_ne_zero h3 (mul_ne_zero h2 h1))
  rw [gateCoeffA, ha, hb, div_eq_div_iff h5 h3]
  ring

private lemma gateMoment_Phi_char (hq : 2 ≤ q) (e : Gate n) (T : Finset (Fin n)) :
    gateMoment e (Phi (q := q) (charF T)) = Phi ((gateKernel (q : ℝ) e).mulVec (charF T)) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  obtain ⟨h0, h1, h2, h3⟩ := cast_ne hq
  have hmv : (gateKernel (q : ℝ) e).mulVec (charF T) =
      fun x => (if Crosses T (e.fst, e.snd) then eta q else 1) *
        ((charF (pullback T e.fst e.snd) x + charF (pullback T e.snd e.fst) x) / 2) :=
    funext (gate_char hq' e T)
  rw [hmv, Phi_comb, Phi_char, Phi_char, Phi_char, gateMoment_prodOp hq,
    swapSet_pullback (q := q) e T (Or.inl ⟨rfl, rfl⟩),
    swapSet_pullback (q := q) e T (Or.inr ⟨rfl, rfl⟩)]
  simp only [tr_swapSet, tr_swap_swapSet]
  have heta : (((eta (q : ℝ) : ℝ) : ℂ)) / 2 = (q : ℂ) / ((q : ℂ) ^ 2 + 1) := by
    simp only [eta]
    push_cast
    field_simp
  by_cases ha : e.fst ∈ T <;> by_cases hb : e.snd ∈ T
  · have hc : ¬ Crosses T (e.fst, e.snd) := by simp [Crosses, ha, hb]
    simp only [ha, hb, ite_true, hc, ite_false, Complex.ofReal_one]
    rw [gateCoeff_zero (by ring) (by ring), gateCoeff_one hq (by ring) (by ring), zero_smul,
      one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · have hc : Crosses T (e.fst, e.snd) := by simp [Crosses, ha, hb]
    simp only [ha, hb, ite_true, ite_false, hc, ite_true, heta]
    rw [gateCoeff_cross hq (by ring) (by ring), gateCoeff_cross hq (by ring) (by ring), smul_add]
  · have hc : Crosses T (e.fst, e.snd) := by simp [Crosses, ha, hb]
    simp only [ha, hb, ite_true, ite_false, hc, ite_true, heta]
    rw [gateCoeff_cross hq (by ring) (by ring), gateCoeff_cross hq (by ring) (by ring), smul_add]
    exact add_comm _ _
  · have hc : ¬ Crosses T (e.fst, e.snd) := by simp [Crosses, ha, hb]
    simp only [ha, hb, ite_false, hc, ite_false, Complex.ofReal_one]
    rw [gateCoeff_one hq (by ring) (by ring), gateCoeff_zero (by ring) (by ring), zero_smul,
      one_smul, add_zero, ← two_smul ℂ, smul_smul]
    norm_num

private lemma char_expansion (f : Config n → ℝ) :
    ∃ c : Finset (Fin n) → ℝ, f = fun y => ∑ T, c T * charF T y := by
  refine ⟨fun T => (2 ^ n)⁻¹ * ∑ x, f x * charF T x, ?_⟩
  funext y
  have h : ∑ T, ((2 ^ n)⁻¹ * ∑ x, f x * charF T x) * charF T y =
      (2 ^ n)⁻¹ * ∑ x, f x * ((2 : ℝ) ^ n * if y = x then 1 else 0) := by
    simp only [indicator_expansion, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun T _ => ?_
    ring
  rw [h]
  simp
  field_simp

private lemma gateMoment_Phi (hq : 2 ≤ q) (e : Gate n) (f : Config n → ℝ) :
    gateMoment e (Phi (q := q) f) = Phi ((gateKernel (q : ℝ) e).mulVec f) := by
  obtain ⟨c, rfl⟩ := char_expansion f
  have hP : (gateKernel (q : ℝ) e).mulVec (fun y => ∑ T, c T * charF T y) =
      fun y => ∑ T, c T * (gateKernel (q : ℝ) e).mulVec (charF T) y := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hP, Phi_lin, Phi_lin (g := fun T => (gateKernel (q : ℝ) e).mulVec (charF T)), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_smul, gateMoment_Phi_char hq]

private lemma schedMoment_Phi (hq : 2 ≤ q) (S : List (Gate n)) (f : Config n → ℝ) :
    schedMoment S (Phi (q := q) f) = Phi ((schedKernel (q : ℝ) S).mulVec f) := by
  induction S with
  | nil => simp [schedMoment, schedKernel]
  | cons e S ih =>
    have hk : schedKernel (q : ℝ) (e :: S) = gateKernel q e * schedKernel q S := by
      simp [schedKernel]
    change gateMoment e (schedMoment S (Phi f)) = _
    rw [ih, gateMoment_Phi hq, hk, Matrix.mulVec_mulVec]

/-- `M_e Q_τ = ∑_σ P_e(σ, τ) Q_σ`, from `gate_char`. -/
theorem schedMoment_Qop (hq : 2 ≤ q) (S : List (Gate n)) (τ : Config n) :
    schedMoment S (Qop (q := q) τ) = ∑ σ, (schedKernel (q : ℝ) S σ τ : ℂ) • Qop σ := by
  have hind : Phi (q := q) (fun y : Config n => if y = τ then 1 else 0) = Qop τ := by
    rw [Phi, Finset.sum_eq_single τ]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [← hind, schedMoment_Phi hq, Phi]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.mulVec, dotProduct]

private lemma schedMoment_allE (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) (l : List (Fin n)) :
    schedMoment S ∘ₗ allE l = (schedMoment S : Op n q →ₗ[ℂ] Op n q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change schedMoment S ∘ₗ siteE a ∘ₗ allE l = _
    rw [← LinearMap.comp_assoc, schedMoment_siteE hq (hcov a), ih]

/-- A schedule touching every site is measure-and-prepare onto the `Q_x`. -/
theorem schedMoment_expansion (hq : 2 ≤ q) {S : List (Gate n)}
    (hcov : ∀ k, ∃ e ∈ S, k = e.fst ∨ k = e.snd) (Z : Op n q) :
    schedMoment S Z = ∑ τ, ∑ σ, ((schedKernel (q : ℝ) S σ τ : ℂ) * qCoeff τ Z) • Qop σ := by
  have h := LinearMap.congr_fun (schedMoment_allE hq hcov (List.finRange n)) Z
  rw [← h, LinearMap.comp_apply]
  change schedMoment S (((List.finRange n).foldr (fun k L => siteE k ∘ₗ L) LinearMap.id) Z) = _
  rw [allSites_expansion hq, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smul, schedMoment_Qop hq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul, mul_comm]

end BlockEquilibration
