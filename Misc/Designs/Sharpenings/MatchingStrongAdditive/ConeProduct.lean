import Misc.Designs.Sharpenings.MatchingStrongAdditive.ConeOperator

/-!
# Products of traceless operators, seen by a typical state

For traceless contractions `E_i` on the sites `i ∈ B` the operator `∏ E_i` before `s` random matching layers has, in a typical
state, an expectation of its square of at most `κ^|B|`, for `|B| ≤ η n`. The sites of `B` whose cone is a tree that meets no
other cone each give an operator of `exists_cone_operator`. There are few other sites (`listAvg_pow_badSites_le`), and they
cost a factor at most `1`. Given the shape of the trees, their sites are at random positions. They are placed one after the
other; the sites that are already used are replaced by the maximally mixed state, which keeps the state typical.

## Main results

* `fixAvg_prod_le`: the product of operators at random disjoint positions;
* **`exists_testerBound`**.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

variable {n q r r' : ℕ}

/-- The average over the relabellings that fix every site of `B`. -/
def fixAvg (B : Finset (Fin n)) (f : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  ((Finset.univ.filter fun ν : Equiv.Perm (Fin n) => ∀ i ∈ B, ν i = i).card : ℝ)⁻¹ *
    ∑ ν ∈ Finset.univ.filter (fun ν : Equiv.Perm (Fin n) => ∀ i ∈ B, ν i = i), f ν

namespace ConeProd

open ConeOp

/-! ## Averages over the relabellings that fix `B` -/

theorem mem_stab {B : Finset (Fin n)} {ν : Equiv.Perm (Fin n)} :
    ν ∈ Finset.univ.filter (fun ν : Equiv.Perm (Fin n) => ∀ i ∈ B, ν i = i) ↔ ∀ i ∈ B, ν i = i := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem card_stab_pos (B : Finset (Fin n)) :
    (0 : ℝ) < ((Finset.univ.filter fun ν : Equiv.Perm (Fin n) => ∀ i ∈ B, ν i = i).card : ℝ) :=
  Nat.cast_pos.2 (Finset.card_pos.2 ⟨1, mem_stab.2 fun _ _ => rfl⟩)

theorem fixAvg_mono {B : Finset (Fin n)} {f g : Equiv.Perm (Fin n) → ℝ}
    (h : ∀ ν : Equiv.Perm (Fin n), (∀ i ∈ B, ν i = i) → f ν ≤ g ν) : fixAvg B f ≤ fixAvg B g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν hν => h ν (mem_stab.1 hν)) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem fixAvg_congr {B : Finset (Fin n)} {f g : Equiv.Perm (Fin n) → ℝ}
    (h : ∀ ν : Equiv.Perm (Fin n), (∀ i ∈ B, ν i = i) → f ν = g ν) : fixAvg B f = fixAvg B g :=
  le_antisymm (fixAvg_mono fun ν hν => (h ν hν).le) (fixAvg_mono fun ν hν => (h ν hν).ge)

theorem fixAvg_const (B : Finset (Fin n)) (c : ℝ) : fixAvg B (fun _ => c) = c := by
  unfold fixAvg
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (card_stab_pos B).ne', one_mul]

theorem fixAvg_nonneg {B : Finset (Fin n)} {f : Equiv.Perm (Fin n) → ℝ} (h : ∀ ν, 0 ≤ f ν) : 0 ≤ fixAvg B f :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ν _ => h ν)

theorem fixAvg_const_mul (B : Finset (Fin n)) (c : ℝ) (f : Equiv.Perm (Fin n) → ℝ) :
    fixAvg B (fun ν => c * f ν) = c * fixAvg B f := by
  unfold fixAvg
  rw [← Finset.mul_sum]
  ring

theorem fixAvg_swap (B C : Finset (Fin n)) (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    fixAvg B (fun ν => fixAvg C fun τ => F ν τ) = fixAvg C fun τ => fixAvg B fun ν => F ν τ := by
  unfold fixAvg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem permAvg_eq_fixAvg (f : Equiv.Perm (Fin n) → ℝ) : StrongKDesign.permAvg n f = fixAvg ∅ f := by
  have h : (Finset.univ.filter fun ν : Equiv.Perm (Fin n) => ∀ i ∈ (∅ : Finset (Fin n)), ν i = i) = Finset.univ :=
    Finset.filter_true_of_mem fun ν _ i hi => absurd hi (Finset.notMem_empty i)
  unfold StrongKDesign.permAvg fixAvg
  rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem inv_fixes {B : Finset (Fin n)} {μ : Equiv.Perm (Fin n)} (hμ : ∀ i ∈ B, μ i = i) : ∀ i ∈ B, μ⁻¹ i = i := by
  intro i hi
  have h : μ⁻¹ (μ i) = i := Equiv.symm_apply_apply μ i
  rwa [hμ i hi] at h

theorem fixAvg_mul_right {B : Finset (Fin n)} {μ : Equiv.Perm (Fin n)} (hμ : ∀ i ∈ B, μ i = i)
    (f : Equiv.Perm (Fin n) → ℝ) : fixAvg B (fun ν => f (ν * μ)) = fixAvg B f := by
  have hmul : ∀ ν τ : Equiv.Perm (Fin n), (∀ i ∈ B, ν i = i) → (∀ i ∈ B, τ i = i) → ∀ i ∈ B, (ν * τ) i = i := by
    intro ν τ hν hτ i hi
    show ν (τ i) = i
    rw [hτ i hi, hν i hi]
  have h : ∑ ν ∈ Finset.univ.filter (fun ν : Equiv.Perm (Fin n) => ∀ i ∈ B, ν i = i), f (ν * μ) =
      ∑ ν ∈ Finset.univ.filter (fun ν : Equiv.Perm (Fin n) => ∀ i ∈ B, ν i = i), f ν :=
    Finset.sum_nbij' (fun ν => ν * μ) (fun ν => ν * μ⁻¹)
      (fun ν hν => mem_stab.2 (hmul ν μ (mem_stab.1 hν) hμ))
      (fun ν hν => mem_stab.2 (hmul ν μ⁻¹ (mem_stab.1 hν) (inv_fixes hμ)))
      (fun ν _ => mul_inv_cancel_right ν μ) (fun ν _ => inv_mul_cancel_right ν μ) fun _ _ => rfl
  unfold fixAvg
  rw [h]

/-- The average can be taken in two steps: first more sites are fixed. -/
theorem fixAvg_tower {B C : Finset (Fin n)} (h : B ⊆ C) (F : Equiv.Perm (Fin n) → ℝ) :
    fixAvg B F = fixAvg B fun ν => fixAvg C fun τ => F (ν * τ) := by
  rw [fixAvg_swap]
  have h1 : fixAvg C (fun τ => fixAvg B fun ν => F (ν * τ)) = fixAvg C fun _ => fixAvg B F :=
    fixAvg_congr fun τ hτ => fixAvg_mul_right (fun i hi => hτ i (h hi)) F
  rw [h1, fixAvg_const]

theorem permAvg_mul_left (ρ : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin n) → ℝ) :
    StrongKDesign.permAvg n (fun ν => f (ρ * ν)) = StrongKDesign.permAvg n f := by
  have h : ∑ ν : Equiv.Perm (Fin n), f (ρ * ν) = ∑ ν : Equiv.Perm (Fin n), f ν :=
    Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun _ => rfl
  unfold StrongKDesign.permAvg
  rw [h]

theorem permAvg_mem (w : Fin n) (B : Finset (Fin n)) :
    StrongKDesign.permAvg n (fun σ => if σ w ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) / n := by
  have h1 := SharpLower.permAvg_subset ({w} : Finset (Fin n)) B
  rw [Finset.card_singleton, Nat.choose_one_right, Nat.choose_one_right] at h1
  rw [← h1]
  refine congrArg (StrongKDesign.permAvg n) (funext fun σ => if_congr ⟨fun h x hx => ?_, fun h => ?_⟩ rfl rfl)
  · rw [Finset.mem_singleton.1 hx]
    exact h
  · exact h w (Finset.mem_singleton_self w)

/-- **Fixing the sites of `B` costs a factor of at most `2`** for a function of the positions of a few other sites. -/
theorem fixAvg_le_two_mul {B W : Finset (Fin n)} {f : Equiv.Perm (Fin n) → ℝ} (hf : ∀ ν, 0 ≤ f ν)
    (hd : Disjoint W B) (hdep : ∀ ν μ : Equiv.Perm (Fin n), (∀ v ∈ W, ν v = μ v) → f ν = f μ)
    (hn : 2 * (W.card * B.card) ≤ n) : fixAvg B f ≤ 2 * StrongKDesign.permAvg n f := by
  obtain ⟨a, ha⟩ : ∃ a, a = fixAvg B f := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact fixAvg_nonneg hf
  have key : ∀ ν : Equiv.Perm (Fin n), a * (1 - ∑ w ∈ W, if ν w ∈ B then (1 : ℝ) else 0) ≤
      fixAvg B fun ρ => f (ρ * ν) := by
    intro ν
    by_cases h : ∀ w ∈ W, ν w ∉ B
    · have h1 : ∑ w ∈ W, (if ν w ∈ B then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun w hw => ite_eq_right (h w hw)
      obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin n → Fin n, (∀ v, v ∈ B → k v = v) ∧ ∀ v, v ∉ B → k v = ν v :=
        ⟨fun v => if v ∈ B then v else ν v, fun v hv => ite_eq_left hv, fun v hv => ite_eq_right hv⟩
      have hW : ∀ v, v ∈ W ∪ B → v ∉ B → v ∈ W := fun v hv hvB => (Finset.mem_union.1 hv).resolve_right hvB
      obtain ⟨μ, hμ⟩ := exists_perm_eqOn (W ∪ B) k fun b hb c hc hbc => by
        by_cases hbB : b ∈ B
        · by_cases hcB : c ∈ B
          · rwa [hk1 b hbB, hk1 c hcB] at hbc
          · rw [hk1 b hbB, hk2 c hcB] at hbc
            exact absurd (by rw [← hbc]; exact hbB) (h c (hW c hc hcB))
        · by_cases hcB : c ∈ B
          · rw [hk2 b hbB, hk1 c hcB] at hbc
            exact absurd (by rw [hbc]; exact hcB) (h b (hW b hb hbB))
          · rw [hk2 b hbB, hk2 c hcB] at hbc
            exact ν.injective hbc
      have hμB : ∀ i ∈ B, μ i = i := fun i hi => (hμ i (Finset.mem_union_right _ hi)).trans (hk1 i hi)
      have hμW : ∀ v ∈ W, ν v = μ v := fun v hv =>
        ((hμ v (Finset.mem_union_left _ hv)).trans (hk2 v (Finset.disjoint_left.1 hd hv))).symm
      have h2 : fixAvg B (fun ρ => f (ρ * ν)) = a := by
        rw [ha, ← fixAvg_mul_right hμB f]
        exact fixAvg_congr fun ρ _ => hdep _ _ fun v hv => congrArg ρ (hμW v hv)
      have h9 : a * (1 - 0) = a := by ring
      rw [h1, h2]
      exact h9.le
    · have h' : ∃ w ∈ W, ν w ∈ B := by
        by_contra hno
        exact h fun w hw hwB => hno ⟨w, hw, hwB⟩
      obtain ⟨w, hw, hwB⟩ := h'
      have h1 : (1 : ℝ) ≤ ∑ w ∈ W, if ν w ∈ B then (1 : ℝ) else 0 := by
        have h2 := Finset.single_le_sum (f := fun w => if ν w ∈ B then (1 : ℝ) else 0) (s := W)
          (fun v _ => by
            show (0 : ℝ) ≤ if ν v ∈ B then (1 : ℝ) else 0
            split_ifs
            · exact zero_le_one
            · exact le_refl _) hw
        have h3 : (if ν w ∈ B then (1 : ℝ) else 0) = 1 := ite_eq_left hwB
        exact h3.ge.trans h2
      refine le_trans ?_ (fixAvg_nonneg fun ρ => hf _)
      exact mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.2 h1)
  have h1 := permAvg_mono key
  have h2 : StrongKDesign.permAvg n (fun ν => fixAvg B fun ρ => f (ρ * ν)) = StrongKDesign.permAvg n f := by
    rw [permAvg_eq_fixAvg, fixAvg_swap]
    have h3 : fixAvg B (fun ρ => fixAvg ∅ fun ν => f (ρ * ν)) = fixAvg B fun _ => StrongKDesign.permAvg n f :=
      fixAvg_congr fun ρ _ => by rw [← permAvg_eq_fixAvg, permAvg_mul_left]
    rw [h3, fixAvg_const]
  have h4 : StrongKDesign.permAvg n (fun ν => ∑ w ∈ W, if ν w ∈ B then (1 : ℝ) else 0) = W.card * ((B.card : ℝ) / n) := by
    refine (permAvg_sum W fun w ν => if ν w ∈ B then (1 : ℝ) else 0).trans ?_
    refine (Finset.sum_congr rfl fun w _ => permAvg_mem w B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h5 : StrongKDesign.permAvg n (fun ν => a * (1 - ∑ w ∈ W, if ν w ∈ B then (1 : ℝ) else 0)) =
      a * (1 - W.card * ((B.card : ℝ) / n)) := by
    rw [permAvg_const_mul, permAvg_sub, permAvg_const, h4]
  rw [h2, h5] at h1
  have h6 : (W.card : ℝ) * ((B.card : ℝ) / n) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
    have h7 : ((2 * (W.card * B.card) : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_two] at h7
    linarith only [h7]
  have h8 := mul_le_mul_of_nonneg_left h6 ha0
  rw [← ha]
  rw [mul_sub, mul_one] at h1
  linarith only [h1, h8]

/-! ## Products of operators -/

section Products

variable {p p' : ℕ}

theorem actsOn_list_prod (hq : 1 ≤ q) {W : Finset (Fin n)} (L : List (SecOp n q p p' Unit))
    (h : ∀ X ∈ L, ActsOn p p' Unit W X) : ActsOn p p' Unit W L.prod := by
  induction L with
  | nil =>
    rw [List.prod_nil]
    exact actsOn_one p p' Unit W
  | cons X L ih =>
    rw [List.prod_cons]
    exact actsOn_mul hq (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem X hY))

theorem siteShift_list_prod (ν : Equiv.Perm (Fin n)) (L : List (SecOp n q p p' Unit)) :
    siteShift ν L.prod = (L.map (siteShift ν)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil, siteShift_one_op]
  | cons X L ih => rw [List.prod_cons, List.map_cons, List.prod_cons, siteShift_mul, ih]

theorem trace_siteShift_mul_eq (ν : Equiv.Perm (Fin n)) (Z y : SecOp n q p p' Unit) :
    (siteShift ν Z * y).trace = (Z * siteShift ν⁻¹ y).trace := by
  rw [← trace_siteShift ν⁻¹ (siteShift ν Z * y), siteShift_mul, siteShift_inv_siteShift]

/-- A product of contractions is a contraction. -/
theorem contr_mul {X Y : SecOp n q p p' Unit} (hX : (1 - X * Xᴴ).PosSemidef) (hY : (1 - Y * Yᴴ).PosSemidef) :
    (1 - X * Y * (X * Y)ᴴ).PosSemidef := by
  have h := hX.add (hY.mul_mul_conjTranspose_same X)
  have e : 1 - X * Y * (X * Y)ᴴ = (1 - X * Xᴴ) + X * (1 - Y * Yᴴ) * Xᴴ := by
    have e1 : X * (1 - Y * Yᴴ) * Xᴴ = X * Xᴴ - X * Y * (X * Y)ᴴ := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [e1, sub_add_sub_cancel]
  rw [e]
  exact h

theorem contr_list_prod (L : List (SecOp n q p p' Unit)) (h : ∀ X ∈ L, (1 - X * Xᴴ).PosSemidef) :
    (1 - L.prod * L.prodᴴ).PosSemidef := by
  induction L with
  | nil =>
    rw [List.prod_nil, conjTranspose_one, Matrix.mul_one, sub_self]
    exact Matrix.PosSemidef.zero
  | cons X L ih =>
    rw [List.prod_cons]
    exact contr_mul (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem X hY))

theorem exists_ofFn {β : Type*} (L : List β) : ∃ e : Fin L.length → β, List.ofFn e = L := by
  induction L with
  | nil => exact ⟨fun i => i.elim0, List.ofFn_zero⟩
  | cons a L ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(Fin.cons a e : Fin (L.length + 1) → β), ?_⟩
    have h : List.ofFn (Fin.cons a e : Fin (L.length + 1) → β) = a :: List.ofFn e := by
      rw [List.ofFn_succ]
      rfl
    exact h.trans (congrArg (List.cons a) he)

end Products

end ConeProd

open ConeOp ConeProd

/-- **Measuring a part of a typical state.** An operator `g ≥ 0` on the sites `W` is applied to `y`, and `W` is replaced by
the maximally mixed state. The result is typical, with `|W|` sites less. -/
theorem exists_measured (hq : 1 ≤ q) {x : ℝ} {W : Finset (Fin n)} {g y : SecOp n q (r + 1) (r' + 1) Unit}
    (hg : g.PosSemidef) (hW : ActsOn (r + 1) (r' + 1) Unit W g) (hy : y.PosSemidef) (hT : Typ x y) :
    ∃ y' : SecOp n q (r + 1) (r' + 1) Unit, y'.PosSemidef ∧ Typ (x - W.card) y' ∧ y'.trace.re = (g * y).trace.re ∧
      ∀ (W' : Finset (Fin n)) (h : SecOp n q (r + 1) (r' + 1) Unit), Disjoint W W' → ActsOn (r + 1) (r' + 1) Unit W' h →
        (h * y').trace = (h * g * y).trace := by
  have hF := isCondExp_depW (q := q) (p := r + 1) (p' := r' + 1) hq W
  have hcomm : ∀ Y : SecOp n q (r + 1) (r' + 1) Unit, depW W Y = Y → Commute g Y := by
    intro Y hY
    have hYa : ActsOn (r + 1) (r' + 1) Unit Wᶜ Y := (actsOn_iff_depW hq).2 (by rw [compl_compl]; exact hY)
    exact ActsOn.commute_of_disjoint disjoint_compl_right hW hYa
  have hherm : (depW W (g * y)).IsHermitian := by
    show (depW W (g * y))ᴴ = depW W (g * y)
    have h1 : (g * y)ᴴ = y * g := by rw [conjTranspose_mul, hg.isHermitian.eq, hy.isHermitian.eq]
    rw [← hF.map_conjTranspose, h1]
    exact (hF.map_mul_comm hcomm y).symm
  refine ⟨depW W (g * y), relSandwich_posSemidef_of_trace hherm fun Z hZ => ?_, fun V i j hV => ?_, ?_, fun W' h hd hh => ?_⟩
  · have h1 : (Z * depW W (g * y)).trace = (depW W Z * g * y).trace := by
      rw [← hF.trace_mul, Matrix.mul_assoc]
    rw [h1]
    have h2 : (depW W Z * g).PosSemidef :=
      Rqc.posSemidef_mul_of_commute (hF.posSemidef _ hZ) hg (hcomm _ (hF.idem Z)).symm
    exact Rqc.re_trace_mul_nonneg h2 hy
  · obtain ⟨P, hP⟩ : ∃ P : SecOp n q (r + 1) (r' + 1) Unit, P = latPair Unit (V \ W) i j := ⟨_, rfl⟩
    have hPa : ActsOn (r + 1) (r' + 1) Unit (V \ W) P := by
      rw [hP]
      exact actsOn_latPair hq (V \ W) i j
    have hdW : Disjoint W (V \ W) := Finset.disjoint_left.2 fun v hv hv' => (Finset.mem_sdiff.1 hv').2 hv
    have hPF : depW W P = P := depW_of_disjoint hq hdW hPa
    have hsub : (V \ W)ᶜ ⊆ Vᶜ ∪ W := by
      intro v hv
      by_cases hvW : v ∈ W
      · exact Finset.mem_union_right _ hvW
      · exact Finset.mem_union_left _ (Finset.mem_compl.2 fun hvV =>
          Finset.mem_compl.1 hv (Finset.mem_sdiff.2 ⟨hvV, hvW⟩))
    have hcard : (((V \ W)ᶜ).card : ℝ) ≤ x := by
      have h1 : ((V \ W)ᶜ).card ≤ (Vᶜ).card + W.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : (((V \ W)ᶜ).card : ℝ) ≤ (((Vᶜ).card + W.card : ℕ) : ℝ) := Nat.cast_le.2 h1
      rw [Nat.cast_add] at h2
      linarith only [h2, hV]
    have hPy : P * y = 0 := by
      rw [hP]
      exact hT (V \ W) i j hcard
    have h3 : P * depW W (g * y) = 0 := by
      have h4 := hF.mul_left P (g * y)
      have h5 : P * (g * y) = g * (P * y) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hcomm P hPF).eq]
      rw [hPF, h5, hPy, Matrix.mul_zero, map_zero] at h4
      exact h4.symm
    have hdI : Disjoint (V ∩ W) (V \ W) := Finset.disjoint_left.2 fun v hv hv' =>
      (Finset.mem_sdiff.1 hv').2 (Finset.mem_inter.1 hv).2
    have hV' : V ∩ W ∪ V \ W = V := by
      rw [Finset.union_comm]
      exact Finset.sdiff_union_inter V W
    have h6 := latPair_mul_of_disjoint (q := q) (α := Unit) hq hdI i j
    rw [hV', ← hP] at h6
    rw [← h6, Matrix.mul_assoc, h3, Matrix.mul_zero]
  · rw [hF.trace]
  · rw [← hF.trace_mul, depW_of_disjoint hq hd hh, Matrix.mul_assoc]

/-- `fixAvg_prod_le` with the hypotheses in the form of the induction on the number of operators. -/
theorem ConeProd.fixAvg_prod_aux (hq : 1 ≤ q) {x₀ κ : ℝ} (hκ : 0 ≤ κ) {K : ℕ} (m : ℕ) : ∀ (B : Finset (Fin n))
    (W : Fin m → Finset (Fin n)) (g : Fin m → SecOp n q (r + 1) (r' + 1) Unit) (x : ℝ)
    (y : SecOp n q (r + 1) (r' + 1) Unit), (∀ l, (g l).PosSemidef) → (∀ l, ActsOn (r + 1) (r' + 1) Unit (W l) (g l)) →
    (∀ l, (W l).card ≤ K) → (∀ l, Disjoint (W l) B) → (∀ l l', l ≠ l' → Disjoint (W l) (W l')) →
    4 * (K + 1) * (B.card + K * m) ≤ n → x₀ + K * m ≤ x →
    (∀ l, ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ x₀ y →
      StrongKDesign.permAvg n (fun ν => (siteShift ν (g l) * y).trace.re) ≤ κ * y.trace.re) →
    y.PosSemidef → Typ x y →
    fixAvg B (fun ν => ((List.ofFn fun l => siteShift ν (g l)).prod * y).trace.re) ≤ (2 * κ) ^ m * y.trace.re := by
  induction m with
  | zero =>
    intro B W g x y _ _ _ _ _ _ _ _ _ _
    have h : fixAvg B (fun ν => ((List.ofFn fun l => siteShift ν (g l)).prod * y).trace.re) = y.trace.re :=
      (fixAvg_congr fun ν _ => by rw [List.ofFn_zero, List.prod_nil, Matrix.one_mul]).trans (fixAvg_const B y.trace.re)
    rw [h, pow_zero, one_mul]
  | succ m ih =>
    intro B W g x y hg hW hK hB hdisj hn hx hsmall hy hT
    obtain ⟨P, hP⟩ : ∃ P : Equiv.Perm (Fin n) → SecOp n q (r + 1) (r' + 1) Unit,
        ∀ τ, P τ = (List.ofFn fun l : Fin m => siteShift τ (g l.succ)).prod := ⟨_, fun _ => rfl⟩
    have hsplit : ∀ ν : Equiv.Perm (Fin n),
        (List.ofFn fun l => siteShift ν (g l)).prod = siteShift ν (g 0) * P ν := by
      intro ν
      rw [List.ofFn_succ, List.prod_cons, hP]
    have c1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    have c2 : ((W 0).card : ℝ) ≤ K := Nat.cast_le.2 (hK 0)
    have c3 : (0 : ℝ) ≤ (K : ℝ) * m := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have c4 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have c5 : (K : ℝ) * ((m : ℝ) + 1) = K * m + K := by ring
    rw [c1, c5] at hx
    -- the operators after the first one, for a relabelling that fixes the sites of the first one
    have hPa : ∀ τ : Equiv.Perm (Fin n), (∀ i ∈ B ∪ W 0, τ i = i) → ActsOn (r + 1) (r' + 1) Unit (W 0)ᶜ (P τ) := by
      intro τ hτ
      rw [hP]
      refine actsOn_list_prod hq _ fun X hX => ?_
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hX
      refine actsOn_mono hq (fun v hv => ?_) (actsOn_siteShift (hW l.succ) τ)
      obtain ⟨u, hu, huv⟩ := Finset.mem_map.1 hv
      have huv' : τ u = v := huv
      refine Finset.mem_compl.2 fun hv0 => ?_
      have h1 : τ v = v := hτ v (Finset.mem_union_right _ hv0)
      have h2 : u = v := τ.injective (huv'.trans h1.symm)
      rw [h2] at hu
      exact Finset.disjoint_left.1 (hdisj l.succ 0 (Fin.succ_ne_zero l)) hu hv0
    have inner : ∀ ν : Equiv.Perm (Fin n), (∀ i ∈ B, ν i = i) →
        fixAvg (B ∪ W 0) (fun τ => ((List.ofFn fun l => siteShift (ν * τ) (g l)).prod * y).trace.re) ≤
          (2 * κ) ^ m * (siteShift ν (g 0) * y).trace.re := by
      intro ν _
      obtain ⟨y', hy', hT', htr, hmeas⟩ := exists_measured hq (hg 0) (hW 0) (posSemidef_siteShift ν⁻¹ hy)
        (typ_siteShift hT ν⁻¹)
      have h1 : fixAvg (B ∪ W 0) (fun τ => ((List.ofFn fun l => siteShift (ν * τ) (g l)).prod * y).trace.re) =
          fixAvg (B ∪ W 0) fun τ => ((List.ofFn fun l : Fin m => siteShift τ (g l.succ)).prod * y').trace.re := by
        refine fixAvg_congr fun τ hτ => congrArg Complex.re ?_
        have e1 : siteShift (ν * τ) (g 0) = siteShift ν (g 0) := by
          rw [← siteShift_comp, siteShift_of_fixed (hW 0) fun v hv => hτ v (Finset.mem_union_right _ hv)]
        have e2 : P (ν * τ) = siteShift ν (P τ) := by
          have e3 : (fun l : Fin m => siteShift (ν * τ) (g l.succ)) =
              siteShift ν ∘ fun l : Fin m => siteShift τ (g l.succ) := rfl
          rw [hP, hP, siteShift_list_prod, List.map_ofFn, e3]
        have e4 : Commute (g 0) (P τ) := ActsOn.commute_of_disjoint disjoint_compl_right (hW 0) (hPa τ hτ)
        rw [hsplit, e1, e2, ← siteShift_mul, trace_siteShift_mul_eq, e4.eq, ← hP,
          hmeas (W 0)ᶜ (P τ) disjoint_compl_right (hPa τ hτ)]
      have n1 : 4 * (K + 1) * ((B ∪ W 0).card + K * m) ≤ n := by
        refine (Nat.mul_le_mul_left _ ?_).trans hn
        have d1 := Finset.card_union_le B (W 0)
        have d2 := hK 0
        have d3 : K * (m + 1) = K * m + K := by ring
        rw [d3]
        omega
      have h2 := ih (B ∪ W 0) (fun l => W l.succ) (fun l => g l.succ) (x - (W 0).card) y' (fun l => hg l.succ)
        (fun l => hW l.succ) (fun l => hK l.succ)
        (fun l => Finset.disjoint_left.2 fun v hv hv' => (Finset.mem_union.1 hv').elim
          (fun h => Finset.disjoint_left.1 (hB l.succ) hv h)
          fun h => Finset.disjoint_left.1 (hdisj l.succ 0 (Fin.succ_ne_zero l)) hv h)
        (fun l l' hl => hdisj l.succ l'.succ fun h => hl (Fin.succ_injective m h)) n1 (by linarith only [hx, c2])
        (fun l => hsmall l.succ) hy' hT'
      rw [h1, trace_siteShift_mul_eq, ← htr]
      exact h2
    rw [fixAvg_tower (Finset.subset_union_left : B ⊆ B ∪ W 0)]
    refine (fixAvg_mono inner).trans ?_
    rw [fixAvg_const_mul]
    have hκ2 : (0 : ℝ) ≤ (2 * κ) ^ m := pow_nonneg (mul_nonneg zero_le_two hκ) m
    have n2 : 2 * ((W 0).card * B.card) ≤ n := by
      refine le_trans ?_ hn
      have d1 : (W 0).card * B.card ≤ K * B.card := Nat.mul_le_mul_right _ (hK 0)
      have d2 : 4 * (K + 1) * (B.card + K * (m + 1)) =
          2 * (K * B.card) + (2 * (K * B.card) + 4 * B.card + 4 * (K + 1) * (K * (m + 1))) := by ring
      rw [d2]
      exact (Nat.mul_le_mul_left 2 d1).trans (Nat.le_add_right _ _)
    have h3 : fixAvg B (fun ν => (siteShift ν (g 0) * y).trace.re) ≤
        2 * StrongKDesign.permAvg n fun ν => (siteShift ν (g 0) * y).trace.re :=
      fixAvg_le_two_mul (W := W 0) (fun ν => Rqc.re_trace_mul_nonneg (posSemidef_siteShift ν (hg 0)) hy) (hB 0)
        (fun ν μ h => by rw [siteShift_congr (hW 0) h]) n2
    have h4 := hsmall 0 y hy (Typ.mono (by linarith only [hx, c3, c4]) hT)
    have h5 : fixAvg B (fun ν => (siteShift ν (g 0) * y).trace.re) ≤ 2 * κ * y.trace.re := by
      linarith only [h3, h4]
    refine (mul_le_mul_of_nonneg_left h5 hκ2).trans_eq ?_
    rw [pow_succ]
    ring

/-- **Operators at random disjoint positions.** Each `g l` has a small average over all positions in every `x/2`-typical
state. -/
theorem fixAvg_prod_le (hq : 1 ≤ q) {x κ : ℝ} (hκ : 0 ≤ κ) {K m : ℕ} {B : Finset (Fin n)} (W : Fin m → Finset (Fin n))
    (g : Fin m → SecOp n q (r + 1) (r' + 1) Unit) (hg : ∀ l, (g l).PosSemidef)
    (hW : ∀ l, ActsOn (r + 1) (r' + 1) Unit (W l) (g l)) (hK : ∀ l, (W l).card ≤ K) (hB : ∀ l, Disjoint (W l) B)
    (hdisj : ∀ l l', l ≠ l' → Disjoint (W l) (W l')) (hn : 4 * (K + 1) * (B.card + K * m) ≤ n) (hx : 2 * ((K * m : ℕ) : ℝ) ≤ x)
    (hsmall : ∀ l, ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ (x / 2) y →
      StrongKDesign.permAvg n (fun ν => (siteShift ν (g l) * y).trace.re) ≤ κ * y.trace.re)
    {y : SecOp n q (r + 1) (r' + 1) Unit} (hy : y.PosSemidef) (hT : Typ x y) :
    fixAvg B (fun ν => ((List.ofFn fun l => siteShift ν (g l)).prod * y).trace.re) ≤ (2 * κ) ^ m * y.trace.re := by
  rw [Nat.cast_mul] at hx
  exact ConeProd.fixAvg_prod_aux hq (x₀ := x / 2) hκ m B W g x y hg hW hK hB hdisj hn (by linarith only [hx]) hsmall hy hT

/-- The product of the operators `E i`, `i ∈ B`. -/
def siteProd {p p' : ℕ} (B : Finset (Fin n)) (E : Fin n → SecOp n q p p' Unit) : SecOp n q p p' Unit :=
  (B.toList.map E).prod

/-- The product before the layers `Λ`. -/
def evolvedProd {p p' : ℕ} (Λ : List (Equiv.Perm (Fin n))) (B : Finset (Fin n)) (E : Fin n → SecOp n q p p' Unit) :
    SecOp n q p p' Unit := chanList p p' Unit (layersOf Λ).reverse (siteProd B E)

/-- **The bound on the testers**: in every `x`-typical state the evolved products on `B` have a mean square of at most `c`. -/
def TesterBound (q r r' : ℕ) (x : ℝ) (s : ℕ) (B : Finset (Fin n)) (c : ℝ) : Prop :=
  ∀ E : Fin n → SecOp n q (r + 1) (r' + 1) Unit, (∀ i ∈ B, SiteTester n q (r + 1) (r' + 1) i (E i)) →
    ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ x y →
      MatchWeak.listAvg n s (fun Λ => (evolvedProd Λ B E * (evolvedProd Λ B E)ᴴ * y).trace.re) ≤ c * y.trace.re

namespace ConeProd

theorem actsOn_siteProd (hq : 1 ≤ q) {p p' : ℕ} {S W : Finset (Fin n)} {E : Fin n → SecOp n q p p' Unit}
    (h : ∀ i ∈ S, ActsOn p p' Unit W (E i)) : ActsOn p p' Unit W (siteProd S E) := by
  refine actsOn_list_prod hq _ fun X hX => ?_
  obtain ⟨i, hi, hiX⟩ := List.mem_map.1 hX
  rw [← hiX]
  exact h i (Finset.mem_toList.1 hi)

theorem contr_siteProd {p p' : ℕ} {S : Finset (Fin n)} {E : Fin n → SecOp n q p p' Unit}
    (h : ∀ i ∈ S, (1 - E i * (E i)ᴴ).PosSemidef) : (1 - siteProd S E * (siteProd S E)ᴴ).PosSemidef := by
  refine contr_list_prod _ fun X hX => ?_
  obtain ⟨i, hi, hiX⟩ := List.mem_map.1 hX
  rw [← hiX]
  exact h i (Finset.mem_toList.1 hi)

theorem siteProd_empty {p p' : ℕ} (E : Fin n → SecOp n q p p' Unit) : siteProd ∅ E = 1 := by
  unfold siteProd
  rw [Finset.toList_empty, List.map_nil, List.prod_nil]

theorem pairwise_of_forall {β : Type*} {R : β → β → Prop} (L : List β) (h : ∀ a ∈ L, ∀ b ∈ L, R a b) : L.Pairwise R := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a L ih =>
    exact List.Pairwise.cons (fun b hb => h a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb))
      (ih fun b hb c hc => h b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))

/-- One factor can be taken out of a product of commuting factors. -/
theorem siteProd_insert {p p' : ℕ} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) {E : Fin n → SecOp n q p p' Unit}
    (hc : ∀ a ∈ insert i S, ∀ b ∈ insert i S, Commute (E a) (E b)) : siteProd (insert i S) E = E i * siteProd S E := by
  have hp : (insert i S).toList.Perm (i :: S.toList) := Finset.toList_insert hi
  have hpair : ((insert i S).toList.map E).Pairwise Commute := by
    refine pairwise_of_forall _ fun X hX Y hY => ?_
    obtain ⟨a, ha, haX⟩ := List.mem_map.1 hX
    obtain ⟨b, hb, hbY⟩ := List.mem_map.1 hY
    rw [← haX, ← hbY]
    exact hc a (Finset.mem_toList.1 ha) b (Finset.mem_toList.1 hb)
  have h : ((insert i S).toList.map E).prod = ((i :: S.toList).map E).prod := (hp.map E).prod_eq' hpair
  unfold siteProd
  rw [h, List.map_cons, List.prod_cons]

theorem commute_of_acts {p p' : ℕ} {X : Fin n → SecOp n q p p' Unit} {C : Fin n → Finset (Fin n)} {S : Finset (Fin n)}
    (hX : ∀ i ∈ S, ActsOn p p' Unit (C i) (X i)) (hd : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Disjoint (C i) (C j)) :
    ∀ a ∈ S, ∀ b ∈ S, Commute (X a) (X b) := by
  intro a ha b hb
  by_cases h : b = a
  · rw [h]
  · exact ActsOn.commute_of_disjoint (hd a ha b hb h) (hX a ha) (hX b hb)

/-- A site that is not bad: its cone is a tree and does not meet the other cones. -/
theorem good_of_mem {Λ : List (Equiv.Perm (Fin n))} {B : Finset (Fin n)} {i : Fin n} (h : i ∈ B \ badSites Λ B) :
    i ∈ B ∧ TreeOK Λ i ∧ ∀ j ∈ B, j ≠ i → Disjoint (cone Λ i) (cone Λ j) := by
  obtain ⟨hB, hb⟩ := Finset.mem_sdiff.1 h
  exact ⟨hB, Classical.byContradiction fun h' => hb (mem_badSites.2 ⟨hB, h'⟩)⟩

end ConeProd

/-- **Given the layers**: the good sites factor, the bad sites cost at most `1`. `g i` is the operator of
`exists_cone_operator`. -/
theorem posSemidef_prod_sub_evolvedProd (hq : 1 ≤ q) (hn : Even n) (Λ : List (Equiv.Perm (Fin n))) (B : Finset (Fin n))
    {E g : Fin n → SecOp n q (r + 1) (r' + 1) Unit} (hE : ∀ i ∈ B, SiteTester n q (r + 1) (r' + 1) i (E i))
    (hg : ∀ i ∈ B \ badSites Λ B, (g i).PosSemidef ∧ ActsOn (r + 1) (r' + 1) Unit ((cone Λ i).erase i) (g i) ∧
      (g i - chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i) *
        (chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i))ᴴ).PosSemidef) :
    (siteProd (B \ badSites Λ B) g - evolvedProd Λ B E * (evolvedProd Λ B E)ᴴ).PosSemidef := by
  have hbB : badSites Λ B ⊆ B := fun i hi => (mem_badSites.1 hi).1
  have hEc : ∀ a ∈ B, ∀ b ∈ B, Commute (E a) (E b) :=
    commute_of_acts (C := fun i => {i}) (fun i hi => (hE i hi).acts) fun i _ j _ hji => Finset.disjoint_singleton.2 hji.symm
  have hga : ∀ i ∈ B \ badSites Λ B, ActsOn (r + 1) (r' + 1) Unit (cone Λ i) (g i) := fun i hi =>
    actsOn_mono hq (Finset.erase_subset _ _) (hg i hi).2.1
  have hgc : ∀ a ∈ B \ badSites Λ B, ∀ b ∈ B \ badSites Λ B, Commute (g a) (g b) :=
    commute_of_acts (C := cone Λ) hga fun i hi j hj hji => (good_of_mem hi).2.2 j (good_of_mem hj).1 hji
  have key : ∀ S : Finset (Fin n), S ⊆ B \ badSites Λ B → (siteProd S g).PosSemidef ∧
      (siteProd S g - evolvedProd Λ (S ∪ badSites Λ B) E * (evolvedProd Λ (S ∪ badSites Λ B) E)ᴴ).PosSemidef := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [siteProd_empty, Finset.empty_union]
      exact ⟨Matrix.PosSemidef.one, contr_chanList _ (contr_siteProd fun i hi => (hE i (hbB hi)).contr)⟩
    | insert i S hiS ih =>
      intro hS
      have hiG : i ∈ B \ badSites Λ B := hS (Finset.mem_insert_self i S)
      have hSG : S ⊆ B \ badSites Λ B := fun a ha => hS (Finset.mem_insert_of_mem ha)
      obtain ⟨hG0, hG1⟩ := ih hSG
      obtain ⟨hiB, -, hid⟩ := good_of_mem hiG
      obtain ⟨g0, -, g1⟩ := hg i hiG
      have hiU : i ∉ S ∪ badSites Λ B := fun h => (Finset.mem_union.1 h).elim hiS (Finset.mem_sdiff.1 hiG).2
      have hUB : S ∪ badSites Λ B ⊆ B := Finset.union_subset (fun a ha => (Finset.mem_sdiff.1 (hSG ha)).1) hbB
      have hIB : insert i (S ∪ badSites Λ B) ⊆ B := Finset.insert_subset hiB hUB
      obtain ⟨A, hA⟩ : ∃ A, A = chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i) := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T, T = evolvedProd Λ (S ∪ badSites Λ B) E := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G, G = siteProd S g := ⟨_, rfl⟩
      rw [← hA] at g1
      rw [← hG] at hG0
      rw [← hG, ← hT] at hG1
      have e1 : siteProd (insert i S) g = g i * G := by
        rw [hG]
        exact siteProd_insert hiS fun a ha b hb => hgc a (hS ha) b (hS hb)
      have e2 : siteProd (insert i S ∪ badSites Λ B) E = E i * siteProd (S ∪ badSites Λ B) E := by
        rw [Finset.insert_union]
        exact siteProd_insert hiU fun a ha b hb => hEc a (hIB ha) b (hIB hb)
      have hEU : ActsOn (r + 1) (r' + 1) Unit (S ∪ badSites Λ B) (siteProd (S ∪ badSites Λ B) E) :=
        actsOn_siteProd hq fun j hj => actsOn_mono hq (Finset.singleton_subset_iff.2 hj) (hE j (hUB hj)).acts
      have hdc : Disjoint (({i} : Finset (Fin n)).biUnion (cone Λ)) ((S ∪ badSites Λ B).biUnion (cone Λ)) := by
        rw [Finset.singleton_biUnion]
        refine Finset.disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv'
        exact Finset.disjoint_left.1 (hid j (hUB hj) fun h => hiU (by rw [← h]; exact hj)) hv hvj
      have e3 : evolvedProd Λ (insert i S ∪ badSites Λ B) E = A * T := by
        rw [hT, hA]
        unfold evolvedProd
        rw [e2]
        exact chanList_layersOf_mul hq Λ hdc (hE i hiB).acts hEU
      -- the product of the other operators commutes with the operators on the cone of `i`
      have hGa : ActsOn (r + 1) (r' + 1) Unit (S.biUnion (cone Λ)) G := by
        rw [hG]
        exact actsOn_siteProd hq fun j hj => actsOn_mono hq (Finset.subset_biUnion_of_mem (cone Λ) hj) (hga j (hSG hj))
      have hdS : Disjoint (cone Λ i) (S.biUnion (cone Λ)) := by
        refine Finset.disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.1 hv'
        exact Finset.disjoint_left.1 (hid j (hUB (Finset.mem_union_left _ hj)) fun h => hiS (by rw [← h]; exact hj)) hv hvj
      have hAa : ActsOn (r + 1) (r' + 1) Unit (cone Λ i) A := by
        rw [hA]
        exact actsOn_evolved hn Λ (hE i hiB).acts
      have hAa' := actsOn_conjTranspose hq hAa
      have c1 : Commute (g i) G := ActsOn.commute_of_disjoint hdS (hga i hiG) hGa
      have c2 : Commute Aᴴ G := ActsOn.commute_of_disjoint hdS hAa' hGa
      have c3 : Commute (A * Aᴴ) G := ActsOn.commute_of_disjoint hdS (actsOn_mul hq hAa hAa') hGa
      have h1 : ((g i - A * Aᴴ) * G).PosSemidef := Rqc.posSemidef_mul_of_commute g1 hG0 (c1.sub_left c3)
      have h2 := hG1.mul_mul_conjTranspose_same A
      have e4 : g i * G - A * T * (A * T)ᴴ = (g i - A * Aᴴ) * G + A * (G - T * Tᴴ) * Aᴴ := by
        have e5 : A * (G - T * Tᴴ) * Aᴴ = A * Aᴴ * G - A * T * (A * T)ᴴ := by
          have e6 : A * Aᴴ * G = A * G * Aᴴ := by rw [Matrix.mul_assoc, c2.eq, Matrix.mul_assoc]
          rw [e6, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
          simp only [Matrix.mul_assoc]
        rw [e5, Matrix.sub_mul, sub_add_sub_cancel]
      refine ⟨?_, ?_⟩
      · rw [e1]
        exact Rqc.posSemidef_mul_of_commute g0 hG0 c1
      · rw [e1, e3, e4]
        exact h1.add h2
  have h := (key (B \ badSites Λ B) (Finset.Subset.refl _)).2
  rw [Finset.sdiff_union_of_subset hbB] at h
  exact h

namespace ConeProd

theorem listAvg_mono_length (s : ℕ) {F G : List (Equiv.Perm (Fin n)) → ℝ} (h : ∀ Λ, Λ.length = s → F Λ ≤ G Λ) :
    MatchWeak.listAvg n s F ≤ MatchWeak.listAvg n s G := by
  unfold MatchWeak.listAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => h (List.ofFn τ) (by rw [List.length_ofFn]))
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Relabelling the layers by permutations that fix `B` does not change an average over the layers. -/
theorem listAvg_eq_fixAvg (s : ℕ) (B : Finset (Fin n)) (F : List (Equiv.Perm (Fin n)) → ℝ) :
    MatchWeak.listAvg n s F = MatchWeak.listAvg n s fun Λ => fixAvg B fun ν => F (Λ.map fun σ => ν * σ) := by
  have h1 : fixAvg B (fun ν => MatchWeak.listAvg n s fun Λ => F (Λ.map fun σ => ν * σ)) = MatchWeak.listAvg n s F :=
    (fixAvg_congr fun ν _ => listAvg_map_mul s ν F).trans (fixAvg_const B _)
  rw [← h1]
  unfold MatchWeak.listAvg fixAvg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem scale_le {C D η b N : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N) (hb : b ≤ η * N) (h : η * C ≤ D) : C * b ≤ D * N := by
  have h1 := mul_le_mul_of_nonneg_left hb hC
  have h2 := mul_le_mul_of_nonneg_right h hN
  have h3 : C * (η * N) = η * C * N := by ring
  linarith only [h1, h2, h3]

/-- **The bound for given layers**, averaged over the relabellings that fix `B`. -/
theorem fixAvg_evolved_le (hq : 1 ≤ q) (hn : Even n) {κ : ℝ} (hκ : 0 ≤ κ) {s : ℕ} {x : ℝ}
    {Λ : List (Equiv.Perm (Fin n))} (hΛ : Λ.length = s) {B : Finset (Fin n)}
    {E g : Fin n → SecOp n q (r + 1) (r' + 1) Unit} (hE : ∀ i ∈ B, SiteTester n q (r + 1) (r' + 1) i (E i))
    (hg : ∀ i ∈ B \ badSites Λ B, (g i).PosSemidef ∧ ActsOn (r + 1) (r' + 1) Unit ((cone Λ i).erase i) (g i) ∧
      (g i - chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i) *
        (chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i))ᴴ).PosSemidef)
    (hsmall : ∀ i ∈ B \ badSites Λ B, ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ (x / 2) y →
      StrongKDesign.permAvg n (fun ν => (siteShift ν (g i) * y).trace.re) ≤ κ * y.trace.re)
    (hB : 4 * (2 ^ s + 1) * (B.card + 2 ^ s * B.card) ≤ n) (hx : 2 * ((2 ^ s * B.card : ℕ) : ℝ) ≤ x)
    {y : SecOp n q (r + 1) (r' + 1) Unit} (hy : y.PosSemidef) (hT : Typ x y) :
    fixAvg B (fun ν => (evolvedProd (Λ.map fun σ => ν * σ) B E * (evolvedProd (Λ.map fun σ => ν * σ) B E)ᴴ * y).trace.re) ≤
      (2 * κ) ^ (B \ badSites Λ B).card * y.trace.re := by
  have hD := posSemidef_prod_sub_evolvedProd hq hn Λ B hE hg
  obtain ⟨R, hR⟩ : ∃ R, R = siteProd (B \ badSites Λ B) g := ⟨_, rfl⟩
  rw [← hR] at hD
  have hEB : ActsOn (r + 1) (r' + 1) Unit B (siteProd B E) :=
    actsOn_siteProd hq fun j hj => actsOn_mono hq (Finset.singleton_subset_iff.2 hj) (hE j hj).acts
  -- the relabelled layers
  have h1 : fixAvg B (fun ν =>
      (evolvedProd (Λ.map fun σ => ν * σ) B E * (evolvedProd (Λ.map fun σ => ν * σ) B E)ᴴ * y).trace.re) ≤
        fixAvg B fun ν => (siteShift ν R * y).trace.re := by
    refine fixAvg_mono fun ν hν => ?_
    have e1 : evolvedProd (Λ.map fun σ => ν * σ) B E = siteShift ν (evolvedProd Λ B E) := by
      unfold evolvedProd
      rw [siteShift_layersOf, siteShift_of_fixed hEB hν]
    obtain ⟨T, hT'⟩ : ∃ T, T = evolvedProd Λ B E := ⟨_, rfl⟩
    rw [← hT'] at hD
    have e2 : siteShift ν T * (siteShift ν T)ᴴ = siteShift ν (T * Tᴴ) := by
      rw [siteShift_mul, siteShift_conjTranspose]
    have e3 : siteShift ν (R - T * Tᴴ) = siteShift ν R - siteShift ν (T * Tᴴ) := rfl
    have h2 := Rqc.re_trace_mul_nonneg (posSemidef_siteShift ν hD) hy
    rw [e3, Matrix.sub_mul, trace_sub, Complex.sub_re] at h2
    rw [e1, ← hT', e2]
    linarith only [h2]
  refine h1.trans ?_
  -- the good sites in a list
  obtain ⟨e, he⟩ := exists_ofFn (B \ badSites Λ B).toList
  have hlen : (B \ badSites Λ B).toList.length = (B \ badSites Λ B).card := Finset.length_toList _
  have hinj : Function.Injective e := List.nodup_ofFn.1 (by rw [he]; exact Finset.nodup_toList _)
  have hmem : ∀ l, e l ∈ B \ badSites Λ B := fun l =>
    Finset.mem_toList.1 (by rw [← he]; exact List.mem_ofFn.mpr ⟨l, rfl⟩)
  have h3 : ∀ ν : Equiv.Perm (Fin n), siteShift ν R = (List.ofFn fun l => siteShift ν (g (e l))).prod := by
    intro ν
    have e1 : R = (List.ofFn fun l => g (e l)).prod := by
      have e2 : List.ofFn (fun l => g (e l)) = (B \ badSites Λ B).toList.map g := by
        have e3 : (List.ofFn e).map g = List.ofFn (g ∘ e) := by rw [List.map_ofFn]
        rw [he] at e3
        exact e3.symm
      rw [hR, e2]
      rfl
    have e4 : (fun l => siteShift ν (g (e l))) = siteShift ν ∘ fun l => g (e l) := rfl
    rw [e1, siteShift_list_prod, List.map_ofFn, e4]
  have hle : (B \ badSites Λ B).toList.length ≤ B.card := by
    rw [hlen]
    exact Finset.card_le_card Finset.sdiff_subset
  have hle2 : 2 ^ s * (B \ badSites Λ B).toList.length ≤ 2 ^ s * B.card := Nat.mul_le_mul_left _ hle
  have h4 := fixAvg_prod_le (K := 2 ^ s) (B := B) (x := x) hq hκ (fun l => (cone Λ (e l)).erase (e l)) (fun l => g (e l))
    (fun l => (hg _ (hmem l)).1) (fun l => (hg _ (hmem l)).2.1)
    (fun l => by
      refine (Finset.card_le_card (Finset.erase_subset _ _)).trans ?_
      rw [← hΛ]
      exact card_cone_le Λ (e l))
    (fun l => Finset.disjoint_left.2 fun v hv hvB => by
      obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
      exact Finset.disjoint_left.1 ((good_of_mem (hmem l)).2.2 v hvB hv1) hv2 (Ops.mem_cone_self Λ v))
    (fun l l' hl => Finset.disjoint_left.2 fun v hv hv' =>
      Finset.disjoint_left.1 ((good_of_mem (hmem l)).2.2 (e l') (good_of_mem (hmem l')).1 fun h => hl (hinj h).symm)
        (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hv'))
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hle2 _)).trans hB)
    (by
      have h5 : ((2 ^ s * (B \ badSites Λ B).toList.length : ℕ) : ℝ) ≤ ((2 ^ s * B.card : ℕ) : ℝ) := Nat.cast_le.2 hle2
      linarith only [h5, hx])
    (fun l => hsmall _ (hmem l)) hy hT
  have h6 : fixAvg B (fun ν => (siteShift ν R * y).trace.re) =
      fixAvg B fun ν => ((List.ofFn fun l => siteShift ν (g (e l))).prod * y).trace.re :=
    fixAvg_congr fun ν _ => by rw [h3 ν]
  rw [h6, ← hlen]
  exact h4

end ConeProd

/-- **The testers are small.** -/
theorem exists_testerBound {q : ℕ} (hq : 2 ≤ q) (r r' : ℕ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (s n₀ : ℕ) (η : ℝ), 0 < η ∧ ∀ n : ℕ, n₀ ≤ n → Even n → ∀ B : Finset (Fin n), (B.card : ℝ) ≤ η * n →
      TesterBound q r r' (δ * n) s B (κ ^ B.card) := by
  have hq1 : 1 ≤ q := by omega
  -- the constants
  obtain ⟨κ₁, hκ₁, hκ₁1, hκ₁2⟩ : ∃ κ₁ : ℝ, 0 < κ₁ ∧ 6 * κ₁ ≤ 1 ∧ 6 * κ₁ ≤ κ := by
    have h1 := min_le_left κ 1
    have h2 := min_le_right κ 1
    have h3 : 0 < min κ 1 := lt_min hκ zero_lt_one
    exact ⟨min κ 1 / 6, by linarith only [h3], by linarith only [h2], by linarith only [h1]⟩
  obtain ⟨s, n₁, hs⟩ := exists_cone_operator hq r r' (show (0 : ℝ) < δ / 2 by linarith only [hδ]) hκ₁
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * κ₁ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by linarith only [hθ, hκ₁]
  have hθ1 : θ ≤ 1 := by linarith only [hθ, hκ₁1, hκ₁]
  have hθκ : θ * Real.exp 1 ≤ κ := by
    have h1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have h2 := mul_le_mul_of_nonneg_left h1 hθ0.le
    linarith only [h2, hθ, hκ₁2]
  have hK1 : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).2 hθ1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 : ℝ) ^ s := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    exact pow_pos zero_lt_two s
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 4 * (K + 1) * (1 + K) := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by
    rw [hC₁]
    positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 2 * K := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by linarith only [hC₂, hK0]
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = θ⁻¹ ^ 2 * 4 ^ s := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by
    rw [hC₃]
    exact mul_pos (pow_pos (inv_pos.2 hθ0) 2) (pow_pos (by norm_num) s)
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ : ∃ η : ℝ, 0 < η ∧ η * C₁ ≤ 1 ∧ η * C₂ ≤ δ ∧ η * C₃ ≤ 1 := by
    refine ⟨min (1 / C₁) (min (δ / C₂) (1 / C₃)), lt_min (div_pos zero_lt_one hC₁0)
      (lt_min (div_pos hδ hC₂0) (div_pos zero_lt_one hC₃0)), ?_, ?_, ?_⟩
    · exact (le_div_iff₀ hC₁0).1 (min_le_left _ _)
    · exact (le_div_iff₀ hC₂0).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀ hC₃0).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨s, max n₁ 2, η, hη0, fun n hn0 hn B hB E hE y hy hT => ?_⟩
  have n1 : n₁ ≤ n := (le_max_left _ _).trans hn0
  have n2 : 2 ≤ n := (le_max_right _ _).trans hn0
  have hN : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have b1 := scale_le hC₁0.le hN.le hB hη1
  have b2 := scale_le hC₂0.le hN.le hB hη2
  have b3 := scale_le hC₃0.le hN.le hB hη3
  have b0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hK' : ((2 ^ s : ℕ) : ℝ) = K := by rw [hK, Nat.cast_pow, Nat.cast_two]
  have hBn : 4 * (2 ^ s + 1) * (B.card + 2 ^ s * B.card) ≤ n := by
    have h1 : ((4 * (2 ^ s + 1) * (B.card + 2 ^ s * B.card) : ℕ) : ℝ) = C₁ * B.card := by
      rw [hC₁, hK]
      push_cast
      ring
    have h2 : ((4 * (2 ^ s + 1) * (B.card + 2 ^ s * B.card) : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [h1]
      linarith only [b1]
    exact Nat.cast_le.1 h2
  have hBx : 2 * ((2 ^ s * B.card : ℕ) : ℝ) ≤ δ * n := by
    rw [Nat.cast_mul, hK']
    rw [hC₂] at b2
    linarith only [b2]
  have hτ0 : 0 ≤ y.trace.re := (Complex.nonneg_iff.1 hy.trace_nonneg).1
  have hhalf : δ / 2 * (n : ℝ) = δ * n / 2 := by ring
  -- the average over the relabellings, for given layers
  have step : ∀ Λ : List (Equiv.Perm (Fin n)), Λ.length = s →
      fixAvg B (fun ν =>
        (evolvedProd (Λ.map fun σ => ν * σ) B E * (evolvedProd (Λ.map fun σ => ν * σ) B E)ᴴ * y).trace.re) ≤
          θ ^ B.card * y.trace.re * θ⁻¹ ^ (badSites Λ B).card := by
    intro Λ hΛ
    have hex : ∀ i : Fin n, ∃ g : SecOp n q (r + 1) (r' + 1) Unit, i ∈ B \ badSites Λ B →
        g.PosSemidef ∧ ActsOn (r + 1) (r' + 1) Unit ((cone Λ i).erase i) g ∧
          (g - chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i) *
            (chanList (r + 1) (r' + 1) Unit (layersOf Λ).reverse (E i))ᴴ).PosSemidef ∧
          ∀ y : SecOp n q (r + 1) (r' + 1) Unit, y.PosSemidef → Typ (δ / 2 * n) y →
            StrongKDesign.permAvg n (fun ν => (siteShift ν g * y).trace.re) ≤ κ₁ * y.trace.re := by
      intro i
      by_cases hi : i ∈ B \ badSites Λ B
      · obtain ⟨hiB, hiT, -⟩ := good_of_mem hi
        obtain ⟨g, hg⟩ := hs n Λ i (E i) n1 hn hΛ hiT (hE i hiB)
        exact ⟨g, fun _ => hg⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose g hg using hex
    have h1 := fixAvg_evolved_le hq1 hn hκ₁.le hΛ hE (fun i hi => ⟨(hg i hi).1, (hg i hi).2.1, (hg i hi).2.2.1⟩)
      (fun i hi y hy hT => (hg i hi).2.2.2 y hy (by rw [hhalf]; exact hT)) hBn hBx hy hT
    refine h1.trans_eq ?_
    rw [← hθ]
    have hcard : (B \ badSites Λ B).card + (badSites Λ B).card = B.card :=
      Finset.card_sdiff_add_card_eq_card fun i hi => (mem_badSites.1 hi).1
    have h2 : θ ^ (badSites Λ B).card * θ⁻¹ ^ (badSites Λ B).card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hθ0.ne', one_pow]
    have h3 : θ ^ B.card = θ ^ (B \ badSites Λ B).card * θ ^ (badSites Λ B).card := by rw [← hcard, pow_add]
    rw [h3]
    have h4 : θ ^ (B \ badSites Λ B).card * θ ^ (badSites Λ B).card * y.trace.re * θ⁻¹ ^ (badSites Λ B).card =
        θ ^ (B \ badSites Λ B).card * y.trace.re * (θ ^ (badSites Λ B).card * θ⁻¹ ^ (badSites Λ B).card) := by ring
    rw [h4, h2, mul_one]
  rw [listAvg_eq_fixAvg s B]
  refine (listAvg_mono_length s step).trans ?_
  rw [MatchWeak.listAvg_const_mul]
  have hbad : MatchWeak.listAvg n s (fun Λ => θ⁻¹ ^ (badSites Λ B).card) ≤ Real.exp 1 ^ B.card := by
    refine (listAvg_pow_badSites_le hn n2 s hK1 B).trans ?_
    rw [Real.exp_one_pow]
    refine Real.exp_le_exp.2 ?_
    rw [← hC₃, div_le_iff₀ hN]
    have h1 := mul_le_mul_of_nonneg_left b3 b0
    have h2 : C₃ * (B.card : ℝ) ^ 2 = B.card * (C₃ * B.card) := by ring
    rw [h2]
    linarith only [h1]
  have hθτ : 0 ≤ θ ^ B.card * y.trace.re := mul_nonneg (pow_nonneg hθ0.le _) hτ0
  refine (mul_le_mul_of_nonneg_left hbad hθτ).trans ?_
  have h5 : θ ^ B.card * y.trace.re * Real.exp 1 ^ B.card = (θ * Real.exp 1) ^ B.card * y.trace.re := by
    rw [mul_pow]
    ring
  rw [h5]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hθ0.le (Real.exp_pos 1).le) hθκ _) hτ0

end StrongKDesign.MatchAdd

end
