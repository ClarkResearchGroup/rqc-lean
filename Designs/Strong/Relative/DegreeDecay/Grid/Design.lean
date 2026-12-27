import Designs.Graphs.Brickwork
import Designs.KCopies.HilbertSchmidt.Sweep
import Designs.Strong.Additive.HigherMoments.Sweeps.BrickworkPeriods
import Designs.Strong.Relative.DegreeDecay.Grid.Period
import Designs.Strong.Relative.DegreeDecay.Theorem19

/-!
# Brickwork of qubits in `D` dimensions: strong relative error in depth of order `n k / log k`

* `foldl_period`: the average over one period of the brickwork is `axisSeq`, if the two layers of every direction follow
  each other;
* `hsN_foldl_le_sweepRate`: one period decreases the norm of traceless operators by a factor that depends only on `q` and `D`;
* `exists_strongRelGrid_of_degreeDecay`: if two brickwork layers of a chain have norm at most `C (1 + j)^(-c)` on traceless
  operators on `j` copies (`BrickworkDegreeDecay q C c`), then brickwork on a grid with `n = L^D` sites and side
  `L ≥ K (1 + log k)` is a strong `k`-design with relative error `ε` after `K (n k / log (1 + k) + log (1/ε))` periods;
* **`strongRelGridQubits : StrongRelGridQubits`**: the case of qubits, where `Theorem19` gives the hypothesis.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace StrongKDesign

namespace GridDecay

open StrongDesign StrongDesign.GridDBrick
open ApproxDesign (IsStrongRelativeDesign circuitLaw)
open Rqc (tpowι tpowRepι groupTwirl vecE norm_vecE_le_iff)
open Rqc.Weingarten (IsTraceless)
open PathGap (Op siteL siteR)

/-! ## The layers of the brickwork -/

section Layers

variable {L D : ℕ}

/-- A gate of the brickwork is a gate of a line. `a m` is the direction in the grid that has the number `m` in `E`. -/
theorem lineGate_eq_brickGate {E : Fin (L ^ D) ≃ (Fin D → Fin L)} {a : Fin D → Fin D}
    (hE : ∀ x m, E x m = finFunctionFinEquiv.symm x (a m)) (ha : Function.Injective a) (m : Fin D) {x y : Fin (L ^ D)}
    (hxy : ∀ k, k ≠ m → E x k = E y k) (h : y.1 / L ^ (a m).1 % L + 1 < L) (i : Fin (L - 1))
    (hi : i.1 = y.1 / L ^ (a m).1 % L) : lineGate E m x i = brickGate L D (a m) y h := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change lineEmb E m x (siteL i) = y
    refine E.injective (funext fun k => ?_)
    by_cases hk : k = m
    · rw [hk, lineEmb_self, hE]
      refine Fin.ext ?_
      rw [finFunctionFinEquiv_symm_apply_val]
      exact hi
    · rw [lineEmb_of_ne _ hk, hxy k hk]
  · change lineEmb E m x (siteR i) = (brickGate L D (a m) y h).1.2
    refine E.injective (funext fun k => ?_)
    rw [hE (brickGate L D (a m) y h).1.2 k, symm_brickGate_snd]
    by_cases hk : k = m
    · rw [hk, lineEmb_self, Function.update_self]
      exact Fin.ext (congrArg (· + 1) hi)
    · rw [lineEmb_of_ne _ hk, Function.update_of_ne (ha.ne hk), hxy k hk, hE]

/-- A layer of the brickwork consists of the gates of one parity on all lines in one direction. -/
theorem mem_brickLayer_iff {E : Fin (L ^ D) ≃ (Fin D → Fin L)} {a : Fin D → Fin D}
    (hE : ∀ x m, E x m = finFunctionFinEquiv.symm x (a m)) (ha : Function.Injective a) (m : Fin D) (p : Fin 2)
    (e : Edge (L ^ D)) : e ∈ brickLayer L D (a m) p ↔ ∃ x ∈ lineReps E m, e ∈ lineGates E m x p.1 := by
  constructor
  · intro he
    obtain ⟨y, h, hp, rfl⟩ := mem_brickLayer he
    have hL : 0 < L := by omega
    refine ⟨lineEmb E m y ⟨0, hL⟩, mem_lineReps.2 (by rw [lineEmb_self]), List.mem_map.2
      ⟨⟨y.1 / L ^ (a m).1 % L, by omega⟩, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true hp⟩, ?_⟩⟩
    exact lineGate_eq_brickGate hE ha m (fun k hk => lineEmb_of_ne _ hk) h _ rfl
  · rintro ⟨x, -, he⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi' : i.1 % 2 = p.1 := of_decide_eq_true (List.mem_filter.1 hi).2
    obtain ⟨y, hy⟩ : ∃ y, y = lineEmb E m x (siteL i) := ⟨_, rfl⟩
    have hd : i.1 = y.1 / L ^ (a m).1 % L := by
      rw [← finFunctionFinEquiv_symm_apply_val, ← hE, hy, lineEmb_self]
      rfl
    have h : y.1 / L ^ (a m).1 % L + 1 < L := by
      have := i.2
      omega
    rw [lineGate_eq_brickGate hE ha m (fun k hk => by rw [hy, lineEmb_of_ne _ hk]) h i hd]
    exact brickGate_mem (hd ▸ hi') h

theorem not_touches_of_gateDisjoint {n : ℕ} {e f : Edge n} (h : GateDisjoint e f) : ¬ Touches e f := by
  rintro (h' | h' | h' | h')
  · exact h.1 h'
  · exact h.2.1 h'
  · exact h.2.2.1 h'
  · exact h.2.2.2 h'

/-- The two layers `2 m` and `2 m + 1` of an order of the layers that treats one direction after the other. -/
theorem order_pairs {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ) (hpair : ∀ t, (σ (2 * t)).1 = (σ (2 * t + 1)).1) :
    Function.Injective (fun m : Fin D => (σ (2 * m.1)).1) ∧
      ∀ m : Fin D, (σ (2 * m.1 + 1)).2.1 = ((σ (2 * m.1)).2.1 + 1) % 2 := by
  have hinj : Function.Injective fun i : Fin (2 * D) => σ i.1 := by
    have hsurj : Function.Surjective fun i : Fin (2 * D) => σ i.1 := fun b => by
      obtain ⟨t, ht, hb⟩ := hσ.2 b
      exact ⟨⟨t, ht⟩, hb⟩
    refine ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, ?_⟩).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
  constructor
  · refine Finite.injective_iff_surjective.2 fun d => ?_
    obtain ⟨t, ht, hd⟩ := hσ.2 (d, 0)
    refine ⟨⟨t / 2, by omega⟩, ?_⟩
    change (σ (2 * (t / 2))).1 = d
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [show 2 * (t / 2) = t by omega, hd]
    · rw [hpair, show 2 * (t / 2) + 1 = t by omega, hd]
  · intro m
    have hm := m.2
    have hne : (σ (2 * m.1)).2.1 ≠ (σ (2 * m.1 + 1)).2.1 := fun h => by
      have h1 := hinj (a₁ := ⟨2 * m.1, by omega⟩) (a₂ := ⟨2 * m.1 + 1, by omega⟩) (Prod.ext (hpair m.1) (Fin.ext h))
      have h2 : 2 * m.1 = 2 * m.1 + 1 := congrArg Fin.val h1
      omega
    have h1 := (σ (2 * m.1)).2.2
    have h2 := (σ (2 * m.1 + 1)).2.2
    omega

variable {q t : ℕ}

/-- **One period of the brickwork** acts on the operators on `t` copies as `axisSeq`: two layers in each direction. -/
theorem foldl_period {σ : ℕ → Fin D × Fin 2} (hσ : IsBrickOrder D σ)
    (hpair : ∀ t, (σ (2 * t)).1 = (σ (2 * t + 1)).1) :
    ∃ (E : Fin (L ^ D) ≃ (Fin D → Fin L)) (c : ℕ → ℕ), ∀ X : Op (L ^ D) q t,
      (period L D σ 0).foldl (fun Y e => edgeTwirlR q t e Y) X = axisSeq E q t c X D := by
  obtain ⟨hinj, hpar⟩ := order_pairs hσ hpair
  let ax : Fin D ≃ Fin D := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  let E : Fin (L ^ D) ≃ (Fin D → Fin L) := finFunctionFinEquiv.symm.trans (Equiv.arrowCongr ax.symm (Equiv.refl _))
  have hE : ∀ x m, E x m = finFunctionFinEquiv.symm x ((fun m : Fin D => (σ (2 * m.1)).1) m) := fun _ _ => rfl
  let c : ℕ → ℕ := fun m => (σ (2 * m)).2.1
  refine ⟨E, c, fun X => ?_⟩
  have hdis : ∀ i p, (brickLayer L D i p).Pairwise fun e f => ¬ Touches e f := fun i p =>
    (brickLayer_pairwise i p).imp not_touches_of_gateDisjoint
  have h : ∀ M, M ≤ D → ((List.range (2 * M)).flatMap fun s => brickLayer L D (σ s).1 (σ s).2).foldl
      (fun Y e => edgeTwirlR q t e Y) X = axisSeq E q t c X M := by
    intro M
    induction M with
    | zero => exact fun _ => rfl
    | succ M ih =>
      intro hM
      have hr : (List.range (2 * (M + 1))).flatMap (fun s => brickLayer L D (σ s).1 (σ s).2) =
          (List.range (2 * M)).flatMap (fun s => brickLayer L D (σ s).1 (σ s).2) ++
            brickLayer L D (σ (2 * M)).1 (σ (2 * M)).2 ++ brickLayer L D (σ (2 * M + 1)).1 (σ (2 * M + 1)).2 := by
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, List.range_succ, List.range_succ, List.flatMap_append,
          List.flatMap_append, List.flatMap_singleton, List.flatMap_singleton]
      rw [hr, List.foldl_append, List.foldl_append, ih (by omega), axisSeq_succ c X ⟨M, hM⟩]
      refine foldl_layers_eq_axisA (E := E) (m := ⟨M, hM⟩) (c := c M) (fun e => ?_) (fun e => ?_) (hdis _ _) (hdis _ _) _
      · rw [show c M % 2 = (σ (2 * M)).2.1 from Nat.mod_eq_of_lt (σ (2 * M)).2.2]
        exact mem_brickLayer_iff hE hinj ⟨M, hM⟩ (σ (2 * M)).2 e
      · rw [show (c M + 1) % 2 = (σ (2 * M + 1)).2.1 from (hpar ⟨M, hM⟩).symm, ← hpair M]
        exact mem_brickLayer_iff hE hinj ⟨M, hM⟩ (σ (2 * M + 1)).2 e
  have h0 : period L D σ 0 = (List.range (2 * D)).flatMap fun s => brickLayer L D (σ s).1 (σ s).2 := by
    rw [period, Nat.mul_zero, ← List.range_eq_range']
  rw [h0]
  exact h D le_rfl

end Layers

/-! ## The decrease of the norm in one period, uniformly in the number of copies -/

section Gap

variable {n q t : ℕ}

/-- The register of `t` forward and no conjugate copies, without a reference. -/
def fwdEquiv (n q t : ℕ) : PReg n q t 0 × Unit ≃ (Fin t → Reg n q) where
  toFun z := z.1.1
  invFun f := ((f, Fin.elim0), ())
  left_inv _ := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
  right_inv _ := rfl

/-- Operators on `t` copies as operators on the register of `t` forward copies. -/
def fwdMap (n q t : ℕ) : Op n q t →ₗ[ℂ] Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ where
  toFun X := X.submatrix (fwdEquiv n q t) (fwdEquiv n q t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hsN_fwdMap (X : Op n q t) : hsN (fwdMap n q t X) = hsN X := by
  rw [hsN_eq_sum, hsN_eq_sum]
  exact Fintype.sum_equiv (fwdEquiv n q t) _ _ fun i => Fintype.sum_equiv (fwdEquiv n q t) _ _ fun j => rfl

theorem coe_parRepA_eq (U : UG (Reg n q)) :
    (parRepA t 0 Unit U : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) =
      fwdMap n q t (tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ)) := by
  ext ⟨⟨a, b⟩, u⟩ ⟨⟨a', b'⟩, u'⟩
  change (∏ i, (U : Matrix (Reg n q) (Reg n q) ℂ) (a i) (a' i)) *
      (∏ j : Fin 0, star ((U : Matrix (Reg n q) (Reg n q) ℂ) (b j) (b' j))) * (1 : Matrix Unit Unit ℂ) u u' =
    ∏ i, (U : Matrix (Reg n q) (Reg n q) ℂ) (a i) (a' i)
  rw [Fin.prod_univ_zero, mul_one, Subsingleton.elim u u', Matrix.one_apply_eq, mul_one]

theorem fwdMap_conj (U : UG (Reg n q)) (X : Op n q t) :
    fwdMap n q t (tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ) * X * (tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ) =
      (parRepA t 0 Unit U : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ) * fwdMap n q t X *
        (parRepA t 0 Unit U : Matrix (PReg n q t 0 × Unit) (PReg n q t 0 × Unit) ℂ)ᴴ := by
  rw [coe_parRepA_eq]
  change (tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ) * X * (tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ))ᴴ).submatrix
      (fwdEquiv n q t) (fwdEquiv n q t) =
    (tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ)).submatrix (fwdEquiv n q t) (fwdEquiv n q t) *
      X.submatrix (fwdEquiv n q t) (fwdEquiv n q t) *
      ((tpowι t (U : Matrix (Reg n q) (Reg n q) ℂ)).submatrix (fwdEquiv n q t) (fwdEquiv n q t))ᴴ
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

theorem fwdMap_foldl (l : List (Edge n)) (X : Op n q t) :
    fwdMap n q t (l.foldl (fun Y e => edgeTwirlR q t e Y) X) = chanList t 0 Unit l (fwdMap n q t X) := by
  induction l generalizing X with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih, chanList_cons]
    congr 1
    exact Rqc.map_groupTwirl (haar (Fin q × Fin q)) (π := (tpowRepι t (Reg n q)).comp (gateRep e))
      (σ := (parRepA t 0 Unit).comp (gateRep e)) (fwdMap n q t) (fun u Y => fwdMap_conj (gateRep e u) Y) X

/-- **A sweep decreases the norm of traceless operators** on `t ≥ 1` copies by a factor that does not depend on `t`. -/
theorem hsN_foldl_le_sweepRate (hq : 2 ≤ q) (hn : 2 ≤ n) (ht : 1 ≤ t) {g : ℕ} (hg : 1 ≤ g) {l : List (Edge n)}
    (hl : IsGSweep g l) {X : Op n q t} (hX : IsTraceless X) :
    hsN (l.foldl (fun Y e => edgeTwirlR q t e Y) X) ≤
      sweepRate g (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) * hsN X := by
  have h0 : haarCE t 0 Unit (fwdMap n q t X) = 0 := by
    have h1 : fwdMap n q t (groupTwirl (haar (Reg n q)) (tpowRepι t (Reg n q)) X) =
        haarCE t 0 Unit (fwdMap n q t X) :=
      Rqc.map_groupTwirl (haar (Reg n q)) (π := tpowRepι t (Reg n q)) (σ := parRepA t 0 Unit) (fwdMap n q t)
        (fun u Y => fwdMap_conj u Y) X
    have h2 : groupTwirl (haar (Reg n q)) (tpowRepι t (Reg n q)) X = 0 := hX.groupTwirl_haar_eq_zero ht
    rw [← h1, h2, map_zero]
  have h := hsN_chanList_le_of_haarCE_eq_zero t 0 Unit (pathGapGe_value_pos hq) (pathGapGe_value hq t) ht le_rfl hg hn
    hl h0
  rwa [← fwdMap_foldl, hsN_fwdMap, hsN_fwdMap] at h

end Gap

/-! ## Many periods -/

theorem hsN_foldl_replicate_le {n q j : ℕ} {β : ℝ} {l : List (Edge n)}
    (h : ∀ X : Op n q j, IsTraceless X → hsN (l.foldl (fun Y e => edgeTwirlR q j e Y) X) ≤ β ^ 2 * hsN X) (s : ℕ)
    {X : Op n q j} (hX : IsTraceless X) :
    hsN ((List.replicate s l).flatten.foldl (fun Y e => edgeTwirlR q j e Y) X) ≤ (β ^ s) ^ 2 * hsN X := by
  induction s generalizing X with
  | zero =>
    rw [pow_zero, one_pow, one_mul]
    exact le_rfl
  | succ s ih =>
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append]
    refine (ih (isTraceless_foldl l hX)).trans ((mul_le_mul_of_nonneg_left (h X hX) (sq_nonneg _)).trans
      (le_of_eq ?_))
    ring

/-- **Strong relative-error designs from brickwork on a grid and the decay with the number of copies.** -/
theorem exists_strongRelGrid_of_degreeDecay {q : ℕ} {C a : ℝ} (hq : 2 ≤ q) (hC : 1 ≤ C) (ha : 0 < a)
    (hdec : BrickworkDegreeDecay q C a) {D : ℕ} (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L k s : ℕ) (ε : ℝ) (σ : ℕ → Fin D × Fin 2), 2 ≤ L → 1 ≤ k → K * (1 + Real.log k) ≤ L →
      0 < ε → ε ≤ 1 → IsBrickOrder D σ → (∀ t, (σ (2 * t)).1 = (σ (2 * t + 1)).1) →
      K * (((L ^ D : ℕ) : ℝ) * k / Real.log (1 + k) + Real.log (1 / ε)) ≤ s →
      IsStrongRelativeDesign (circuitLaw q (brickwork L D (2 * D * s) σ).get) k ε := by
  obtain ⟨K₁, C', c', hK₁, hC', hc', hbound⟩ := exists_axisSeq_bound hq hC ha hdec hD
  -- the factor `exp (-g)` of one period that does not depend on the number of copies
  have hΔ := pathGapGe_value_pos hq
  have hgs : 1 ≤ 4 * D - 2 := by omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = sweepRate (4 * D - 2) (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) := ⟨_, rfl⟩
  have hgs' : (0 : ℝ) < ((4 * D - 2 : ℕ) : ℝ) := by exact_mod_cast hgs
  have hx : 0 < (((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 + 1)) ^ 2 / (2 * ((4 * D - 2 : ℕ) : ℝ) ^ 2) :=
    div_pos (pow_pos hΔ 2) (mul_pos two_pos (pow_pos hgs' 2))
  have hρ0 : 0 < ρ := by
    rw [hρ, sweepRate]
    exact one_div_pos.2 (by linarith only [hx])
  have hρ1 : ρ < 1 := by
    rw [hρ, sweepRate, div_lt_one (by linarith only [hx])]
    linarith only [hx]
  obtain ⟨g, hgdef⟩ : ∃ g, g = -Real.log (Real.sqrt ρ) := ⟨_, rfl⟩
  have hsq0 : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ0
  have hg : 0 < g := by
    rw [hgdef, neg_pos]
    exact Real.log_neg hsq0 ((Real.sqrt_lt' one_pos).2 (by rwa [one_pow]))
  have hexp : Real.exp (-g) = Real.sqrt ρ := by rw [hgdef, neg_neg, Real.exp_log hsq0]
  have hr : 0 < decayRate g C' c' := decayRate_pos hg hC' hc'
  have hQ : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have hK₂ : 0 < 5 * Real.log q / decayRate g C' c' := div_pos (mul_pos (by norm_num) hQ) hr
  have hK₃ : 0 < 1 / g := one_div_pos.2 hg
  refine ⟨K₁ + 5 * Real.log q / decayRate g C' c' + 1 / g, by linarith only [hK₁, hK₂, hK₃],
    fun L k s ε σ hL hk hLk hε hε1 hσ hpair hs => ?_⟩
  have hn : 2 ≤ L ^ D := hL.trans (Nat.le_self_pow (by omega) L)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hlog : 0 < Real.log (1 + k) := Real.log_pos (by linarith only [hk0])
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).2 hε1)
  have hLk' : K₁ * (1 + Real.log k) ≤ L := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [hlogk])) hLk
    linarith only [hK₂, hK₃]
  have hs' : 5 * (((L ^ D : ℕ) : ℝ) * k * Real.log q) / (decayRate g C' c' * Real.log (1 + k)) +
      Real.log (1 / ε) / g ≤ s := by
    refine le_trans ?_ hs
    obtain ⟨u, hu⟩ : ∃ u, u = ((L ^ D : ℕ) : ℝ) * k / Real.log (1 + k) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu ▸ div_nonneg (mul_nonneg (Nat.cast_nonneg _) hk0.le) hlog.le
    have e1 : 5 * (((L ^ D : ℕ) : ℝ) * k * Real.log q) / (decayRate g C' c' * Real.log (1 + k)) =
        5 * Real.log q / decayRate g C' c' * u := by
      rw [hu, div_mul_div_comm]
      ring
    rw [e1, ← hu, div_eq_mul_one_div (Real.log (1 / ε)) g]
    have h1 := mul_nonneg hK₁.le (add_nonneg hu0 hlogε)
    have h2 := mul_nonneg hK₂.le hlogε
    have h3 := mul_nonneg hK₃.le hu0
    linarith only [h1, h2, h3]
  -- the norm of one period
  let β : ℕ → ℝ := fun j => min (Real.exp (-g)) (C' * (1 + (j : ℝ)) ^ (-c'))
  have hβ0 : ∀ j, 0 ≤ β j := fun j =>
    le_min (Real.exp_pos _).le (mul_nonneg (by linarith only [hC']) (Real.rpow_nonneg (by positivity) _))
  have hβ : ∀ j, 1 ≤ j → j ≤ k → ∀ X : Op (L ^ D) q j, IsTraceless X →
      hsN ((period L D σ 0).foldl (fun Y e => edgeTwirlR q j e Y) X) ≤ β j ^ 2 * hsN X := by
    intro j hj hjk X hX
    rcases min_choice (Real.exp (-g)) (C' * (1 + (j : ℝ)) ^ (-c')) with h1 | h1
    · have h2 := hsN_foldl_le_sweepRate hq hn hj hgs (period_isGSweep hL hσ 0) hX
      change _ ≤ (min _ _) ^ 2 * _
      rw [h1, hexp, Real.sq_sqrt hρ0.le, hρ]
      exact h2
    · obtain ⟨E, c, hEc⟩ := foldl_period (L := L) (q := q) (t := j) hσ hpair
      have h2 := hbound L k j hL hj hjk hLk' E c X hX
      change _ ≤ (min _ _) ^ 2 * _
      rw [h1, hEc]
      exact (norm_vecE_le_iff (mul_nonneg (by linarith only [hC']) (Real.rpow_nonneg (by positivity) _)) _ _).1 h2
  refine isStrongRelativeDesign_of_isTraceless_bound (c := fun j => β j ^ s) (by omega)
    (fun j _ _ => pow_nonneg (hβ0 j) s) (fun j hj hjk X hX => ?_) ?_
  · rw [groupTwirl_circuitLaw, brickwork_eq_replicate hσ]
    exact hsN_foldl_replicate_le (hβ j hj hjk) s hX
  · calc ∑ j ∈ Finset.Icc 1 k, (q : ℝ) ^ (4 * L ^ D * j) * β j ^ s
        ≤ ∑ j ∈ Finset.Icc 1 k, ε * (1 / 2) ^ j := Finset.sum_le_sum fun j hj => by
          obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
          exact pow_mul_pow_le_of_log_le hq (by omega) (Nat.cast_nonneg j) hlog
            (mul_log_one_add_le (by exact_mod_cast hj1) (by exact_mod_cast hjk)) hg hC' hc' hε hε1 (hβ0 j)
            (min_le_left _ _) (min_le_right _ _) hs'
      _ = ε * (1 - (1 / 2) ^ k) := by rw [← Finset.mul_sum, sum_Icc_half_pow]
      _ ≤ ε := mul_le_of_le_one_right hε.le (sub_le_self _ (by positivity))

end GridDecay

/-- **Strong relative-error `k`-designs from qubit brickwork on grids** in depth of order `n k / log (1 + k) + log (1/ε)`,
for `n = L^D` sites and `L` at least a multiple of `1 + log k`. -/
theorem strongRelGridQubits : StrongRelGridQubits := by
  intro D hD
  obtain ⟨C, a, hC, ha, hdec⟩ := theorem19
  exact GridDecay.exists_strongRelGrid_of_degreeDecay le_rfl hC ha hdec hD

end StrongKDesign

end
