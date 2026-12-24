import RqcLean.Channel.TwirlCommute
import StrongKDesign.Tools.SweepProductionJS
import StrongKDesign.Middle.LawCE
import StrongKDesign.Brickwork.Middle.Snake

/-!
# The gate twirls of an edge list as a sweep (inputs of Eisert Lemma 4.2)

Roadmap `Notes/plans/ROADMAP_no_hypotheses.md`, milestone P6; Eisert notes (`Notes/strong_designs_lattice_rewrite.pdf`)
Lemma 4.2. Notation of `StrongKDesign/Middle/LawCE.lean`: on the parallel register `PReg n q p p' × α` of the sector
`(p, p')` with reference `α`, `gateCE p p' α e` is the twirl over a Haar gate on the edge `e`, and
`chanList p p' α B` is the composition of the gate twirls along the edge list `B` (head first).

The abstract sweep bounds of `StrongKDesign/Tools/SweepProductionJS.lean` (Lemma 4.2 through the quantum
Jensen–Shannon divergence) are applied to the gate CEs `F_j = gateCE p p' α B[j]` (`gateSeq`); the result for a
`g`-sweep is `sum_qjs_gateSweep_le_vnEntropy` (`StrongKDesign/Middle/ArbRoute.lean`). This file proves the facts about
the gate CEs that enter:

* **Index constant `c = q^{4k}`** (`posSemidef_smul_gateCE_sub`): `X ≤ q^{4k} E_e X` for `X ⪰ 0`, when
  `p + p' ≤ k` and `q ≥ 1`. The representation `u ↦ R(G_u) ⊗ 1` of the gate factors linearly through the local
  mixed power `u ↦ u^{⊗p} ⊗ ū^{⊗p'}` on `(ℂ^q ⊗ ℂ^q)^{⊗(p+p')}` (`parRep_embedGate_kron_one_eq`), so its index
  constant `twirlDim` is at most `(q^{2(p+p')})² = q^{4(p+p')}` (`twirlDim_gateRep_le`, through
  `Rqc.twirlDim_le_of_lift`); this is the constant `(d^{p+p'})²` of `Rqc.cpLe_groupTwirl_mixedRep` at gate dimension
  `d = q²`, and does not grow with `n`.
* **Overlap `g`**: gates on edges that share no site commute (`embedGate_comm_of_not_touches`), hence so do their
  twirls (`gateCE_comm_of_not_touches`, through `Rqc.groupTwirl_comm_of_commute`). In a `g`-sweep (`IsGSweep g B`,
  `StrongKDesign/Hyp.lean`) each gate shares a site with at most `g` later and at most `g` earlier gates, which are
  the two one-sided overlap hypotheses of `sum_qjs_sweep_le_vnEntropy_of_overlap`.

## Main results

* **`posSemidef_smul_gateCE_sub`**: `X ≤ q^{4k} E_e X` for `X ⪰ 0`;
* `gateCE_comm_of_not_touches`: gate twirls on edges without a common site commute;
* `gateSeq` (the gate CEs of `B` as a sequence, the identity beyond `|B|`), `isCondExp_gateSeq`,
  `sweepState_gateSeq` (`sweepState (gateSeq B) ρ |B| = chanList B ρ`);
* `card_later_sweepNonComm_le`, `card_earlier_sweepNonComm_le`: the overlap bounds for a `g`-sweep;
* `gateCE_revEdge`, `gateCE_eq_of_edgeSym_eq`: the gate twirl does not depend on the orientation of the edge.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign StrongDesign.GridDBrick StrongDesign.GridD

variable {n q : ℕ}

/-! ## Gates on edges without a common site commute -/

section Commute

private theorem sb_if_pos {β : Sort*} {c : Prop} [Decidable c] (h : c) (a b : β) :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private theorem sb_if_neg {β : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : β) :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

theorem not_touches_comm {e f : Edge n} (h : ¬Touches e f) : ¬Touches f e := fun h' => h (by
  unfold Touches at h' ⊢
  rcases h' with h' | h' | h' | h'
  · exact Or.inl h'.symm
  · exact Or.inr (Or.inr (Or.inl h'.symm))
  · exact Or.inr (Or.inl h'.symm)
  · exact Or.inr (Or.inr (Or.inr h'.symm)))

/-- Entries of the product of two gates on edges without a common site. -/
theorem embedGate_mul_embedGate_apply_of_not_touches {e f : Edge n} (hT : ¬Touches e f)
    (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (x y : Reg n q) :
    (embedGate e A * embedGate f B) x y =
      if ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k then
        A (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) * B (x f.1.1, x f.1.2) (y f.1.1, y f.1.2) else 0 := by
  have h11 : e.1.1 ≠ f.1.1 := fun h => hT (Or.inl h)
  have h12 : e.1.1 ≠ f.1.2 := fun h => hT (Or.inr (Or.inl h))
  have h21 : e.1.2 ≠ f.1.1 := fun h => hT (Or.inr (Or.inr (Or.inl h)))
  have h22 : e.1.2 ≠ f.1.2 := fun h => hT (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Reg n q, ∀ k, z₀ k = if k = e.1.1 ∨ k = e.1.2 then y k else x k :=
    ⟨_, fun _ => rfl⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single z₀]
  · have hz1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = z₀ k := fun k a b => by
      rw [hz₀, sb_if_neg (by tauto)]
    have hze1 : z₀ e.1.1 = y e.1.1 := by rw [hz₀, sb_if_pos (Or.inl rfl)]
    have hze2 : z₀ e.1.2 = y e.1.2 := by rw [hz₀, sb_if_pos (Or.inr rfl)]
    have hzf1 : z₀ f.1.1 = x f.1.1 := by
      rw [hz₀, sb_if_neg (by rintro (h | h); exacts [h11 h.symm, h21 h.symm])]
    have hzf2 : z₀ f.1.2 = x f.1.2 := by
      rw [hz₀, sb_if_neg (by rintro (h | h); exacts [h12 h.symm, h22 h.symm])]
    have hiff : (∀ k, k ≠ f.1.1 → k ≠ f.1.2 → z₀ k = y k) ↔
        (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k) := by
      constructor
      · intro H k a b c d
        have := H k c d
        rwa [hz₀, sb_if_neg (by tauto)] at this
      · intro H k c d
        rw [hz₀]
        split_ifs with hk
        · rfl
        · exact H k (not_or.1 hk).1 (not_or.1 hk).2 c d
    simp only [embedGate, Matrix.of_apply]
    rw [sb_if_pos hz1, hze1, hze2, hzf1, hzf2]
    by_cases hC : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k
    · rw [sb_if_pos (hiff.2 hC), sb_if_pos hC]
    · rw [sb_if_neg (mt hiff.1 hC), sb_if_neg hC, mul_zero]
  · intro z _ hz
    simp only [embedGate, Matrix.of_apply]
    by_cases h1 : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = z k
    · by_cases h2 : ∀ k, k ≠ f.1.1 → k ≠ f.1.2 → z k = y k
      · exfalso
        refine hz (funext fun k => ?_)
        rw [hz₀]
        split_ifs with hk
        · rcases hk with rfl | rfl
          exacts [h2 _ h11 h12, h2 _ h21 h22]
        · exact (h1 k (not_or.1 hk).1 (not_or.1 hk).2).symm
      · rw [sb_if_neg h2, mul_zero]
    · rw [sb_if_neg h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Gates on edges without a common site commute.** -/
theorem embedGate_comm_of_not_touches {e f : Edge n} (hT : ¬Touches e f)
    (A B : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate e A * embedGate f B = embedGate f B * embedGate e A := by
  ext x y
  rw [embedGate_mul_embedGate_apply_of_not_touches hT, embedGate_mul_embedGate_apply_of_not_touches
    (not_touches_comm hT)]
  have hc : (∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k) ↔
      (∀ k, k ≠ f.1.1 → k ≠ f.1.2 → k ≠ e.1.1 → k ≠ e.1.2 → x k = y k) :=
    ⟨fun h k a b c d => h k c d a b, fun h k a b c d => h k c d a b⟩
  by_cases h : ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → k ≠ f.1.1 → k ≠ f.1.2 → x k = y k
  · rw [sb_if_pos h, sb_if_pos (hc.1 h), mul_comm]
  · rw [sb_if_neg h, sb_if_neg (mt hc.2 h)]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **Twirls over gates on edges without a common site commute.** -/
theorem gateCE_comm_of_not_touches {e f : Edge n} (hT : ¬Touches e f)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    gateCE p p' α e (gateCE p p' α f X) = gateCE p p' α f (gateCE p p' α e X) := by
  refine Rqc.groupTwirl_comm_of_commute _ _ (fun u v => ?_) X
  rw [coe_parRepA_comp_gateRep, coe_parRepA_comp_gateRep, ← parRep_kron_one_mul, ← parRep_kron_one_mul,
    embedGate_comm_of_not_touches hT]

end Commute

/-! ## The index constant of a gate twirl -/

section Index

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The local index set of a gate in the sector `(p, p')`: the values of the `p + p'` copies on the two sites of
the edge. -/
abbrev LocIdx (q p p' : ℕ) : Type := (Fin p → Fin q × Fin q) × (Fin p' → Fin q × Fin q)

/-- The local mixed power `u ↦ u^{⊗p} ⊗ ū^{⊗p'}` of a two-site gate. -/
def gateLocRep (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Matrix (LocIdx q p p') (LocIdx q p p') ℂ :=
  Matrix.of fun x y => (∏ i, u (x.1 i) (y.1 i)) * ∏ j, star (u (x.2 j) (y.2 j))

/-- The values of the copies of a parallel-register label on the two sites of `e`. -/
def locLabel (e : Edge n) (a : PReg n q p p' × α) : LocIdx q p p' :=
  (fun i => (a.1.1 i e.1.1, a.1.1 i e.1.2), fun j => (a.1.2 j e.1.1, a.1.2 j e.1.2))

/-- The labels `a, b` agree off the edge `e` (in every copy) and on the reference. -/
def OffAgree (e : Edge n) (a b : PReg n q p p' × α) : Prop :=
  (∀ i, ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.1 i k = b.1.1 i k) ∧
    (∀ j, ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → a.1.2 j k = b.1.2 j k) ∧ a.2 = b.2

instance (e : Edge n) (a b : PReg n q p p' × α) : Decidable (OffAgree p p' α e a b) := by
  unfold OffAgree; infer_instance

/-- The lift of a local operator on the two sites of `e` to the parallel register: `M ⊗ 1`. -/
def gateLift (e : Edge n) :
    Matrix (LocIdx q p p') (LocIdx q p p') ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ where
  toFun M := Matrix.of fun a b =>
    if OffAgree p p' α e a b then M (locLabel p p' α e a) (locLabel p p' α e b) else 0
  map_add' M N := by
    ext a b
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c M := by
    ext a b
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype α] in
/-- `R(G_u) ⊗ 1 = gateLift e (u^{⊗p} ⊗ ū^{⊗p'})`: the gate representation factors linearly through the local
mixed power. -/
theorem parRep_embedGate_kron_one_eq (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    parRep p p' (embedGate e u) ⊗ₖ (1 : Matrix α α ℂ) = gateLift p p' α e (gateLocRep p p' u) := by
  ext a b
  simp only [gateLift, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.kroneckerMap_apply, parRep,
    embedGate, gateLocRep, locLabel, Matrix.one_apply, apply_ite (star : ℂ → ℂ), star_zero, Finset.prod_ite_zero,
    Finset.mem_univ, true_implies, OffAgree, ite_and]
  split_ifs <;> simp

/-- **Index constant of a gate twirl**: `twirlDim ≤ q^{4(p+p')}`, independent of `n` (the constant
`(d^{p+p'})²` of `Rqc.cpLe_groupTwirl_mixedRep` at gate dimension `d = q²`). -/
theorem twirlDim_gateRep_le (e : Edge n) :
    Rqc.twirlDim ((parRepA (n := n) (q := q) p p' α).comp (gateRep e)) ≤ q ^ (4 * (p + p')) := by
  refine (Rqc.twirlDim_le_of_lift ((parRepA (n := n) (q := q) p p' α).comp (gateRep e)) (gateLift p p' α e)
    (fun u : UG (Fin q × Fin q) => gateLocRep p p' (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))
    (fun u => (coe_parRepA_comp_gateRep p p' α e u).trans
      (parRep_embedGate_kron_one_eq p p' α e _))).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- **`X ≤ q^{4k} E_e X`** for `X ⪰ 0`, when `p + p' ≤ k` and `q ≥ 1`. -/
theorem posSemidef_smul_gateCE_sub {k : ℕ} (hq : 1 ≤ q) (hk : p + p' ≤ k) (e : Edge n)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : X.PosSemidef) :
    (((q : ℝ) ^ (4 * k)) • gateCE p p' α e X - X).PosSemidef := by
  refine Rqc.posSemidef_smul_groupTwirl_sub_of_le _ _ ?_ hX
  have h1 : (Rqc.twirlDim ((parRepA (n := n) (q := q) p p' α).comp (gateRep e)) : ℝ) ≤
      ((q ^ (4 * (p + p')) : ℕ) : ℝ) := Nat.cast_le.2 (twirlDim_gateRep_le p p' α e)
  refine h1.trans ?_
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast hq) (by omega)

end Index

/-! ## The gate CEs of an edge list as a sweep -/

section Sweep

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- The gate CEs of the edge list `B` as a sequence: `F_j = E_{B_j}` for `j < |B|`, the identity beyond. -/
def gateSeq (B : List (Edge n)) (j : ℕ) :
    Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ →ₗ[ℂ] Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ :=
  if h : j < B.length then gateCE p p' α B[j] else LinearMap.id

theorem gateSeq_of_lt {B : List (Edge n)} {j : ℕ} (h : j < B.length) :
    gateSeq (q := q) p p' α B j = gateCE p p' α B[j] := by
  simp only [gateSeq, h, ↓reduceDIte]

theorem gateSeq_cons_succ (e : Edge n) (B : List (Edge n)) :
    (fun j => gateSeq (q := q) p p' α (e :: B) (j + 1)) = gateSeq p p' α B := by
  funext j
  by_cases h : j < B.length
  · rw [gateSeq_of_lt p p' α (by simp; omega), gateSeq_of_lt p p' α h, List.getElem_cons_succ]
  · have h' : ¬j + 1 < (e :: B).length := by simp only [List.length_cons]; omega
    simp only [gateSeq, h, h', ↓reduceDIte]

theorem gateSeq_cons_zero (e : Edge n) (B : List (Edge n)) :
    gateSeq (q := q) p p' α (e :: B) 0 = gateCE p p' α e := by
  rw [gateSeq_of_lt p p' α (by simp), List.getElem_cons_zero]

theorem isCondExp_gateSeq (B : List (Edge n)) (j : ℕ) : Rqc.IsCondExp (gateSeq (q := q) p p' α B j) := by
  unfold gateSeq
  split_ifs
  · exact isCondExp_gateCE p p' α _
  · exact Rqc.isCondExp_linearMap_id

omit [Fintype α] [DecidableEq α] in
/-- Shifting a sweep by one step. -/
theorem sweepState_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℕ → Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) (m : ℕ) :
    sweepState F ρ (m + 1) = sweepState (fun j => F (j + 1)) (F 0 ρ) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (F (m + 1)) ih

/-- The sweep of the gate CEs of `B` ends in `chanList B ρ`. -/
theorem sweepState_gateSeq (B : List (Edge n)) (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sweepState (gateSeq p p' α B) ρ B.length = chanList p p' α B ρ := by
  induction B generalizing ρ with
  | nil => rfl
  | cons e B ih =>
    rw [List.length_cons, sweepState_succ_eq, gateSeq_cons_succ, gateSeq_cons_zero, ih, chanList_cons]

/-- Gate CEs at positions whose edges share no site commute. -/
theorem gateSeq_comm {B : List (Edge n)} {i j : ℕ} (hi : i < B.length) (hj : j < B.length)
    (hT : ¬Touches B[i] B[j]) :
    gateSeq (q := q) p p' α B i ∘ₗ gateSeq p p' α B j = gateSeq p p' α B j ∘ₗ gateSeq p p' α B i := by
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gateSeq_of_lt p p' α hi, gateSeq_of_lt p p' α hj]
  exact gateCE_comm_of_not_touches p p' α hT X

theorem touches_of_mem_sweepNonComm {B : List (Edge n)} {i j : ℕ} (hi : i < B.length)
    (hj : j ∈ sweepNonComm (gateSeq (q := q) p p' α B) B.length i) :
    ∃ hj' : j < B.length, Touches B[i] B[j] := by
  rw [mem_sweepNonComm] at hj
  refine ⟨hj.1, ?_⟩
  by_contra hT
  exact hj.2 (gateSeq_comm p p' α hi hj.1 hT)

/-- In a `g`-sweep, each gate CE fails to commute with at most `g` later ones. -/
theorem card_later_sweepNonComm_le {g : ℕ} {B : List (Edge n)} (hB : IsGSweep g B) {i : ℕ} (hi : i < B.length) :
    ((sweepNonComm (gateSeq (q := q) p p' α B) B.length i).filter (i < ·)).card ≤ g := by
  have hsub : (sweepNonComm (gateSeq (q := q) p p' α B) B.length i).filter (i < ·) ⊆
      (Finset.univ.filter fun j : Fin B.length =>
        (⟨i, hi⟩ : Fin B.length) < j ∧ Touches (B.get ⟨i, hi⟩) (B.get j)).map Fin.valEmbedding := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjB, hT⟩ := touches_of_mem_sweepNonComm p p' α hi hj.1
    refine Finset.mem_map.2 ⟨⟨j, hjB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 hj.2, ?_⟩, rfl⟩
    simpa only [List.get_eq_getElem] using hT
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_map]
  exact (hB.2 ⟨i, hi⟩).1

/-- In a `g`-sweep, each gate CE fails to commute with at most `g` earlier ones. -/
theorem card_earlier_sweepNonComm_le {g : ℕ} {B : List (Edge n)} (hB : IsGSweep g B) {j : ℕ}
    (hj : j < B.length) :
    ((sweepNonComm (gateSeq (q := q) p p' α B) B.length j).filter (· < j)).card ≤ g := by
  have hsub : (sweepNonComm (gateSeq (q := q) p p' α B) B.length j).filter (· < j) ⊆
      (Finset.univ.filter fun i : Fin B.length =>
        i < (⟨j, hj⟩ : Fin B.length) ∧ Touches (B.get ⟨j, hj⟩) (B.get i)).map Fin.valEmbedding := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hiB, hT⟩ := touches_of_mem_sweepNonComm p p' α hj hi.1
    refine Finset.mem_map.2 ⟨⟨i, hiB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 hi.2, ?_⟩, rfl⟩
    simpa only [List.get_eq_getElem] using hT
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_map]
  exact (hB.2 ⟨j, hj⟩).2

end Sweep

/-! ## Orientation of an edge -/

section Snake

/-- The edge `e` with its two sites exchanged. -/
def revEdge (e : Edge n) : Edge n := ⟨(e.1.2, e.1.1), e.2.symm⟩

/-- A two-site gate with its two tensor factors exchanged: `u(a, b) ↦ u(a.swap, b.swap)`. -/
def swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  u.submatrix (Equiv.prodComm (Fin q) (Fin q)) (Equiv.prodComm (Fin q) (Fin q))

theorem swapGate_mem_unitaryGroup {u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hu : u ∈ unitaryGroup (Fin q × Fin q) ℂ) : swapGate u ∈ unitaryGroup (Fin q × Fin q) ℂ := by
  rw [Rqc.mem_unitaryGroup_iff_conjTranspose_mul, swapGate, conjTranspose_submatrix, submatrix_mul_equiv,
    Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hu, submatrix_one_equiv]

/-- The gate `u` on the reversed edge is the swapped gate on `e`. -/
theorem embedGate_revEdge (e : Edge n) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) :
    embedGate (revEdge e) u = embedGate e (swapGate u) := by
  ext x y
  simp only [embedGate, swapGate, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k a b => h1 k b a) h2
  · exact absurd (fun k a b => h2 k b a) h1
  · rfl

theorem swapGate_swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) : swapGate (swapGate u) = u := by
  ext a b
  simp only [swapGate, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_swap]

variable (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

/-- **The gate twirl does not depend on the orientation of the edge.** -/
theorem gateCE_revEdge (e : Edge n) : gateCE (q := q) p p' α (revEdge e) = gateCE p p' α e := by
  refine LinearMap.ext fun X => Rqc.groupTwirl_eq_of_range _ _ (fun u => ?_) (fun u => ?_) X
  · refine ⟨⟨swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), swapGate_mem_unitaryGroup u.2⟩, ?_⟩
    show parRep p p' (embedGate (revEdge e) (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ
        (1 : Matrix α α ℂ) =
      parRep p p' (embedGate e (swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))) ⊗ₖ (1 : Matrix α α ℂ)
    rw [embedGate_revEdge]
  · refine ⟨⟨swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ), swapGate_mem_unitaryGroup u.2⟩, ?_⟩
    show parRep p p' (embedGate e (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) ⊗ₖ (1 : Matrix α α ℂ) =
      parRep p p' (embedGate (revEdge e) (swapGate (u : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ))) ⊗ₖ
        (1 : Matrix α α ℂ)
    rw [embedGate_revEdge, swapGate_swapGate]

/-- Edges with the same pair of sites have the same gate twirl. -/
theorem gateCE_eq_of_edgeSym_eq {e f : Edge n} (h : edgeSym e = edgeSym f) :
    gateCE (q := q) p p' α e = gateCE p p' α f := by
  unfold edgeSym at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show e = f from Subtype.ext (Prod.ext h1 h2)]
  · rw [show e = revEdge f from Subtype.ext (Prod.ext h1 h2), gateCE_revEdge]

end Snake

end StrongKDesign

end
