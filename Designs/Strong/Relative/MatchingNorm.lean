import Designs.Strong.Additive.HigherMoments.Matchings.SmallSystems
import Designs.KCopies.Step2GatesToRegion.PathBlockRegister
import Designs.KCopies.Step2GatesToRegion.PathGapValue
import Designs.Strong.Additive.HigherMoments.Sweeps.SmallSystems

/-!
# The norm of a random matching layer

One layer of a uniformly random maximum matching with independent Haar gates brings the averaged operator closer to the
global twirl by at least the factor `(q + 1)² / (2 (q² + 1))` in Hilbert–Schmidt norm. This holds for `q ≥ 2`, `n ≥ 2`,
every sector `(p, p')` and every reference `α`.

## Proof

Fix an order `τ` of the sites. The edges `(τ i, τ (i + 1))` with `i` even and those with `i` odd are two layers of
disjoint gates, with twirls `A` and `B`. By `brickworkBound_two_overlap`
(`Designs/KCopies/Step2GatesToRegion/PathGapValue.lean`), `‖A B − E‖ ≤ 2 overlap(q) = 2 q / (q² + 1)`, where `E` is the
global twirl. If `E X = 0`, this gives `‖A X‖² + ‖B X‖² ≤ (1 + 2 overlap(q)) ‖X‖²`. The gates of `A` belong to the
matching of `τ`, and those of `B` to the matching of `τ` composed with the cyclic shift of the positions. More gates
only decrease the norm. The average over `τ` of `‖P_τ X‖²`, with `P_τ` the twirl of the matching of `τ`, is therefore at
most `(1 + 2 overlap(q)) / 2 · ‖X‖²`, and `(1 + 2 overlap(q)) / 2 = (q + 1)² / (2 (q² + 1))`.

## Main results

* `hsN_parityLayers_le`: `‖A X‖² + ‖B X‖² ≤ (1 + 2 overlap(q)) ‖X‖²` if `E X = 0`;
* `sum_hsN_matchLayer_le`: `Σ_σ ‖P_σ X‖² ≤ (q + 1)² / (2 (q² + 1)) Σ_σ ‖X‖²` if `E X = 0`;
* **`matchLayer_norm`**: `‖E_σ P_σ X − E X‖ ≤ (q + 1)² / (2 (q² + 1)) ‖X − E X‖`;
* **`hsN_matchOut_sub_haarCE_le_rate`**: `T` independent layers contract by the `T`-th power of this factor.
-/

open Finset Matrix

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## The rate -/

/-- `(q + 1)² / (2 (q² + 1)) = (1 + 2 overlap(q)) / 2`. -/
theorem layerRate_eq (q : ℕ) :
    ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) = (1 + 2 * PathGap.overlap q) / 2 := by
  have h : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  have e : PathGap.overlap q * ((q : ℝ) ^ 2 + 1) = q := by
    unfold PathGap.overlap
    exact div_mul_cancel₀ _ h.ne'
  rw [div_eq_div_iff (mul_pos two_pos h).ne' two_ne_zero]
  linear_combination (-4 : ℝ) * e

/-! ## Two general facts about the Hilbert–Schmidt norm -/

/-- Let `S w` be linear maps that preserve the summed Hilbert–Schmidt pairing. If `‖S w Y‖² ≤ C ‖S w X‖²` for every `w`,
then `‖Y‖² ≤ C ‖X‖²`. -/
theorem hsN_le_of_slices {ι κ W : Type*} [Fintype ι] [Fintype κ] [Fintype W]
    (S : W → Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hS : ∀ X Y : Matrix ι ι ℂ, ∑ w, ((S w X)ᴴ * S w Y).trace = (Xᴴ * Y).trace) {C : ℝ} (X Y : Matrix ι ι ℂ)
    (h : ∀ w, hsN (S w Y) ≤ C * hsN (S w X)) : hsN Y ≤ C * hsN X := by
  have hre : ∀ Z : Matrix ι ι ℂ, hsN Z = ∑ w, hsN (S w Z) := fun Z => by
    show (Zᴴ * Z).trace.re = ∑ w, ((S w Z)ᴴ * S w Z).trace.re
    rw [← hS Z Z, Complex.re_sum]
  rw [hre X, hre Y, mul_sum]
  exact sum_le_sum fun w _ => h w

/-- Let `a` and `b` be the images of `Z` under two orthogonal projections, so that `⟨Z, a⟩ = ‖a‖²` and `⟨Z, b⟩ = ‖b‖²`.
If `re ⟨a, b⟩ ≤ c ‖a‖ ‖b‖`, then `‖a‖² + ‖b‖² ≤ (1 + c) ‖Z‖²`. -/
theorem hsN_add_hsN_le {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (Z a b : Matrix ι ι ℂ)
    (ha : (Zᴴ * a).trace.re = hsN a) (hb : (Zᴴ * b).trace.re = hsN b)
    (hab : (aᴴ * b).trace.re ≤ c * (hsNorm a * hsNorm b)) : hsN a + hsN b ≤ (1 + c) * hsN Z := by
  classical
  have hc1 : 0 < 1 + c := by linarith only [hc]
  have h3 := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (hsNorm a) (hsNorm b)) hc
  rw [hsNorm_sq, hsNorm_sq] at h3
  have h4 : hsN (a + b) ≤ (1 + c) * (hsN a + hsN b) := by
    rw [hsN_add]
    linarith only [h3, hab]
  have h5 : (Zᴴ * (a + b)).trace.re = hsN a + hsN b := by
    rw [Matrix.mul_add, trace_add, Complex.add_re, ha, hb]
  have h6 := two_mul_re_trace_le (inv_pos.2 hc1) Z (a + b)
  rw [h5, inv_inv] at h6
  have h7 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hc1.le)
  rw [inv_mul_cancel_left₀ hc1.ne'] at h7
  linarith only [h6, h7]

/-! ## Lists of disjoint gates -/

section Lists

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A list of disjoint gates absorbs the twirl of each of its gates. -/
theorem chanList_gateCE_of_mem {l : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f) {e : Edge n}
    (he : e ∈ l) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (gateCE p p' α e X) = chanList p p' α l X := by
  induction l generalizing X with
  | nil => exact absurd he List.not_mem_nil
  | cons f l ih =>
    rw [List.pairwise_cons] at hl
    rw [chanList_cons, chanList_cons]
    rcases List.mem_cons.1 he with h | h
    · rw [h, (isCondExp_gateCE (q := q) p p' α f).idem]
    · rw [gateCE_comm p p' α (hl.1 e h), ih hl.2 h]

/-- A list of disjoint gates absorbs every list of gates taken from it. -/
theorem chanList_chanList_of_subset {l l' : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f)
    (hsub : ∀ e ∈ l', e ∈ l) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    chanList p p' α l (chanList p p' α l' X) = chanList p p' α l X := by
  induction l' generalizing X with
  | nil => rfl
  | cons e l' ih =>
    rw [chanList_cons, ih fun f hf => hsub f (List.mem_cons_of_mem e hf),
      chanList_gateCE_of_mem hl (hsub e List.mem_cons_self)]

/-- **More gates decrease the norm**: if every gate of `l'` belongs to the list `l` of disjoint gates, then
`‖P_l X‖² ≤ ‖P_{l'} X‖²`. -/
theorem hsN_chanList_le_of_subset {l l' : List (Edge n)} (hl : l.Pairwise fun e f => ¬ Touches e f)
    (hsub : ∀ e ∈ l', e ∈ l) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α l X) ≤ hsN (chanList p p' α l' X) := by
  rw [← chanList_chanList_of_subset hl hsub X]
  exact hsN_chanList_le_hsN α l _

/-- **Two lists of disjoint gates.** If `‖A B − E‖ ≤ c` for the twirls `A` and `B` of the two lists and the global twirl
`E`, and `E X = 0`, then `‖A X‖² + ‖B X‖² ≤ (1 + c) ‖X‖²`. -/
theorem hsN_two_lists_le {l₀ l₁ : List (Edge n)} (h₀ : l₀.Pairwise fun e f => ¬ Touches e f)
    (h₁ : l₁.Pairwise fun e f => ¬ Touches e f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ Z : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (chanList p p' α l₀ (chanList p p' α l₁ Z) - haarCE p p' α Z) ≤ c ^ 2 * hsN Z)
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    hsN (chanList p p' α l₀ X) + hsN (chanList p p' α l₁ X) ≤ (1 + c) * hsN X := by
  have hY : haarCE p p' α (chanList p p' α l₁ X) = 0 := by rw [haarCE_chanList, hX]
  have hidem : chanList p p' α l₁ (chanList p p' α l₁ X) = chanList p p' α l₁ X :=
    chanList_chanList_of_subset h₁ (fun _ he => he) X
  have h1 := hb (chanList p p' α l₁ X)
  rw [hidem, hY, sub_zero] at h1
  have h2 : hsNorm (chanList p p' α l₀ (chanList p p' α l₁ X)) ≤ c * hsNorm (chanList p p' α l₁ X) := by
    refine (pow_le_pow_iff_left₀ (hsNorm_nonneg _) (mul_nonneg hc (hsNorm_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, hsNorm_sq, hsNorm_sq]
    exact h1
  have e₀ : (Xᴴ * chanList p p' α l₀ X).trace.re = hsN (chanList p p' α l₀ X) :=
    congrArg Complex.re (trace_chanList_adjoint l₀ h₀ X X)
  have e₁ : (Xᴴ * chanList p p' α l₁ X).trace.re = hsN (chanList p p' α l₁ X) :=
    congrArg Complex.re (trace_chanList_adjoint l₁ h₁ X X)
  rw [add_comm (hsN (chanList p p' α l₀ X))]
  refine hsN_add_hsN_le hc X _ _ e₁ e₀ ?_
  rw [trace_chanList_adjoint l₀ h₀ (chanList p p' α l₁ X) X]
  exact ((le_abs_self _).trans
    (abs_re_trace_le (chanList p p' α l₀ (chanList p p' α l₁ X)) (chanList p p' α l₀ X))).trans
    ((mul_le_mul_of_nonneg_right h2 (hsNorm_nonneg _)).trans_eq (mul_assoc _ _ _))

end Lists

/-! ## The even and the odd edges of a path -/

section Parity

variable {n b q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The positions `i < b − 1` with `i % 2 = r`, in increasing order. -/
def parityIdx (b r : ℕ) : List (Fin (b - 1)) := (List.finRange (b - 1)).filter fun i => i.1 % 2 = r

/-- The edges `(s i, s (i + 1))` of the path `s` with `i % 2 = r`. -/
def parityLayer (s : Fin b ↪ Fin n) (r : ℕ) : List (Edge n) := (parityIdx b r).map (blockEdge s)

/-- Membership in `parityIdx b r` is the parity condition. -/
theorem mem_parityIdx {r : ℕ} {i : Fin (b - 1)} : i ∈ parityIdx b r ↔ i.1 % 2 = r := PathGap.mem_layer

/-- `parityIdx b r` has no repeated entries. -/
theorem nodup_parityIdx (b r : ℕ) : (parityIdx b r).Nodup := (List.nodup_finRange _).filter _

/-- Two different path edges of the same parity have no common site. -/
theorem not_touches_blockEdge (s : Fin b ↪ Fin n) {i j : Fin (b - 1)} (h : i ≠ j) (hp : i.1 % 2 = j.1 % 2) :
    ¬ Touches (blockEdge s i) (blockEdge s j) := by
  have h' : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  unfold Touches blockEdge mapEdge pathEdge
  simp only [s.injective.eq_iff, Fin.mk.injEq]
  omega

/-- The path edges over a list of distinct positions of the same parity are pairwise disjoint. -/
theorem pairwise_map_blockEdge (s : Fin b ↪ Fin n) {r : ℕ} {l : List (Fin (b - 1))} (hl : l.Nodup)
    (hr : ∀ i ∈ l, i.1 % 2 = r) : (l.map (blockEdge s)).Pairwise fun e f => ¬ Touches e f := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun e he => ?_, ih hl.2 fun j hj => hr j (List.mem_cons_of_mem i hj)⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact not_touches_blockEdge s (fun h => hl.1 (by rw [h]; exact hj))
      ((hr i List.mem_cons_self).trans (hr j (List.mem_cons_of_mem i hj)).symm)

/-- The gates of `parityLayer s r` are pairwise disjoint. -/
theorem pairwise_parityLayer (s : Fin b ↪ Fin n) (r : ℕ) :
    (parityLayer s r).Pairwise fun e f => ¬ Touches e f :=
  pairwise_map_blockEdge s (nodup_parityIdx b r) fun _ hi => mem_parityIdx.1 hi

/-- The gates of `parityLayer s r` in decreasing order are pairwise disjoint. -/
theorem pairwise_parityLayer_reverse (s : Fin b ↪ Fin n) (r : ℕ) :
    ((parityIdx b r).reverse.map (blockEdge s)).Pairwise fun e f => ¬ Touches e f :=
  pairwise_map_blockEdge s (List.nodup_reverse.2 (nodup_parityIdx b r)) fun _ hi =>
    mem_parityIdx.1 (List.mem_reverse.1 hi)

/-- The slices turn a composition of twirls over path edges into the composition of the edge twirls of `PathGap`. -/
theorem sliceMap_chanList_reverse (s : Fin b ↪ Fin n) (w : RestReg s p p' α q × RestReg s p p' α q)
    (l : List (Fin (b - 1))) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (chanList p p' α (l.reverse.map (blockEdge s)) X) =
      l.foldr (fun i Y => PathGap.edgeTwirl q (p + p') i Y) (sliceMap (sliceEquiv s p p' α q) w X) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := sliceMap_groupTwirl_edge s p p' α w i ((parRepA p p' α).comp (gateRep (blockEdge s i))) (fun _ => rfl)
      (chanList p p' α (l.reverse.map (blockEdge s)) X)
    rw [ih] at h
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, chanList_append, chanList_cons, chanList_nil,
      List.foldr_cons]
    exact h

/-- The slices turn the twirl of a parity layer into the layer twirl of `PathGap`. -/
theorem sliceMap_parityLayer (s : Fin b ↪ Fin n) (w : RestReg s p p' α q × RestReg s p p' α q) (r : ℕ)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    sliceMap (sliceEquiv s p p' α q) w (chanList p p' α ((parityIdx b r).reverse.map (blockEdge s)) X) =
      PathGap.layerTwirl q (p + p') b r (sliceMap (sliceEquiv s p p' α q) w X) :=
  sliceMap_chanList_reverse s w (parityIdx b r) X

/-- **The brickwork bound on the `(p, p')` register**: the bound `‖E_even E_odd − G‖ ≤ c` on the path of `b` sites with
`p + p'` copies gives the same bound for the two parity layers of a path `s` and its block twirl. -/
theorem hsN_parityLayers_sub_blockTwirl_le (s : Fin b ↪ Fin n) {c : ℝ}
    (h : PathGap.BrickworkBound q (p + p') b c) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (chanList p p' α ((parityIdx b 0).reverse.map (blockEdge s))
        (chanList p p' α ((parityIdx b 1).reverse.map (blockEdge s)) X) - blockTwirl s p p' α X) ≤
      c ^ 2 * hsN X := by
  refine hsN_le_of_slices (fun w => sliceMap (sliceEquiv s p p' α q) w) (fun Y Z => sum_trace_sliceMap _ Y Z) X _
    fun w => ?_
  show hsN (sliceMap (sliceEquiv s p p' α q) w (_ - blockTwirl s p p' α X)) ≤
    c ^ 2 * hsN (sliceMap (sliceEquiv s p p' α q) w X)
  rw [map_sub, sliceMap_parityLayer, sliceMap_parityLayer, sliceMap_blockTwirl]
  exact h (sliceMap (sliceEquiv s p p' α q) w X)

/-- The block twirl of a path through all sites is the global twirl. -/
theorem blockTwirl_perm_eq_haarCE (τ : Equiv.Perm (Fin n)) :
    blockTwirl (q := q) τ.toEmbedding p p' α = haarCE (n := n) (q := q) p p' α := by
  have hR : ∀ x : Fin n, x ∈ (univ : Finset (Fin n)) ↔ ∃ j, τ.toEmbedding j = x := fun x =>
    ⟨fun _ => ⟨τ.symm x, τ.apply_symm_apply x⟩, fun _ => mem_univ x⟩
  rw [← regionCE_eq_blockTwirl τ.toEmbedding hR p p' α, ← haarCE_eq_regionCE_univ]

/-- **The two parity layers of an order of the sites.** If `E X = 0`, then
`‖A X‖² + ‖B X‖² ≤ (1 + 2 overlap(q)) ‖X‖²` for the twirls `A` and `B` over the edges `(τ i, τ (i + 1))` with `i` even
and with `i` odd. -/
theorem hsN_parityLayers_le (hq : 2 ≤ q) (hn : 2 ≤ n) (τ : Equiv.Perm (Fin n))
    {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ} (hX : haarCE p p' α X = 0) :
    hsN (chanList p p' α (parityLayer τ.toEmbedding 0) X) + hsN (chanList p p' α (parityLayer τ.toEmbedding 1) X) ≤
      (1 + 2 * PathGap.overlap q) * hsN X := by
  have hrev : ∀ r, ∀ e ∈ (parityIdx n r).reverse.map (blockEdge τ.toEmbedding), e ∈ parityLayer τ.toEmbedding r := by
    intro r e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact List.mem_map.2 ⟨i, List.mem_reverse.1 hi, rfl⟩
  have hle : ∀ r, hsN (chanList p p' α (parityLayer τ.toEmbedding r) X) ≤
      hsN (chanList p p' α ((parityIdx n r).reverse.map (blockEdge τ.toEmbedding)) X) := fun r =>
    hsN_chanList_le_of_subset (pairwise_parityLayer τ.toEmbedding r) (hrev r) X
  refine (add_le_add (hle 0) (hle 1)).trans ?_
  refine hsN_two_lists_le (pairwise_parityLayer_reverse τ.toEmbedding 0) (pairwise_parityLayer_reverse τ.toEmbedding 1)
    (mul_nonneg zero_le_two (PathGap.overlap_nonneg q)) (fun Z => ?_) hX
  have h := hsN_parityLayers_sub_blockTwirl_le (p := p) (p' := p') (α := α) τ.toEmbedding
    (brickworkBound_two_overlap hq hn (p + p')) Z
  rwa [blockTwirl_perm_eq_haarCE] at h

end Parity

/-! ## The matchings that contain the two parity layers -/

section Matching

variable {n q p p' : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation of the positions that moves every position except the last one to the next position. -/
theorem exists_shift (n : ℕ) :
    ∃ c : Equiv.Perm (Fin n), ∀ (x : Fin n) (h : x.val + 1 < n), c x = ⟨x.val + 1, h⟩ := by
  cases n with
  | zero => exact ⟨1, fun x => x.elim0⟩
  | succ m =>
    refine ⟨finRotate (m + 1), fun x h => Fin.ext ?_⟩
    have hx : x ≠ Fin.last m := by
      intro e
      have h' := congrArg Fin.val e
      rw [Fin.val_last] at h'
      omega
    exact coe_finRotate_of_ne_last hx

/-- Every gate of the matching of `σ` is in its gate list. -/
theorem matchGate_mem_matchLayer (σ : Equiv.Perm (Fin n)) (j : Fin (n / 2)) : matchGate σ j ∈ matchLayer σ := by
  rw [matchLayer_eq_ofFn]
  exact List.mem_ofFn.2 ⟨j, rfl⟩

/-- The even edges of the order `τ` belong to the matching of `τ`. -/
theorem mem_matchLayer_of_mem_even (τ : Equiv.Perm (Fin n)) {e : Edge n} (he : e ∈ parityLayer τ.toEmbedding 0) :
    e ∈ matchLayer τ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hi0 : i.1 % 2 = 0 := mem_parityIdx.1 hi
  have hin := i.isLt
  have h1 : (⟨2 * (i.1 / 2), by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := Fin.ext (show 2 * (i.1 / 2) = i.1 by omega)
  have h2 : (⟨2 * (i.1 / 2) + 1, by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ :=
    Fin.ext (show 2 * (i.1 / 2) + 1 = i.1 + 1 by omega)
  have hg : matchGate τ ⟨i.1 / 2, by omega⟩ = blockEdge τ.toEmbedding i := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg τ h1
    · exact congrArg τ h2
  rw [← hg]
  exact matchGate_mem_matchLayer τ _

/-- The odd edges of the order `τ` belong to the matching of `τ` composed with the shift of the positions. -/
theorem mem_matchLayer_of_mem_odd {c : Equiv.Perm (Fin n)}
    (hc : ∀ (x : Fin n) (h : x.val + 1 < n), c x = ⟨x.val + 1, h⟩) (τ : Equiv.Perm (Fin n)) {e : Edge n}
    (he : e ∈ parityLayer τ.toEmbedding 1) : e ∈ matchLayer (τ * c) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  have hi1 : i.1 % 2 = 1 := mem_parityIdx.1 hi
  have hin := i.isLt
  have h1 : c ⟨2 * (i.1 / 2), by omega⟩ = ⟨i.1, by omega⟩ := by
    rw [hc ⟨2 * (i.1 / 2), by omega⟩ (show 2 * (i.1 / 2) + 1 < n by omega)]
    exact Fin.ext (show 2 * (i.1 / 2) + 1 = i.1 by omega)
  have h2 : c ⟨2 * (i.1 / 2) + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
    rw [hc ⟨2 * (i.1 / 2) + 1, by omega⟩ (show 2 * (i.1 / 2) + 1 + 1 < n by omega)]
    exact Fin.ext (show 2 * (i.1 / 2) + 1 + 1 = i.1 + 1 by omega)
  have hg : matchGate (τ * c) ⟨i.1 / 2, by omega⟩ = blockEdge τ.toEmbedding i := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg τ h1
    · exact congrArg τ h2
  rw [← hg]
  exact matchGate_mem_matchLayer (τ * c) _

/-- **The second moment of a random matching layer.** If `E X = 0`, the average of `‖P_σ X‖²` over the matchings is at
most `(q + 1)² / (2 (q² + 1)) ‖X‖²`. -/
theorem sum_hsN_matchLayer_le (hq : 2 ≤ q) (hn : 2 ≤ n) {X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ}
    (hX : haarCE p p' α X = 0) :
    ∑ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) X) ≤
      ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) * ∑ _σ : Equiv.Perm (Fin n), hsN X := by
  obtain ⟨c, hc⟩ := exists_shift n
  have hpair : ∀ τ : Equiv.Perm (Fin n),
      hsN (chanList p p' α (matchLayer τ) X) + hsN (chanList p p' α (matchLayer (τ * c)) X) ≤
        (1 + 2 * PathGap.overlap q) * hsN X := fun τ =>
    (add_le_add
      (hsN_chanList_le_of_subset (pairwise_matchLayer τ) (fun _ he => mem_matchLayer_of_mem_even τ he) X)
      (hsN_chanList_le_of_subset (pairwise_matchLayer (τ * c)) (fun _ he => mem_matchLayer_of_mem_odd hc τ he) X)).trans
      (hsN_parityLayers_le hq hn τ hX)
  have h1 := sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin n)))) => hpair τ
  have h2 : ∑ τ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer (τ * c)) X) =
      ∑ τ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer τ) X) :=
    Equiv.sum_comp (Equiv.mulRight c) fun τ => hsN (chanList p p' α (matchLayer τ) X)
  rw [sum_add_distrib, h2, ← mul_sum] at h1
  rw [layerRate_eq]
  linarith only [h1]

/-! ## The averaged layer -/

/-- A bound `κ` on the average of `‖P_σ V‖² / ‖V‖²` for `E V = 0` bounds the norm of the averaged layer minus the global
twirl: `‖E_σ P_σ X − E X‖ ≤ κ ‖X − E X‖`. -/
theorem hsN_layerAvg_sub_haarCE_le_of {κ : ℝ} (hκ0 : 0 < κ)
    (hκ : ∀ V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, haarCE p p' α V = 0 →
      ∑ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) V) ≤ κ * ∑ _σ : Equiv.Perm (Fin n), hsN V)
    (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (layerAvg p p' α X - haarCE p p' α X) ≤ κ ^ 2 * hsN (X - haarCE p p' α X) := by
  have hZ0 : haarCE p p' α (X - haarCE p p' α X) = 0 := by
    rw [map_sub, (isCondExp_haarCE p p' α).idem, sub_self]
  rw [layerAvg_sub_haarCE]
  generalize X - haarCE p p' α X = Z at hZ0 ⊢
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hA0 : haarCE p p' α (layerAvg p p' α Z) = 0 := by
    unfold layerAvg
    rw [map_smul, map_sum]
    simp only [haarCE_chanList, hZ0, sum_const_zero, smul_zero]
  have h1 : hsN (layerAvg p p' α Z) = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ((chanList p p' α (matchLayer σ) (layerAvg p p' α Z))ᴴ * chanList p p' α (matchLayer σ) Z).trace.re :=
    re_trace_mul_layerAvg _ _
  generalize layerAvg p p' α Z = A at h1 hA0 ⊢
  have hcard : ∀ c : ℝ, (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), c = c := by
    intro c
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hfac.ne', one_mul]
  have hg : ∀ V : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ, haarCE p p' α V = 0 →
      (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), hsN (chanList p p' α (matchLayer σ) V) ≤ κ * hsN V := by
    intro V hV
    have h := mul_le_mul_of_nonneg_left (hκ V hV) (inv_nonneg.2 hfac.le)
    rwa [mul_left_comm, hcard] at h
  have h6 := mul_le_mul_of_nonneg_left (sum_le_sum fun σ (_ : σ ∈ univ) =>
    two_mul_re_trace_le hκ0 (chanList p p' α (matchLayer σ) A) (chanList p p' α (matchLayer σ) Z))
    (inv_nonneg.2 hfac.le)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h6
  have h10 := mul_le_mul_of_nonneg_left (hg A hA0) (inv_nonneg.2 hκ0.le)
  have h11 := mul_le_mul_of_nonneg_left (hg Z hZ0) hκ0.le
  rw [inv_mul_cancel_left₀ hκ0.ne'] at h10
  have e2 : κ * (κ * hsN Z) = κ ^ 2 * hsN Z := by ring
  rw [e2] at h11
  have h12 : 2 * hsN A ≤ hsN A + κ ^ 2 * hsN Z := by
    calc 2 * hsN A = _ := by rw [h1, mul_left_comm]
      _ ≤ _ := h6
      _ = _ := by rw [mul_add, mul_left_comm, mul_left_comm (n.factorial : ℝ)⁻¹ κ]
      _ ≤ _ := add_le_add h10 h11
  linarith only [h12]

/-- **The norm of a random matching layer**: `‖E_σ P_σ X − E X‖ ≤ (q + 1)² / (2 (q² + 1)) ‖X − E X‖` for `q ≥ 2` and
`n ≥ 2`, in every sector `(p, p')`. -/
theorem matchLayer_norm (hq : 2 ≤ q) (hn : 2 ≤ n) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (layerAvg p p' α X - haarCE p p' α X) ≤
      (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ 2 * hsN (X - haarCE p p' α X) :=
  hsN_layerAvg_sub_haarCE_le_of (by positivity) (fun _ hV => sum_hsN_matchLayer_le hq hn hV) X

end Matching

/-- **Contraction of `T` independent matching layers**: `‖(Φ_T − E) X‖ ≤ ((q + 1)² / (2 (q² + 1)))^T ‖X‖` for `q ≥ 2`
and `n ≥ 2`, in every sector `(p, p')`. -/
theorem hsN_matchOut_sub_haarCE_le_rate {n q : ℕ} (p p' : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q)
    (hn : 2 ≤ n) (T : ℕ) (X : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ) :
    hsN (matchOut p p' α n T X - haarCE p p' α X) ≤
      ((((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ T) ^ 2 * hsN X := by
  have hstep : ∀ Y : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ,
      hsN (layerAvg p p' α Y - haarCE p p' α Y) ≤
        (((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1))) ^ 2 * hsN (Y - haarCE p p' α Y) := fun Y =>
    matchLayer_norm hq hn Y
  generalize ((q : ℝ) + 1) ^ 2 / (2 * ((q : ℝ) ^ 2 + 1)) = κ at hstep ⊢
  induction T with
  | zero =>
    rw [matchOut_zero, pow_zero, one_pow, one_mul]
    exact hsN_sub_map_le (isCondExp_haarCE p p' α) X
  | succ T ih =>
    have h := hstep (matchOut p p' α n T X)
    rw [haarCE_matchOut, ← matchOut_succ] at h
    refine h.trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans (le_of_eq ?_))
    ring

end StrongKDesign

end
