import Misc.Designs.Sharpenings.Merge.Merging
import Misc.Designs.Sharpenings.Sharp1D.Walls

/-!
# Several layers of brickwork across a cluster of walls

`coneWord n j S` consists of the gates of `j` layers of brickwork that a set `S` of walls does not absorb: the gates at
`S` in the last layer, those at `dil S` in the layer before, and so on. Let `r = 2 q / (q ^ 2 + 1)`.

## Main results

* `hsN_le_mix`: the inequality `‖E M Z‖² ≤ (1 - η) ‖F Z‖² + η ‖Q Z‖²` for conditional expectations `E`, `F`, `Q` and a
  map `M`, where `η` bounds the squared norm of the adjoint of `M` between the ranges of `E` and `F`.
* `hsN_cutWord_le`: the gates at a set `Γ` of walls of equal parity contract the squared norm by `r ^ 2` on matrices
  that are fixed by the twirl with the walls `D ∪ Γ` and killed by the one with the walls `D`, if no wall of `D` lies
  between walls of `Γ`. This is the norm of brickwork on the interval between two walls of `D`.
* **`hsN_cluster_le`**: with probability `1 - r ^ (2 j)` the walls `Γ` disappear in `j` layers, and otherwise they turn
  into the walls `dil^[j] Γ`.
* **`hsN_layer_le`**: in one layer every wall independently disappears with probability `11/20` and otherwise turns into
  its two neighbours. This uses the merging bound `mergingBound`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.BrickWalls

open StrongDesign

/-- **A gap gives a mixture.** `F` is the smallest of the three conditional expectations, `M` has the adjoint `M'`, and
`E M Q = E M`. If `M'` contracts the squared norm by `η` on matrices that `E` fixes and `F` maps to zero, then
`‖E M Z‖² ≤ (1 - η) ‖F Z‖² + η ‖Q Z‖²`. -/
theorem hsN_le_mix {ι : Type*} [Fintype ι] [DecidableEq ι] {E F Q M M' : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hE : Rqc.IsCondExp E) (hF : Rqc.IsCondExp F) (hQ : Rqc.IsCondExp Q)
    (hadj : ∀ X Y, Rqc.hsRe X (M Y) = Rqc.hsRe (M' X) Y) (hEF : ∀ X, E (F X) = F X) (hMF : ∀ X, M (F X) = F X)
    (hFM : ∀ X, F (M X) = F X) (hQF : ∀ X, Q (F X) = F X) (hEMQ : ∀ X, E (M (Q X)) = E (M X)) {η : ℝ} (hη : 0 ≤ η)
    (hgap : ∀ V, E V = V → F V = 0 → hsN (M' V) ≤ η * hsN V) (Z : Matrix ι ι ℂ) :
    hsN (E (M Z)) ≤ (1 - η) * hsN (F Z) + η * hsN (Q Z) := by
  have hFE : ∀ X, F (E X) = F X := hE.comp_eq_of_comp_eq hF hEF
  have hFQ : ∀ X, F (Q X) = F X := hQ.comp_eq_of_comp_eq hF hQF
  obtain ⟨V, hV⟩ : ∃ V, V = E (M Z) - F Z := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Q Z - F Z := ⟨_, rfl⟩
  have hVD : V = E (M D) := by rw [hD, map_sub, map_sub, hEMQ, hMF, hEF, hV]
  have h1 : hsN (E (M Z)) = hsN (F Z) + hsN V := by
    have := hsN_pythagoras hF (E (M Z)); rwa [hFE, hFM, ← hV] at this
  have h2 : hsN (Q Z) = hsN (F Z) + hsN D := by
    have := hsN_pythagoras hF (Q Z); rwa [hFQ, ← hD] at this
  have hEV : E V = V := by rw [hVD, hE.idem]
  have hFV : F V = 0 := by rw [hV, map_sub, hFE, hFM, hF.idem, sub_self]
  have h3 : Rqc.hsRe (M' V) D = hsN V := by
    rw [← hadj, ← hEV, Rqc.hsRe_condExp hE, ← hVD, hEV]
    rfl
  have h4 := hsN_le_of_re_trace_eq hη h3 (hgap V hEV hFV)
  rw [h1, h2]
  linarith only [h4]

/-! ## Walls of equal parity -/

/-- All elements of `S` have the parity of `m + 1`. -/
def Par (m : ℕ) (S : Finset ℤ) : Prop := ∀ c ∈ S, (c + m) % 2 = 1

theorem Par.mono {m : ℕ} {S T : Finset ℤ} (h : Par m T) (hS : S ⊆ T) : Par m S := fun c hc => h c (hS hc)

theorem Par.union {m : ℕ} {S T : Finset ℤ} (hS : Par m S) (hT : Par m T) : Par m (S ∪ T) := fun c hc =>
  (mem_union.1 hc).elim (hS c) (hT c)

theorem Par.spaced {m : ℕ} {S : Finset ℤ} (h : Par m S) : Spaced S := fun c hc hc' => by
  have := h c hc
  have := h _ hc'
  omega

theorem Par.dil {m : ℕ} {S : Finset ℤ} (h : Par (m + 1) S) : Par m (dil S) := fun c hc => by
  rcases mem_dil.1 hc with hc | hc <;> have := h _ hc <;> push_cast at this <;> omega

theorem Par.dil' {m : ℕ} {S : Finset ℤ} (h : Par m S) : Par (m + 1) (BrickWalls.dil S) := fun c hc => by
  rcases mem_dil.1 hc with hc | hc <;> have := h _ hc <;> push_cast <;> omega

theorem Par.iterate_dil {m : ℕ} (j : ℕ) {S : Finset ℤ} (h : Par (m + j) S) : Par m (BrickWalls.dil^[j] S) := by
  induction j generalizing S with
  | zero => exact h
  | succ j ih => exact ih (Par.dil h)

/-! ## The norm of a layer at a cluster of walls -/

section Gap

variable {n q : ℕ} (t : ℕ) (α : Type*) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

/-- The sites of an interval, in increasing order. -/
theorem exists_interval {S : Finset ℤ} {I : Finset (Fin n)} (hI : I ∈ blocks n S) (hne : I.Nonempty) :
    ∃ (a b : ℕ) (s : Fin b ↪ Fin n), (∀ j, ((s j : Fin n) : ℕ) = a + j) ∧ ∀ x, x ∈ I ↔ ∃ j, s j = x := by
  have hle : ∀ x ∈ I, ((I.min' hne : Fin n) : ℕ) ≤ x ∧ (x : ℕ) ≤ (I.max' hne : Fin n) := fun x hx =>
    ⟨I.min'_le x hx, I.le_max' x hx⟩
  have hM := (I.max' hne).2
  have hmM := hle _ (I.max'_mem hne)
  refine ⟨(I.min' hne : Fin n), (I.max' hne : Fin n) - (I.min' hne : Fin n) + 1,
    ⟨fun j => ⟨(I.min' hne : Fin n) + j, by omega⟩, fun j j' h => Fin.ext (Nat.add_left_cancel (Fin.ext_iff.1 h))⟩,
    fun _ => rfl, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have := hle x hx
    exact ⟨⟨(x : ℕ) - (I.min' hne : Fin n), by omega⟩, Fin.ext (Nat.add_sub_cancel' this.1)⟩
  · rintro ⟨j, rfl⟩
    have h0 := mem_blocks hI (I.min'_mem hne) (I.max'_mem hne)
    have h1 : wallIdx S (I.min' hne) ≤ wallIdx S (⟨(I.min' hne : Fin n) + j, by omega⟩ : Fin n) :=
      wallIdx_mono S (by simp [Fin.le_def])
    have h2 : wallIdx S (⟨(I.min' hne : Fin n) + j, by omega⟩ : Fin n) ≤ wallIdx S (I.max' hne) :=
      wallIdx_mono S (by simp only [Fin.le_def]; omega)
    obtain ⟨i, -, hi⟩ := List.mem_map.1 hI
    have hmem : ∀ y, y ∈ I ↔ wallIdx S y = i := fun y => by rw [← hi]; simp
    exact (hmem _).2 ((le_antisymm (h2.trans_eq h0.symm) h1).trans ((hmem _).1 (I.min'_mem hne)))

/-- If all walls of `Γ` lie in the interval `I` between two walls of `D`, then on matrices that are fixed by the twirl
with the walls `D ∪ Γ` the twirl with the walls `D` acts like the twirl of `I`. -/
theorem regionCE_eq_wallCE {D Γ : Finset ℤ} {I : Finset (Fin n)} (hI : I ∈ blocks n D)
    (hΓ : ∀ i : Fin (n - 1), ((i : ℕ) : ℤ) ∈ Γ → (pathEdge n i).1.1 ∈ I) {V : MatA}
    (hV : wallCE t α (D ∪ Γ) V = V) : regionCE t 0 α I V = wallCE t α D V := by
  have hP := (validP_blocks n D).1
  rw [wallCE, ← partCE_regionCE t α hP hI subset_rfl V]
  refine (partCE_eq_self t α fun B hB => ?_).symm
  by_cases hBI : B = I
  · rw [hBI, (isCondExp_regionCE t 0 α I).idem]
  · have hd := (validP_blocks n D).disjoint_of_ne hB hI hBI
    have hc := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := q) t 0 α hd) V
    simp only [LinearMap.comp_apply] at hc
    obtain ⟨A, hA, hBA⟩ : ∃ A ∈ blocks n (D ∪ Γ), B ⊆ A := exists_block fun x hx y hy c hc hxc => by
      rcases mem_union.1 hc with hc | hc
      · exact le_of_mem_blocks hB hx hy hc hxc
      · by_contra hcy
        have hy2 := y.2
        have h1 := hΓ ⟨c.toNat, by omega⟩ (by rwa [show ((c.toNat : ℕ) : ℤ) = c by omega])
        refine disjoint_left.1 hd ?_ h1
        obtain ⟨i, -, hi⟩ := List.mem_map.1 hB
        have h2 := mem_blocks hB hx hy
        rw [← hi] at hx ⊢
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← (mem_filter.1 hx).2]
        have e : (((pathEdge n ⟨c.toNat, by omega⟩).1.1 : Fin n) : ℕ) = c.toNat := rfl
        refine le_antisymm (h2 ▸ wallIdx_mono D ?_) (wallIdx_mono D ?_) <;> rw [Fin.le_def, e] <;> omega
    rw [hc]
    congr 1
    rw [← hV]
    exact regionCE_partCE t α (validP_blocks n _).1 hA hBA V

/-- If `Γ` contains no cut of the chain, then only `0` is fixed by the twirl with the walls `D ∪ Γ` and killed by the
one with the walls `D`. -/
theorem eq_zero_of_no_wall {D Γ : Finset ℤ} (h : ¬ ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∈ Γ) {V : MatA}
    (hV : wallCE t α (D ∪ Γ) V = V) (h0 : wallCE t α D V = 0) : V = 0 := by
  rw [← h0, ← hV]
  refine (wallCE_wallCE_of t α (fun c hc hc0 hcn => (mem_union.1 hc).resolve_right fun hcΓ => ?_) V).symm
  exact h ⟨⟨c.toNat, by omega⟩, by rwa [show ((c.toNat : ℕ) : ℤ) = c by omega]⟩

/-- A region absorbs the gates inside it. -/
theorem regionCE_chanList_of_inside {I : Finset (Fin n)} {w : List (Edge n)} (hw : ∀ e ∈ w, e.1.1 ∈ I ∧ e.1.2 ∈ I)
    (X : MatA) : regionCE t 0 α I (chanList t 0 α w X) = regionCE t 0 α I X := by
  induction w generalizing X with
  | nil => rfl
  | cons e w ih =>
    have he := hw e List.mem_cons_self
    rw [chanList_cons, ih fun f hf => hw f (List.mem_cons_of_mem _ hf)]
    exact (isCondExp_gateCE t 0 α e).comp_eq_of_comp_eq (isCondExp_regionCE t 0 α I)
      (gateCE_regionCE t 0 α e he.1 he.2) X

/-- **One layer at a cluster of walls.** The walls of `Γ` have equal parity, and no wall of `D` lies between them. On
matrices that are fixed by the twirl with the walls `D ∪ Γ` and killed by the one with the walls `D`, the gates at the
walls `Γ` contract the squared norm by `(2 q / (q ^ 2 + 1)) ^ 2`. -/
theorem hsN_cutWord_le (hq : 2 ≤ q) {D Γ : Finset ℤ} {m : ℕ} (hΓ : Par m Γ)
    (hD : ∀ d ∈ D, (∀ c ∈ Γ, d < c) ∨ ∀ c ∈ Γ, c < d) {V : MatA} (hV : wallCE t α (D ∪ Γ) V = V)
    (h0 : wallCE t α D V = 0) :
    hsN (chanList t 0 α (cutWord n Γ) V) ≤ (2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2 * hsN V := by
  by_cases hne : ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∈ Γ
  swap
  · rw [eq_zero_of_no_wall t α hne hV h0, map_zero]
    simp [hsN]
  obtain ⟨i₀, hi₀⟩ := hne
  set I : Finset (Fin n) := univ.filter fun y => wallIdx D y = wallIdx D (pathEdge n i₀).1.1 with hIdef
  have hI : I ∈ blocks n D := block_mem D _
  -- all ends of the gates at `Γ` lie in the interval `I`
  have hin : ∀ i : Fin (n - 1), ((i : ℕ) : ℤ) ∈ Γ → (pathEdge n i).1.1 ∈ I ∧ (pathEdge n i).1.2 ∈ I := by
    intro i hi
    have key : ∀ y : Fin n, (y : ℕ) = i ∨ (y : ℕ) = i + 1 → y ∈ I := fun y hy => by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have e : (((pathEdge n i₀).1.1 : Fin n) : ℕ) = i₀ := rfl
      rcases le_total y (pathEdge n i₀).1.1 with h | h
      · refine (wallIdx_eq_iff h).2 fun d hd hyd => ?_
        rcases hD d hd with h1 | h1
        · have := h1 _ hi; have := h1 _ hi₀; omega
        · have := h1 _ hi; have := h1 _ hi₀; omega
      · refine ((wallIdx_eq_iff h).2 fun d hd hyd => ?_).symm
        rcases hD d hd with h1 | h1
        · have := h1 _ hi; have := h1 _ hi₀; omega
        · have := h1 _ hi; have := h1 _ hi₀; omega
    exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩
  have hIV : regionCE t 0 α I V = 0 := by rw [regionCE_eq_wallCE t α hI (fun i hi => (hin i hi).1) hV, h0]
  obtain ⟨a, b, s, hs, hsI⟩ := exists_interval hI ⟨_, (hin i₀ hi₀).1⟩
  have hb : 2 ≤ b := by
    obtain ⟨j, hj⟩ := (hsI _).1 (hin i₀ hi₀).1
    obtain ⟨j', hj'⟩ := (hsI _).1 (hin i₀ hi₀).2
    have h1 := hs j
    have h2 := hs j'
    rw [hj, coe_pathEdge_fst] at h1
    rw [hj', coe_pathEdge_snd] at h2
    omega
  have hblock := fun X : MatA => hsN_parityLayers_sub_blockTwirl_le (p := t) (p' := 0) (α := α) s
    (brickworkBound_two_overlap hq hb (t + 0)) X
  rw [← regionCE_eq_blockTwirl s hsI t 0 α] at hblock
  have hc : 2 * PathGap.overlap q = 2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1) := by
    unfold PathGap.overlap
    rw [mul_div_assoc]
  rw [hc] at hblock
  -- the gates of the path are gates of the chain
  have hcut : ∀ k : Fin (b - 1), a + k < n - 1 := fun k => by
    have := hs ⟨k + 1, by omega⟩
    have := (s ⟨k + 1, by omega⟩).2
    simp only at *
    omega
  have hedge : ∀ k : Fin (b - 1), blockEdge s k = pathEdge n ⟨a + k, hcut k⟩ := fun k => by
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · exact hs _
    · exact (hs _).trans (add_assoc _ _ _).symm
  have hnotD : ∀ k : Fin (b - 1), ((a + k : ℕ) : ℤ) ∉ D := fun k hk => by
    have h1 := hs ⟨k, by omega⟩
    have h2 := hs ⟨k + 1, by omega⟩
    have h3 := le_of_mem_blocks hI ((hsI _).2 ⟨⟨k, by omega⟩, rfl⟩) ((hsI _).2 ⟨⟨k + 1, by omega⟩, rfl⟩) hk
      (by rw [h1])
    rw [h2] at h3
    push_cast at h3
    omega
  have hfix : ∀ k : Fin (b - 1), ((a + k : ℕ) : ℤ) ∉ Γ → gateCE t 0 α (blockEdge s k) V = V := fun k hk => by
    rw [hedge, ← hV]
    exact gateCE_wallCE t α (i := ⟨a + k, hcut k⟩) (fun h => (mem_union.1 h).elim (hnotD k) hk) V
  have hw := pairwise_cutWord (n := n) hΓ.spaced
  -- one of the two layers of the path acts like the gates at `Γ`, the other one fixes `V`
  have hsame : ∀ r, (a + r + m) % 2 = 1 → r < 2 →
      chanList t 0 α ((parityIdx b r).reverse.map (blockEdge s)) V = chanList t 0 α (cutWord n Γ) V := by
    intro r hr hr2
    refine chanList_eq_of_fixed (pairwise_parityLayer_reverse s r) hw (fun e he => ?_) fun e he he' => ?_
    · obtain ⟨i, hi, rfl⟩ := mem_cutWord.1 he
      obtain ⟨j, hj⟩ := (hsI _).1 (hin i hi).1
      obtain ⟨j', hj'⟩ := (hsI _).1 (hin i hi).2
      have h1 := hs j
      have h2 := hs j'
      rw [hj, coe_pathEdge_fst] at h1
      rw [hj', coe_pathEdge_snd] at h2
      have h3 := hΓ _ hi
      have h4 := j'.2
      refine List.mem_map.2 ⟨⟨j, by omega⟩, List.mem_reverse.2 (mem_parityIdx.2 ?_), ?_⟩
      · show (j : ℕ) % 2 = r
        omega
      · rw [hedge]
        exact congrArg _ (Fin.ext h1.symm)
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
      exact hfix k fun h => he' (mem_cutWord.2 ⟨⟨a + k, hcut k⟩, h, (hedge k).symm⟩)
  have hother : ∀ r, (a + r + m) % 2 = 0 → ∀ f ∈ (parityIdx b r).reverse.map (blockEdge s),
      gateCE t 0 α f V = V := by
    intro r hr f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hf
    have hk := mem_parityIdx.1 (List.mem_reverse.1 hk)
    refine hfix k fun h => ?_
    have := hΓ _ h
    push_cast at this
    omega
  rcases Nat.mod_two_eq_zero_or_one (a + m) with ha | ha
  swap
  · have h2 := hblock V
    rwa [chanList_eq_self_of_fixed (hother 1 (by omega)), hsame 0 (by omega) (by omega), hIV, sub_zero] at h2
  · set W := chanList t 0 α (cutWord n Γ) V with hWdef
    have hW1 : chanList t 0 α ((parityIdx b 1).reverse.map (blockEdge s)) W = W := by
      rw [← hsame 1 (by omega) (by omega)]
      exact chanList_chanList_of_subset (pairwise_parityLayer_reverse s 1) (fun _ he => he) V
    have hW0 : regionCE t 0 α I W = 0 := by
      rw [hWdef, regionCE_chanList_of_inside t α (fun e he => ?_), hIV]
      obtain ⟨i, hi, rfl⟩ := mem_cutWord.1 he
      exact hin i hi
    have h2 := hblock W
    rw [hW1, hW0, sub_zero] at h2
    refine hsN_le_of_re_trace_eq (sq_nonneg _) ?_ h2
    rw [trace_chanList_mul_of_fixed (hother 0 (by omega))]
    have h3 : Rqc.hsRe W V = Rqc.hsRe W W := by
      conv_rhs => rw [hWdef]
      rw [hsRe_chanList, chanList_reverse_apply hw, ← hWdef, hWdef,
        chanList_chanList_of_subset hw (fun _ he => he) V]
    exact h3

/-! ## Several layers -/

/-- The gates of `j` layers of brickwork that the walls `S` do not absorb, the first layer first. -/
def coneWord (n : ℕ) : ℕ → Finset ℤ → List (Edge n)
  | 0, _ => []
  | j + 1, S => coneWord n j (dil S) ++ cutWord n S

/-- The gates of `coneWord n j S` are at distance less than `j` from `S`. -/
theorem mem_coneWord {j : ℕ} {S : Finset ℤ} {e : Edge n} (he : e ∈ coneWord n j S) :
    ∃ i : Fin (n - 1), (∃ c ∈ S, c - j < (i : ℕ) ∧ (i : ℕ) < c + j) ∧ pathEdge n i = e := by
  induction j generalizing S with
  | zero => exact absurd he List.not_mem_nil
  | succ j ih =>
    push_cast
    rcases List.mem_append.1 he with he | he
    · obtain ⟨i, ⟨c, hc, h1, h2⟩, h⟩ := ih he
      rcases mem_dil.1 hc with hc | hc <;> exact ⟨i, ⟨_, hc, by omega, by omega⟩, h⟩
    · obtain ⟨i, hi, h⟩ := mem_cutWord.1 he
      exact ⟨i, ⟨_, hi, by omega, by omega⟩, h⟩

/-- `j` layers of brickwork below the walls `S` can be replaced by the gates of `coneWord n j S`. -/
theorem wallCE_chainBrickwork {s T j : ℕ} {S : Finset ℤ} (hS : Par (s + T + j) S) (Y : MatA) :
    wallCE t α S (chanList t 0 α (chainBrickwork n s (T + j)) Y) =
      wallCE t α S (chanList t 0 α (coneWord n j S) (chanList t 0 α (chainBrickwork n s T) Y)) := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    have hS' : Par (s + T + j + 1) S := hS
    have h1 := wallCE_cutWord_wallCE (n := n) (q := q) t α ∅ hS'.spaced
    simp only [empty_union] at h1
    rw [← add_assoc, chainBrickwork_succ, chanList_append, wallCE_chainLayer t α (S := S) (fun c hc => ?_), ← h1,
      ih hS'.dil, h1, coneWord, chanList_append]
    have := hS' c hc
    push_cast at this ⊢
    omega

/-- Before `j` layers one can replace the walls `Γ` by `dil^[j] Γ`. -/
theorem wallCE_coneWord_wallCE (D : Finset ℤ) (j : ℕ) {m : ℕ} {Γ : Finset ℤ} (hΓ : Par (m + j) Γ) (X : MatA) :
    wallCE t α (D ∪ Γ) (chanList t 0 α (coneWord n j Γ) (wallCE t α (D ∪ dil^[j] Γ) X)) =
      wallCE t α (D ∪ Γ) (chanList t 0 α (coneWord n j Γ) X) := by
  induction j generalizing Γ with
  | zero => exact (isCondExp_wallCE t α (D ∪ Γ)).idem X
  | succ j ih =>
    have hΓ' : Par (m + j + 1) Γ := hΓ
    rw [coneWord, chanList_append, chanList_append, ← wallCE_cutWord_wallCE t α D hΓ'.spaced,
      Function.iterate_succ_apply, ih hΓ'.dil, wallCE_cutWord_wallCE t α D hΓ'.spaced]

/-- The adjoint of `j` layers contracts the squared norm by `(2 q / (q ^ 2 + 1)) ^ (2 j)` between the ranges of the
twirls with the walls `D ∪ Γ` and `D`. -/
theorem hsN_coneWord_reverse_le (hq : 2 ≤ q) {D : Finset ℤ} (j : ℕ) {m : ℕ} {Γ : Finset ℤ} (hΓ : Par (m + j) Γ)
    (hD : ∀ d ∈ D, (∀ c ∈ Γ, d + j ≤ c) ∨ ∀ c ∈ Γ, c + j ≤ d) {V : MatA} (hV : wallCE t α (D ∪ Γ) V = V)
    (h0 : wallCE t α D V = 0) :
    hsN (chanList t 0 α (coneWord n j Γ).reverse V) ≤
      ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ j * hsN V := by
  induction j generalizing Γ V with
  | zero => exact (one_mul _).ge
  | succ j ih =>
    have hΓ' : Par (m + j + 1) Γ := hΓ
    have hw := pairwise_cutWord (n := n) hΓ'.spaced
    push_cast at hD
    have hD0 : ∀ d ∈ D, (∀ c ∈ Γ, d < c) ∨ ∀ c ∈ Γ, c < d := fun d hd =>
      (hD d hd).imp (fun h c hc => by have := h c hc; omega) fun h c hc => by have := h c hc; omega
    have h1 := hsN_cutWord_le t α hq hΓ' hD0 hV h0
    have h2 := ih hΓ'.dil (fun d hd => ?_) (wallCE_cutWord_fixed t α D hΓ'.spaced hV) ?_
    · rw [coneWord, List.reverse_append, chanList_append, chanList_reverse_apply hw, pow_succ, mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    · refine (hD d hd).imp (fun h c hc => ?_) fun h c hc => ?_ <;>
        rcases mem_dil.1 hc with hc | hc <;> have := h _ hc <;> omega
    · rw [wallCE_chanList_of_avoid t α (fun e he => ?_), h0]
      obtain ⟨i, hi, rfl⟩ := mem_cutWord.1 he
      exact ⟨i, fun hiD => (hD0 _ hiD).elim (fun h => lt_irrefl _ (h _ hi)) fun h => lt_irrefl _ (h _ hi), rfl⟩

/-- A gap of the gates of `coneWord n j Γ` gives a mixture of the walls without `Γ` and with `dil^[j] Γ`. -/
theorem hsN_coneWord_mix {D Γ : Finset ℤ} {j m : ℕ} (hΓ : Par (m + j) Γ)
    (hD : ∀ e ∈ coneWord n j Γ, ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∉ D ∧ pathEdge n i = e) {η : ℝ} (hη : 0 ≤ η)
    (hgap : ∀ V : MatA, wallCE t α (D ∪ Γ) V = V → wallCE t α D V = 0 →
      hsN (chanList t 0 α (coneWord n j Γ).reverse V) ≤ η * hsN V) (Z : MatA) :
    hsN (wallCE t α (D ∪ Γ) (chanList t 0 α (coneWord n j Γ) Z)) ≤
      (1 - η) * hsN (wallCE t α D Z) + η * hsN (wallCE t α (D ∪ dil^[j] Γ) Z) :=
  hsN_le_mix (isCondExp_wallCE t α _) (isCondExp_wallCE t α _) (isCondExp_wallCE t α _)
    (fun X Y => hsRe_chanList t α _ X Y) (wallCE_wallCE t α subset_union_left) (chanList_wallCE_of_avoid t α hD)
    (wallCE_chanList_of_avoid t α hD) (wallCE_wallCE t α subset_union_left) (wallCE_coneWord_wallCE t α D j hΓ)
    hη hgap Z

/-- **`j` layers at a cluster of walls.** With the weight `1 - r ^ (2 j)`, `r = 2 q / (q ^ 2 + 1)`, the walls `Γ`
disappear, and otherwise they become `dil^[j] Γ`, if all other walls are to the left or to the right of `Γ` at distance
at least `j`. -/
theorem hsN_cluster_le (hq : 2 ≤ q) {D Γ : Finset ℤ} {j m : ℕ} (hΓ : Par (m + j) Γ)
    (hD : ∀ d ∈ D, (∀ c ∈ Γ, d + j ≤ c) ∨ ∀ c ∈ Γ, c + j ≤ d) (Z : MatA) :
    hsN (wallCE t α (D ∪ Γ) (chanList t 0 α (coneWord n j Γ) Z)) ≤
      (1 - ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ j) * hsN (wallCE t α D Z) +
        ((2 * (q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ 2) ^ j * hsN (wallCE t α (D ∪ dil^[j] Γ) Z) := by
  refine hsN_coneWord_mix t α hΓ (fun e he => ?_) (by positivity)
    (fun V hV h0 => hsN_coneWord_reverse_le t α hq j hΓ hD hV h0) Z
  obtain ⟨i, ⟨c, hc, h1, h2⟩, h⟩ := mem_coneWord he
  refine ⟨i, fun hi => ?_, h⟩
  rcases hD _ hi with h' | h' <;> have := h' c hc <;> omega

/-- The gates at the union of two disjoint sets of walls. -/
theorem chanList_cutWord_union {C C' : Finset ℤ} (hC : Spaced (C ∪ C')) (hd : Disjoint C C') (X : MatA) :
    chanList t 0 α (cutWord n (C ∪ C')) X = chanList t 0 α (cutWord n C) (chanList t 0 α (cutWord n C') X) := by
  rw [← chanList_append]
  refine LinearMap.congr_fun (chanList_perm ?_ (pairwise_cutWord hC)) X
  unfold cutWord
  rw [← List.map_append]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ?_).2 fun i => ?_)
  · refine List.Nodup.append ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).filter _) fun i hi hi' => ?_
    exact disjoint_left.1 hd (of_decide_eq_true (List.mem_filter.1 hi').2) (of_decide_eq_true (List.mem_filter.1 hi).2)
  · simp [or_comm]

/-- The gates of `j` layers at two sets of walls at distance at least `2 j`. -/
theorem chanList_coneWord_union (j : ℕ) {m : ℕ} {Γ S : Finset ℤ} (hΓ : Par (m + j) Γ) (hS : Par (m + j) S)
    (h : ∀ c ∈ Γ, ∀ c' ∈ S, c + 2 * j ≤ c') (X : MatA) :
    chanList t 0 α (coneWord n j (Γ ∪ S)) X =
      chanList t 0 α (coneWord n j Γ) (chanList t 0 α (coneWord n j S) X) := by
  induction j generalizing Γ S X with
  | zero => rfl
  | succ j ih =>
    push_cast at h
    have hΓ' : Par (m + j + 1) Γ := hΓ
    have hS' : Par (m + j + 1) S := hS
    have hcomm := LinearMap.congr_fun (chanList_append_comm (q := q) t 0 α (a := coneWord n j (dil Γ))
      (b := cutWord n S) fun e he f hf => ?_) (chanList t 0 α (coneWord n j (dil S)) X)
    · rw [chanList_append, chanList_append] at hcomm
      rw [coneWord, coneWord, coneWord, dil_union, chanList_append, chanList_append, chanList_append,
        chanList_cutWord_union t α (hΓ'.union hS').spaced
          (disjoint_left.2 fun c hc hc' => by have := h c hc c hc'; omega),
        ih hΓ'.dil hS'.dil (fun c hc c' hc' => ?_), hcomm]
      rcases mem_dil.1 hc with hc | hc <;> rcases mem_dil.1 hc' with hc' | hc' <;> have := h _ hc _ hc' <;> omega
    · obtain ⟨i, ⟨c, hc, h1, h2⟩, rfl⟩ := mem_coneWord he
      obtain ⟨i', hi', rfl⟩ := mem_cutWord.1 hf
      refine not_touches_pathEdge ?_
      rcases mem_dil.1 hc with hc | hc <;> have := h _ hc _ hi' <;> omega

end Gap

/-! ## One layer -/

section Layer

variable {n q : ℕ} (t : ℕ) (α : Type) [Fintype α] [DecidableEq α]

local notation "MatA" => Matrix (PReg n q t 0 × α) (PReg n q t 0 × α) ℂ

theorem mergeLoss_le {q : ℕ} (hq : 2 ≤ q) : mergeLoss q ≤ 9 / 20 := by
  unfold mergeLoss
  split_ifs with h
  · exact le_rfl
  · have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h3]

/-- A wall between the neighbouring sites `x` and `y` cuts an interval into two. -/
theorem block_union {D : Finset ℤ} {x y : Fin n} (hxy : (y : ℕ) = x + 1) (hx : ((x : ℕ) : ℤ) ∉ D) :
    (univ.filter fun z : Fin n => wallIdx (D ∪ {((x : ℕ) : ℤ)}) z = wallIdx (D ∪ {((x : ℕ) : ℤ)}) x) ∪
      (univ.filter fun z : Fin n => wallIdx (D ∪ {((x : ℕ) : ℤ)}) z = wallIdx (D ∪ {((x : ℕ) : ℤ)}) y) =
        univ.filter fun z : Fin n => wallIdx D z = wallIdx D x := by
  have hi : ((x : ℕ) : ℤ) ∈ ({((x : ℕ) : ℤ)} : Finset ℤ) := mem_singleton_self _
  ext z
  simp only [mem_union, mem_filter, mem_univ, true_and]
  rcases le_or_gt (z : ℕ) x with h | h
  · have hzx : z ≤ x := h
    have hzy : z ≤ y := by rw [Fin.le_def]; omega
    rw [wallIdx_eq_iff hzx, wallIdx_eq_iff hzx, wallIdx_eq_iff hzy]
    constructor
    · rintro (h1 | h1)
      · exact fun d hd => h1 d (mem_union_left _ hd)
      · have := h1 _ (mem_union_right _ hi) (by exact_mod_cast h)
        omega
    · refine fun h1 => Or.inl fun d hd hzd => ?_
      rcases mem_union.1 hd with hd | hd
      · exact h1 d hd hzd
      · exact (mem_singleton.1 hd).ge
  · have hzx : x ≤ z := h.le
    have hzy : y ≤ z := by rw [Fin.le_def]; omega
    rw [eq_comm, eq_comm (b := wallIdx _ y), eq_comm (b := wallIdx D x), wallIdx_eq_iff hzx, wallIdx_eq_iff hzx,
      wallIdx_eq_iff hzy]
    constructor
    · rintro (h1 | h1)
      · have := h1 _ (mem_union_right _ hi) le_rfl
        omega
      · intro d hd hzd
        have hne : d ≠ (x : ℕ) := fun h => hx (h ▸ hd)
        exact h1 d (mem_union_left _ hd) (by omega)
    · refine fun h1 => Or.inr fun d hd hzd => ?_
      rcases mem_union.1 hd with hd | hd
      · exact h1 d hd (by omega)
      · have := mem_singleton.1 hd
        omega

/-- The merging bound for a gate at a wall. -/
theorem hsN_gate_le (hq : 2 ≤ q) {D : Finset ℤ} {i : Fin (n - 1)} (hc : ((i : ℕ) : ℤ) ∉ D) {V : MatA}
    (hV : wallCE t α (D ∪ {((i : ℕ) : ℤ)}) V = V) (h0 : wallCE t α D V = 0) :
    hsN (gateCE t 0 α (pathEdge n i) V) ≤ 9 / 20 * hsN V := by
  obtain ⟨x, hx⟩ : ∃ x, x = (pathEdge n i).1.1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (pathEdge n i).1.2 := ⟨_, rfl⟩
  have hxi : (x : ℕ) = i := by rw [hx]; rfl
  have hxy : (y : ℕ) = x + 1 := by rw [hx, hy]; rfl
  rw [← hxi] at hc hV
  have hdisj : wallIdx (D ∪ {((x : ℕ) : ℤ)}) x ≠ wallIdx (D ∪ {((x : ℕ) : ℤ)}) y := fun h => by
    have := (wallIdx_eq_iff (by rw [Fin.le_def]; omega)).1 h _ (mem_union_right _ (mem_singleton_self _)) le_rfl
    omega
  have hfixed : ∀ z, regionCE t 0 α (univ.filter fun z' : Fin n => wallIdx (D ∪ {((x : ℕ) : ℤ)}) z' =
      wallIdx (D ∪ {((x : ℕ) : ℤ)}) z) V = V := fun z => by
    have := regionCE_partCE t α (validP_blocks n (D ∪ {((x : ℕ) : ℤ)})).1 (block_mem _ z) subset_rfl V
    rwa [← wallCE, hV] at this
  have hU : regionCE t 0 α
      ((univ.filter fun z : Fin n => wallIdx (D ∪ {((x : ℕ) : ℤ)}) z = wallIdx (D ∪ {((x : ℕ) : ℤ)}) x) ∪
        (univ.filter fun z : Fin n => wallIdx (D ∪ {((x : ℕ) : ℤ)}) z = wallIdx (D ∪ {((x : ℕ) : ℤ)}) y)) V = 0 := by
    rw [block_union hxy hc, regionCE_eq_wallCE t α (block_mem D x) (fun i' hi' => ?_) hV, h0]
    have e : i' = i := Fin.ext (by have := mem_singleton.1 hi'; omega)
    rw [e, ← hx]
    exact mem_filter.2 ⟨mem_univ _, rfl⟩
  have h := mergingBound n q t α _ _ (pathEdge n i) hq
    (disjoint_left.2 fun z hz hz' => hdisj ((mem_filter.1 hz).2.symm.trans (mem_filter.1 hz').2))
    (mem_filter.2 ⟨mem_univ _, by rw [hx]⟩) (mem_filter.2 ⟨mem_univ _, by rw [hy]⟩) V (hfixed x) (hfixed y) hU
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (hsN_nonneg V))
  linarith only [mergeLoss_le hq]

/-- One gate at one wall: the wall disappears with the weight `11/20` and otherwise turns into its two neighbours. -/
theorem hsN_wall_le (hq : 2 ≤ q) {D : Finset ℤ} {c : ℤ} (hc : c ∉ D) (Z : MatA) :
    hsN (wallCE t α (D ∪ {c}) (chanList t 0 α (cutWord n {c}) Z)) ≤
      (1 - 9 / 20) * hsN (wallCE t α D Z) + 9 / 20 * hsN (wallCE t α (D ∪ dil {c}) Z) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Par (m + 1) {c} := by
    refine ⟨(c % 2).toNat, fun d hd => ?_⟩
    rw [mem_singleton.1 hd]
    push_cast
    omega
  have hw := pairwise_cutWord (n := n) hm.spaced
  refine hsN_coneWord_mix (j := 1) t α hm (fun e he => ?_) (by norm_num) (fun V hV h0 => ?_) Z
  · obtain ⟨i, hi, h⟩ := mem_cutWord.1 (show e ∈ cutWord n {c} from he)
    exact ⟨i, by rwa [mem_singleton.1 hi], h⟩
  show hsN (chanList t 0 α (cutWord n {c}).reverse V) ≤ _
  rw [chanList_reverse_apply hw]
  by_cases hne : ∃ i : Fin (n - 1), ((i : ℕ) : ℤ) ∈ ({c} : Finset ℤ)
  swap
  · rw [eq_zero_of_no_wall t α hne hV h0, map_zero]
    simp [hsN]
  obtain ⟨i, hi⟩ := hne
  obtain rfl := mem_singleton.1 hi
  rw [chanList_eq_gateCE_of_fixed hw (mem_cutWord.2 ⟨i, hi, rfl⟩) fun f hf hfe => ?_]
  swap
  · obtain ⟨i', hi', rfl⟩ := mem_cutWord.1 hf
    exact absurd (congrArg _ (Fin.ext (by exact_mod_cast mem_singleton.1 hi'))) hfe
  exact hsN_gate_le t α hq hc hV h0

/-- **One layer.** In a layer of gates at walls `S` of equal parity, every wall independently disappears with
probability `11/20` and otherwise turns into its two neighbours. -/
theorem hsN_layer_le (hq : 2 ≤ q) {m : ℕ} (S : Finset ℤ) : ∀ D : Finset ℤ, Par m S → Disjoint D S → ∀ Z : MatA,
    hsN (wallCE t α (D ∪ S) (chanList t 0 α (cutWord n S) Z)) ≤
      coinAvg (9 / 20) S fun A => hsN (wallCE t α (D ∪ dil A) Z) := by
  induction S using Finset.induction_on with
  | empty =>
    intro D _ _ Z
    have e : cutWord n ∅ = [] := by simp [cutWord]
    rw [coinAvg_empty, e]
    exact le_rfl
  | insert c S hcS ih =>
    intro D hS hD Z
    have hS' := hS.mono (subset_insert c S)
    have hd : Disjoint D S := hD.mono_right (subset_insert c S)
    have hcD : c ∉ D := fun h => disjoint_left.1 hD h (mem_insert_self c S)
    have hd' : Disjoint (D ∪ dil {c}) S := disjoint_union_left.2 ⟨hd, disjoint_left.2 fun x hx hxS => by
      have h1 := hS c (mem_insert_self c S)
      have h2 := hS' x hxS
      simp only [mem_dil, mem_singleton] at hx
      omega⟩
    have e1 : D ∪ insert c S = D ∪ S ∪ {c} := by rw [union_assoc, union_comm S, insert_eq]
    have e2 : D ∪ S ∪ dil {c} = D ∪ dil {c} ∪ S := union_right_comm _ _ _
    have e3 : insert c S = {c} ∪ S := insert_eq c S
    have h1 := hsN_wall_le t α hq (D := D ∪ S) (c := c) (by simp [hcD, hcS]) (chanList t 0 α (cutWord n S) Z)
    rw [← chanList_cutWord_union t α (by rw [← e3]; exact hS.spaced) (disjoint_singleton_left.2 hcS), ← e3, ← e1,
      e2] at h1
    have h2 := ih D hS' hd Z
    have h3 := ih (D ∪ dil {c}) hS' hd' Z
    rw [coinAvg_insert _ hcS]
    have e4 : (fun A => hsN (wallCE t α (D ∪ dil {c} ∪ dil A) Z)) =
        fun A => hsN (wallCE t α (D ∪ dil (insert c A)) Z) := funext fun A => by
      rw [insert_eq, dil_union, union_assoc]
    rw [e4] at h3
    linarith only [h1, h2, h3]

end Layer

end StrongKDesign.BrickWalls

end
