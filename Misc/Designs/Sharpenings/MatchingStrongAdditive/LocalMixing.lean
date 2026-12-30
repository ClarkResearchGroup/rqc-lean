import Designs.Strong.Relative.DegreeDecay.Matchings.PermSpaces
import Designs.Strong.Relative.MatchingDesign
import Misc.Designs.Sharpenings.MatchingStrongAdditive.EntropyDecay
import Misc.Designs.Sharpenings.MatchingStrongAdditive.HarmonicIndex

/-!
# Local mixing of typical states

After a constant number of layers a typical invariant state looks maximally mixed on every set of `b` sites. The relative
entropy to the maximally mixed state is at most `ε n + C`. It is superadditive over `n/b` disjoint sets of `b` sites, and by
invariance all these sets have the same share. Pinsker's inequality gives the claim.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace StrongKDesign.MatchAdd

open StrongDesign MatchWeak

/-! ## Operators on a set of sites, in the picture with forward copies only -/

/-- An operator on the sites of `W` does not change when the other sites are depolarized. -/
theorem depol_compl_of_actsOn {n q p p' : ℕ} (hq : 1 ≤ q) {W : Finset (Fin n)} {F : SecOp n q p p' Unit}
    (hF : ActsOn p p' Unit W F) :
    depol Wᶜ (F.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit)) =
      F.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) := by
  have h1 : ∀ x y : PReg n q (p + p') 0 × Unit, AgreeCells (Finset.univ ×ˢ Wᶜ) x y →
      AgreeOffP p p' Unit W (splitPA n q p p' Unit x) (splitPA n q p p' Unit y) := by
    intro x y h
    have h0 := agreeCells_iff.1 h
    exact ⟨fun i k hk => h0 (Fin.castAdd p' i) k (mem_rows.2 (Finset.mem_compl.2 hk)),
      fun j k hk => h0 (Fin.natAdd p j) k (mem_rows.2 (Finset.mem_compl.2 hk)), Subsingleton.elim _ _⟩
  have h2 : ∀ x y : PReg n q (p + p') 0 × Unit,
      AgreeOffP p p' Unit W (splitPA n q p p' Unit x) (splitPA n q p p' Unit y) →
        AgreeCells (Finset.univ ×ˢ Wᶜ) x y := by
    intro x y h
    have h0 : ∀ (c : Fin (p + p')) (k : Fin n), k ∉ W → x.1.1 c k = y.1.1 c k := by
      intro c
      refine Fin.addCases (fun i => ?_) (fun j => ?_) c
      · exact fun k hk => h.1 i k hk
      · exact fun k hk => h.2.1 j k hk
    exact agreeCells_iff.2 fun c k hk => h0 c k (Finset.mem_compl.1 (mem_rows.1 hk))
  have h3 : ∀ (z : Fin (p + p') → Reg n q) (x : PReg n q (p + p') 0 × Unit),
      AgreeOnP p p' Unit W (splitPA n q p p' Unit (putCells (Finset.univ ×ˢ Wᶜ) z x)) (splitPA n q p p' Unit x) := by
    intro z x
    have h0 : ∀ (c : Fin (p + p')) (k : Fin n), k ∈ W →
        (putCells (Finset.univ ×ˢ Wᶜ) z x).1.1 c k = x.1.1 c k := fun c k hk =>
      putCells_notMem z x fun h => Finset.mem_compl.1 (mem_rows.1 h) hk
    exact ⟨fun i k hk => h0 (Fin.castAdd p' i) k hk, fun j k hk => h0 (Fin.natAdd p j) k hk⟩
  have hid : IdOn (Finset.univ ×ˢ Wᶜ) (F.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit)) := by
    refine ⟨fun x y hn => ?_, fun z x y hxy => ?_⟩
    · by_contra h
      exact hn (h2 x y (hF.supp (splitPA n q p p' Unit x) (splitPA n q p p' Unit y) h))
    · exact hF.dep (splitPA n q p p' Unit (putCells (Finset.univ ×ˢ Wᶜ) z x))
        (splitPA n q p p' Unit (putCells (Finset.univ ×ˢ Wᶜ) z y)) (splitPA n q p p' Unit x) (splitPA n q p p' Unit y)
        (h1 _ _ (agreeCells_put _ z x y)) (h1 x y hxy) (h3 z x) (h3 z y)
  exact hid.depolC_eq hq

/-- The maximally mixed state in another basis. -/
theorem mixId_one_submatrix {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (τ : Matrix ι ι ℂ) (τ' : Matrix κ κ ℂ) : (Rqc.mixId 1 τ).submatrix e e = Rqc.mixId 1 τ' := by
  rw [mixId_one_eq, mixId_one_eq, Fintype.card_congr e]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases h : i = j
  · rw [h, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun h' => h (e.injective h')]

/-- A state with all sites depolarized is the maximally mixed state. -/
theorem depol_univ_eq_mixId {n q t : ℕ} (hq : 1 ≤ q) {τ : SecOp n q t 0 Unit} (h1 : τ.trace = 1) :
    depol Finset.univ τ = Rqc.mixId 1 τ := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, depol Finset.univ τ = c • (1 : SecOp n q t 0 Unit) := ⟨_, Ops.depol_univ_eq τ⟩
  have h2 : c * (Fintype.card (PReg n q t 0 × Unit) : ℂ) = 1 := by
    have h := (isCondExp_depol (α := Unit) hq (Finset.univ : Finset (Fin n))).trace τ
    rw [hc, h1, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at h
    exact h
  have h3 : c = ((1 / (Fintype.card (PReg n q t 0 × Unit) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    exact eq_div_of_mul_eq (right_ne_zero_of_mul_eq_one h2) h2
  rw [hc, mixId_one_eq, h3]
  ext x y
  rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- **Disjoint sets share the relative entropy.** The `M` disjoint sets `V i` are images of `W` under relabellings that keep
`τ`. Then `M` times the relative entropy of `τ` on `W` is at most the relative entropy of `τ`. -/
theorem mul_Drel_depol_compl_le {n q t M : ℕ} (hq : 1 ≤ q) {τ : SecOp n q t 0 Unit} (hτ : τ.PosDef)
    (hτ1 : τ.trace.re = 1) (hinv : ∀ σ : Equiv.Perm (Fin n), τ.submatrix (siteEqv σ) (siteEqv σ) = τ)
    {W : Finset (Fin n)} (V : ℕ → Finset (Fin n)) (g : ℕ → Equiv.Perm (Fin n)) (hV : ∀ i < M, ∀ k, g i k ∈ V i ↔ k ∈ W)
    (hdis : ∀ i < M, ∀ j < i, Disjoint (V j) (V i)) :
    (M : ℝ) * Rqc.Drel (depol Wᶜ τ) (depol Finset.univ τ) ≤ Rqc.Drel τ (depol Finset.univ τ) := by
  have hE : ∀ U : Finset (Fin n), Rqc.IsCondExp (depol (q := q) (t := t) (α := Unit) U) := fun U => isCondExp_depol hq U
  have htr : ∀ U : Finset (Fin n), (depol U τ).trace.re = 1 := fun U => by rw [(hE U).trace]; exact hτ1
  -- the share of `V i`
  have hshare : ∀ i < M, Rqc.Drel (depol Wᶜ τ) (depol Finset.univ τ) ≤
      Rqc.Drel (depol (V i)ᶜ τ) (depol Finset.univ τ) := by
    intro i hi
    have hmem : ∀ k, (g i).symm k ∈ Wᶜ ↔ k ∈ (V i)ᶜ := by
      intro k
      have h := hV i hi ((g i).symm k)
      rw [Equiv.apply_symm_apply] at h
      rw [Finset.mem_compl, Finset.mem_compl]
      exact not_congr h.symm
    have hmem' : ∀ k, (g i).symm k ∈ (Finset.univ : Finset (Fin n)) ↔ k ∈ (Finset.univ : Finset (Fin n)) := fun k =>
      ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩
    have e1 : (depol (V i)ᶜ τ).submatrix (siteEqv (g i).symm) (siteEqv (g i).symm) = depol Wᶜ τ := by
      ext x y
      rw [Matrix.submatrix_apply, depol_siteEqv hmem τ x y, hinv]
    have e2 : (depol Finset.univ τ).submatrix (siteEqv (g i).symm) (siteEqv (g i).symm) = depol Finset.univ τ := by
      ext x y
      rw [Matrix.submatrix_apply, depol_siteEqv hmem' τ x y, hinv]
    have h := Rqc.Drel_submatrix_le (siteEqv (g i).symm) ((hE (V i)ᶜ).posDef hτ) ((hE Finset.univ).posDef hτ)
    rw [e1, e2] at h
    exact h
  -- the sets are depolarized one after another
  have key : ∀ j : ℕ, j ≤ M → ∃ U : Finset (Fin n), (∀ i < M, j ≤ i → Disjoint U (V i)) ∧
      (j : ℝ) * Rqc.Drel (depol Wᶜ τ) (depol Finset.univ τ) + Rqc.Drel (depol U τ) (depol Finset.univ τ) ≤
        Rqc.Drel τ (depol Finset.univ τ) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, fun i _ _ => Finset.disjoint_empty_left _, ?_⟩
      have h0 : depol (∅ : Finset (Fin n)) τ = τ := by
        have h1 : (Finset.univ : Finset (Fin t)) ×ˢ (∅ : Finset (Fin n)) = ∅ := by
          ext x
          simp
        show depolC ((Finset.univ : Finset (Fin t)) ×ˢ (∅ : Finset (Fin n))) τ = τ
        rw [h1]
        exact depolC_empty hq τ
      rw [h0, Nat.cast_zero, zero_mul, zero_add]
    | succ j ih =>
      intro hj
      obtain ⟨U, hU, hle⟩ := ih (by omega)
      have hjM : j < M := by omega
      refine ⟨V j ∪ U, fun i hi hji => Finset.disjoint_union_left.2 ⟨hdis i hi j (by omega), hU i hi (by omega)⟩, ?_⟩
      -- the chain rule for the set `V j`
      have hchain := (hE (V j)).Drel_chain' (depol U τ) (depol Finset.univ τ)
      have a1 : depol (V j) (depol Finset.univ τ) = depol Finset.univ τ := by
        rw [depol_depol hq, Finset.union_eq_right.2 (Finset.subset_univ (V j))]
      rw [a1, depol_depol hq (V j) U τ] at hchain
      -- data processing for the other sites
      have hdp := (hE (V j)ᶜ).Drel_le ((hE U).posDef hτ) ((hE (V j ∪ U)).posDef hτ)
      have hsub : U ⊆ (V j)ᶜ := fun x hx =>
        Finset.mem_compl.2 fun hx' => Finset.disjoint_left.1 (hU j hjM le_rfl) hx hx'
      have a2 : (V j)ᶜ ∪ (V j ∪ U) = Finset.univ := by
        refine Finset.eq_univ_of_forall fun x => ?_
        by_cases hx : x ∈ V j
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
        · exact Finset.mem_union_left _ (Finset.mem_compl.2 hx)
      rw [depol_depol hq (V j)ᶜ U τ, Finset.union_eq_left.2 hsub, depol_depol hq (V j)ᶜ (V j ∪ U) τ, a2] at hdp
      have hs := hshare j hjM
      have e3 : (((j + 1 : ℕ) : ℝ)) * Rqc.Drel (depol Wᶜ τ) (depol Finset.univ τ) =
          (j : ℝ) * Rqc.Drel (depol Wᶜ τ) (depol Finset.univ τ) + Rqc.Drel (depol Wᶜ τ) (depol Finset.univ τ) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [e3]
      linarith only [hle, hchain, hdp, hs]
  obtain ⟨U, -, hle⟩ := key M le_rfl
  have h0 : 0 ≤ Rqc.Drel (depol U τ) (depol Finset.univ τ) :=
    Rqc.Drel_nonneg ((hE U).posDef hτ).posSemidef ((hE Finset.univ).posDef hτ) (htr U) (htr Finset.univ)
  linarith only [hle, h0]

/-- Relabellings that move a set of `b` sites to disjoint sets. -/
theorem exists_disjoint_images {n b M : ℕ} (hbM : b * M ≤ n) {W : Finset (Fin n)} (hW : W.card = b) :
    ∃ (V : ℕ → Finset (Fin n)) (g : ℕ → Equiv.Perm (Fin n)), (∀ i < M, ∀ k, g i k ∈ V i ↔ k ∈ W) ∧
      ∀ i < M, ∀ j < i, Disjoint (V j) (V i) := by
  let e : {x // x ∈ W} ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW])
  have hlt : ∀ i < M, ∀ a : Fin b, i * b + a.val < n := by
    intro i hi a
    have h1 : (i + 1) * b ≤ M * b := Nat.mul_le_mul_right b hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm b M] at hbM
    have h2 := a.isLt
    omega
  have hg : ∀ i : ℕ, ∃ g : Equiv.Perm (Fin n), i < M → ∀ a : Fin b, (g (e.symm a).1).val = i * b + a.val := by
    intro i
    by_cases hi : i < M
    · have hu : Function.Injective fun a : Fin b => ((e.symm a).1 : Fin n) := fun a a' h =>
        e.symm.injective (Subtype.ext h)
      have hu' : Function.Injective fun a : Fin b => (⟨i * b + a.val, hlt i hi a⟩ : Fin n) := by
        intro a a' h
        have h1 : i * b + a.val = i * b + a'.val := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel h1)
      obtain ⟨g, hg⟩ := PermSpaces.exists_perm_apply_eq hu hu'
      exact ⟨g, fun _ a => congrArg Fin.val (hg a)⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose g hg using hg
  refine ⟨fun i => W.map (g i).toEmbedding, g, fun i _ k => ?_, fun i hi j hj => ?_⟩
  · show g i k ∈ W.map (g i).toEmbedding ↔ k ∈ W
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  · have hval : ∀ l < M, ∀ x ∈ W.map (g l).toEmbedding, ∃ a : Fin b, x.val = l * b + a.val := by
      intro l hl x hx
      have hx' : (g l).symm x ∈ W := Finset.mem_map_equiv.1 hx
      refine ⟨e ⟨(g l).symm x, hx'⟩, ?_⟩
      have h := hg l hl (e ⟨(g l).symm x, hx'⟩)
      rw [Equiv.symm_apply_apply] at h
      have h' : (g l) ((g l).symm x) = x := Equiv.apply_symm_apply _ _
      exact (congrArg Fin.val h').symm.trans h
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha⟩ := hval j (hj.trans hi) x hx
    obtain ⟨a', ha'⟩ := hval i hi x hx'
    have h1 : (j + 1) * b ≤ i * b := Nat.mul_le_mul_right b hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 := a.isLt
    omega

/-! ## The two theorems -/

/-- **Blocks of an invariant state.** An effect `F` on `|W| ≤ b` sites sees at most the share `b/n` of the relative entropy
`D` to the maximally mixed state. -/
theorem re_trace_local_le {n q p p' b : ℕ} (hq : 1 ≤ q) (hb : 1 ≤ b) (hbn : 2 * b ≤ n) {τ : SecOp n q p p' Unit}
    (hτ : τ.PosDef) (hτ1 : τ.trace.re = 1) (hinv : SiteInv τ) {D : ℝ} (hD : Rqc.Drel τ (Rqc.mixId 1 τ) ≤ D)
    {W : Finset (Fin n)} (hW : W.card ≤ b) {F : SecOp n q p p' Unit} (hF : ActsOn p p' Unit W F) (hF0 : F.PosSemidef)
    (hF1 : (1 - F).PosSemidef) :
    (F * τ).trace.re ≤ F.trace.re / Fintype.card (PReg n q p p' × Unit) + √(2 * D * b / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨M, R, hMR, hR⟩ : ∃ M R : ℕ, b * M + R = n ∧ R < b := ⟨n / b, n % b, Nat.div_add_mod n b, Nat.mod_lt n hb⟩
  -- a set of exactly `b` sites
  obtain ⟨W₀, hW₀, -, hcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ W) hW
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨V, g, hV, hdis⟩ := exists_disjoint_images (M := M) (by omega) hcard
  -- all copies as forward copies
  obtain ⟨τ', hτ'⟩ : ∃ τ' : SecOp n q (p + p') 0 Unit,
      τ' = τ.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : SecOp n q (p + p') 0 Unit,
      F' = F.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) := ⟨_, rfl⟩
  have hpd : τ'.PosDef := by
    rw [hτ']
    exact hτ.submatrix (splitPA n q p p' Unit).injective
  have htrc : τ'.trace = 1 := by
    have h1 : τ'.trace = τ.trace := by
      rw [hτ']
      exact Rqc.trace_submatrix_equiv τ (splitPA n q p p' Unit)
    have h2 := (Complex.nonneg_iff.1 hpd.posSemidef.trace_nonneg).2
    refine Complex.ext ?_ ?_
    · rw [h1, hτ1, Complex.one_re]
    · rw [← h2, Complex.one_im]
  have htr1 : τ'.trace.re = 1 := by rw [htrc, Complex.one_re]
  have hinv' : ∀ σ : Equiv.Perm (Fin n), τ'.submatrix (siteEqv σ) (siteEqv σ) = τ' := by
    intro σ
    rw [hτ']
    ext x y
    exact congrFun (congrFun (hinv σ) (splitPA n q p p' Unit x)) (splitPA n q p p' Unit y)
  have hω : depol Finset.univ τ' = Rqc.mixId 1 τ' := depol_univ_eq_mixId hq htrc
  have hpdω : (Rqc.mixId 1 τ').PosDef := Rqc.posDef_mixId hpd.posSemidef htr1 one_pos le_rfl
  have hDrel : Rqc.Drel τ' (Rqc.mixId 1 τ') ≤ D := by
    have h1 : (Rqc.mixId 1 τ).PosDef := Rqc.posDef_mixId hτ.posSemidef hτ1 one_pos le_rfl
    have h2 := Rqc.Drel_submatrix_le (splitPA n q p p' Unit) hτ h1
    rw [mixId_one_submatrix (splitPA n q p p' Unit) τ τ', ← hτ'] at h2
    exact h2.trans hD
  -- the share of the block
  have hE : Rqc.IsCondExp (depol (q := q) (t := p + p') (α := Unit) W₀ᶜ) := isCondExp_depol hq _
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Rqc.Drel (depol W₀ᶜ τ') (Rqc.mixId 1 τ') := ⟨_, rfl⟩
  have hρ : depol W₀ᶜ τ' ∈ Rqc.stateSet (PReg n q (p + p') 0 × Unit) :=
    ⟨(hE.posDef hpd).posSemidef, by rw [hE.trace]; exact htr1⟩
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact Rqc.Drel_nonneg hρ.1 hpdω hρ.2 (Rqc.re_trace_mixId htr1 1)
  have hMd : (M : ℝ) * d ≤ D := by
    have h := mul_Drel_depol_compl_le hq hpd htr1 hinv' V g hV hdis
    rw [hω, ← hd] at h
    exact h.trans hDrel
  -- the effect sees only the block
  have hfixW : depol Wᶜ F' = F' := by
    rw [hF']
    exact depol_compl_of_actsOn hq hF
  have hfix : depol W₀ᶜ F' = F' := by
    have h := depol_depol hq W₀ᶜ Wᶜ F'
    rw [hfixW, Finset.union_eq_right.2 (Finset.compl_subset_compl.2 hW₀), hfixW] at h
    exact h
  have hFτ : (F' * depol W₀ᶜ τ').trace = (F * τ).trace := by
    rw [← hE.trace_mul, hfix, hF', hτ', submatrix_mul_equiv]
    exact Rqc.trace_submatrix_equiv (F * τ) (splitPA n q p p' Unit)
  have hFω : (F' * Rqc.mixId 1 τ').trace.re = F.trace.re / Fintype.card (PReg n q p p' × Unit) := by
    have h1 : F'.trace = F.trace := by
      rw [hF']
      exact Rqc.trace_submatrix_equiv F (splitPA n q p p' Unit)
    rw [mixId_one_eq, Fintype.card_congr (splitPA n q p p' Unit), Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      Complex.smul_re, smul_eq_mul, h1, one_div, inv_mul_eq_div]
  have hF'0 : F'.PosSemidef := by
    rw [hF']
    exact hF0.submatrix _
  have hF'1 : (1 - F').PosSemidef := by
    have h0 : (1 - F).submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) =
        (1 : SecOp n q p p' Unit).submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) -
          F.submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) := rfl
    have h1 : (1 - F).submatrix (splitPA n q p p' Unit) (splitPA n q p p' Unit) = 1 - F' := by
      rw [h0, Matrix.submatrix_one_equiv, ← hF']
    rw [← h1]
    exact hF1.submatrix _
  have hpin := Rqc.abs_re_trace_mul_sub_le_sqrt_Drel hρ hpdω (Rqc.re_trace_mixId htr1 1) hF'0 hF'1
  rw [hFτ, hFω, ← hd] at hpin
  have hsqrt : √(d / 2) ≤ √(2 * D * b / n) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hn]
    have hnM : (n : ℝ) ≤ 2 * ((b : ℝ) * M) := by
      have h : n ≤ 2 * (b * M) := by omega
      have h' : ((n : ℕ) : ℝ) ≤ ((2 * (b * M) : ℕ) : ℝ) := Nat.cast_le.2 h
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h'
      exact h'
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h1 : d * n ≤ d * (2 * ((b : ℝ) * M)) := mul_le_mul_of_nonneg_left hnM hd0
    have h2 : (b : ℝ) * (M * d) ≤ b * D := mul_le_mul_of_nonneg_left hMd hb0
    have h3 : 0 ≤ (b : ℝ) * (M * d) := mul_nonneg hb0 (mul_nonneg (Nat.cast_nonneg M) hd0)
    have e1 : d * (2 * ((b : ℝ) * M)) = 2 * (b * (M * d)) := by ring
    have e2 : d / 2 * n = d * n / 2 := by ring
    have e3 : 2 * D * b = 2 * (b * D) := by ring
    rw [e2, e3]
    linarith only [h1, h2, h3, e1]
  have hle := (abs_le.1 hpin).2
  linarith only [hle, hsqrt]

/-- The averaged channel keeps the maximally mixed part. -/
theorem matchOut_mixId {n q p p' : ℕ} (T : ℕ) (s : ℝ) (ρ : SecOp n q p p' Unit) :
    matchOut p p' Unit n T (Rqc.mixId s ρ) = Rqc.mixId s (matchOut p p' Unit n T ρ) := by
  have h1 : matchOut p p' Unit n T (1 : SecOp n q p p' Unit) = 1 := by
    have h := matchOut_haarCE (n := n) (q := q) p p' Unit T 1
    rw [(isCondExp_haarCE (n := n) (q := q) p p' Unit).map_one] at h
    exact h
  unfold Rqc.mixId
  rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, h1]

theorem siteInv_mixId {n q p p' : ℕ} (s : ℝ) {A : SecOp n q p p' Unit} (hA : SiteInv A) : SiteInv (Rqc.mixId s A) := by
  intro ν
  ext x y
  have h := congrFun (congrFun (hA ν) x) y
  rw [siteShift_apply] at h
  have h1 : (1 : SecOp n q p p' Unit) (siteEquiv n q p p' Unit ν x) (siteEquiv n q p p' Unit ν y) =
      (1 : SecOp n q p p' Unit) x y := by
    by_cases hxy : x = y
    · rw [hxy, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hxy, Matrix.one_apply_ne fun h' => hxy ((siteEquiv n q p p' Unit ν).injective h')]
  rw [siteShift_apply]
  unfold Rqc.mixId
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h, h1, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply]

/-- The numbers in the proof of `exists_local_mixing`. -/
theorem sqrt_share_le {κ B C n : ℝ} (hκ : 0 < κ) (hB : 0 < B) (hn : 0 < n) (hnC : 16 * |C| * B / κ ^ 2 ≤ n) :
    √(2 * (κ ^ 2 / (16 * B) * n + C) * B / n) ≤ κ / 2 := by
  refine Real.sqrt_le_iff.2 ⟨by linarith only [hκ], ?_⟩
  have h1 : 16 * |C| * B ≤ n * κ ^ 2 := (div_le_iff₀ (by positivity)).1 hnC
  have h2 : C * B ≤ |C| * B := mul_le_mul_of_nonneg_right (le_abs_self C) hB.le
  have h3 : 2 * (κ ^ 2 / (16 * B) * n + C) * B = κ ^ 2 * n / 8 + 2 * (C * B) := by
    have h5 : κ ^ 2 / (16 * B) * (16 * B) = κ ^ 2 := div_mul_cancel₀ _ (by positivity)
    have h6 : 2 * (κ ^ 2 / (16 * B) * n + C) * B = κ ^ 2 / (16 * B) * (16 * B) * n / 8 + 2 * (C * B) := by ring
    rw [h6, h5]
  rw [div_le_iff₀ hn, h3]
  have h4 : (κ / 2) ^ 2 * n = κ ^ 2 * n / 4 := by ring
  rw [h4]
  linarith only [h1, h2]

/-- Local mixing of a state. -/
theorem exists_local_mixing_state {q : ℕ} (hq : 2 ≤ q) (r r' b : ℕ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ m n₀ : ℕ,
    ∀ (n : ℕ) (ρ : SecOp n q (r + 1) (r' + 1) Unit), n₀ ≤ n → Even n →
      ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) → SiteInv ρ → Typ (δ * n) ρ →
      ∀ (W : Finset (Fin n)) (F : SecOp n q (r + 1) (r' + 1) Unit), W.card ≤ b → ActsOn (r + 1) (r' + 1) Unit W F →
        F.PosSemidef → (1 - F).PosSemidef →
          (F * matchOut (r + 1) (r' + 1) Unit n m ρ).trace.re ≤
            F.trace.re / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) + κ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((b + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    exact Nat.cast_pos.2 (Nat.succ_pos b)
  obtain ⟨C, n₁, hC⟩ := exists_Drel_haarCE_mixed_le hq r r'
  obtain ⟨m, n₂, s₁, hs0, hs1, hm⟩ := exists_Drel_matchOut_le hq r r' hδ (show 0 < κ ^ 2 / (16 * B) by positivity)
  refine ⟨m, n₁ + n₂ + ⌈16 * |C| * B / κ ^ 2⌉₊ + 2 * (b + 1), ?_⟩
  intro n ρ hn₀ heven hρ hinv htyp W F hW hF hF0 hF1
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hnC : 16 * |C| * B / κ ^ 2 ≤ n := by
    have h1 : ⌈16 * |C| * B / κ ^ 2⌉₊ ≤ n := by omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 h1)
  -- a little of the maximally mixed state is added
  obtain ⟨s, hs, hss₁, hsκ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ s₁ ∧ s ≤ κ / 2 :=
    ⟨min s₁ (κ / 2), lt_min hs0 (by linarith only [hκ]), min_le_left _ _, min_le_right _ _⟩
  have hs1' : s ≤ 1 := hss₁.trans hs1
  have hharm : (1 - pairProj (n := n) (q := q) r r' Unit) * ρ = ρ :=
    harm_of_typ (by omega) (mul_nonneg hδ.le hnpos.le) htyp
  obtain ⟨A, hA⟩ : ∃ A : SecOp n q (r + 1) (r' + 1) Unit, A = matchOut (r + 1) (r' + 1) Unit n m ρ := ⟨_, rfl⟩
  have hAst : A ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) := by
    rw [hA]
    exact matchOut_mem_stateSet (r + 1) (r' + 1) Unit m hρ
  have hAinv : SiteInv A := by
    intro ν
    rw [hA, ← matchOut_siteShift, hinv ν]
  obtain ⟨τ, hτ⟩ : ∃ τ : SecOp n q (r + 1) (r' + 1) Unit, τ = Rqc.mixId s A := ⟨_, rfl⟩
  have hτ' : matchOut (r + 1) (r' + 1) Unit n m (Rqc.mixId s ρ) = τ := by rw [matchOut_mixId, ← hA, ← hτ]
  have hτpd : τ.PosDef := by
    rw [hτ]
    exact Rqc.posDef_mixId hAst.1 hAst.2 hs hs1'
  have hτ1 : τ.trace.re = 1 := by
    rw [hτ]
    exact Rqc.re_trace_mixId hAst.2 s
  have hτinv : SiteInv τ := by
    rw [hτ]
    exact siteInv_mixId s hAinv
  -- the relative entropy to the maximally mixed state
  have hμ : Rqc.mixId 1 ρ = Rqc.mixId 1 τ := by rw [mixId_one_eq, mixId_one_eq]
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) Unit
  have hμE : haarCE (r + 1) (r' + 1) Unit (Rqc.mixId 1 τ) = Rqc.mixId 1 τ := by
    rw [mixId_one_eq, LinearMap.map_smul_of_tower, hE.map_one]
  have hD : Rqc.Drel τ (Rqc.mixId 1 τ) ≤ κ ^ 2 / (16 * B) * n + C := by
    have hchain := hE.Drel_chain' τ (Rqc.mixId 1 τ)
    have hH : haarCE (r + 1) (r' + 1) Unit τ = haarCE (r + 1) (r' + 1) Unit (Rqc.mixId s ρ) := by
      rw [← hτ', haarCE_matchOut]
    rw [hμE, hH] at hchain
    have h1 := hm n ρ s (by omega) heven hρ hinv htyp hs hss₁
    rw [hτ'] at h1
    have h2 := hC n ρ s (by omega) hρ hharm hs hs1'
    rw [hμ] at h2
    rw [hchain]
    exact add_le_add h1 h2
  have hloc := re_trace_local_le (b := b + 1) (by omega) (by omega) (by omega) hτpd hτ1 hτinv hD
    (hW.trans (Nat.le_succ b)) hF hF0 hF1
  rw [← hB] at hloc
  have hsq := sqrt_share_le hκ hB0 hnpos hnC
  -- the added part is removed
  have hexp : (F * τ).trace.re = (1 - s) * (F * A).trace.re +
      s / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) * F.trace.re := by
    rw [hτ]
    unfold Rqc.mixId
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  have hFtr : 0 ≤ F.trace.re := (Complex.nonneg_iff.1 hF0.trace_nonneg).1
  have h0 : 0 ≤ s / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) * F.trace.re :=
    mul_nonneg (div_nonneg hs.le (Nat.cast_nonneg _)) hFtr
  have hFA : (F * A).trace.re ≤ 1 := by
    have h1 := Rqc.re_trace_mul_nonneg hF1 hAst.1
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hAst.2] at h1
    linarith only [h1]
  have h5 : s * (F * A).trace.re ≤ s := mul_le_of_le_one_right hs.le hFA
  have h6 : (1 - s) * (F * A).trace.re = (F * A).trace.re - s * (F * A).trace.re := by ring
  rw [hexp, h6] at hloc
  rw [← hA]
  linarith only [hloc, hsq, h0, h5, hsκ]

/-- **Local mixing.** -/
theorem exists_local_mixing {q : ℕ} (hq : 2 ≤ q) (r r' b : ℕ) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) : ∃ m n₀ : ℕ,
    ∀ (n : ℕ) (y : SecOp n q (r + 1) (r' + 1) Unit), n₀ ≤ n → Even n → y.PosSemidef → SiteInv y → Typ (δ * n) y →
      ∀ (W : Finset (Fin n)) (F : SecOp n q (r + 1) (r' + 1) Unit), W.card ≤ b → ActsOn (r + 1) (r' + 1) Unit W F →
        F.PosSemidef → (1 - F).PosSemidef →
          (F * matchOut (r + 1) (r' + 1) Unit n m y).trace.re ≤
            (F.trace.re / Fintype.card (PReg n q (r + 1) (r' + 1) × Unit) + κ) * y.trace.re := by
  obtain ⟨m, n₀, h⟩ := exists_local_mixing_state hq r r' b hδ hκ
  refine ⟨m, n₀, ?_⟩
  intro n y hn heven hy hinv htyp W F hW hF hF0 hF1
  have ht := Complex.nonneg_iff.1 hy.trace_nonneg
  rcases ht.1.eq_or_lt with h0 | h0
  · have hy0 : y = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hy).1 (Complex.ext h0.symm ht.2.symm)
    rw [hy0, map_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero]
  · obtain ⟨T, hT⟩ : ∃ T : ℝ, T = y.trace.re := ⟨_, rfl⟩
    rw [← hT] at h0 ⊢
    obtain ⟨ρ, hρ⟩ : ∃ ρ : SecOp n q (r + 1) (r' + 1) Unit, ρ = T⁻¹ • y := ⟨_, rfl⟩
    have hyρ : y = T • ρ := by rw [hρ, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    have hst : ρ ∈ Rqc.stateSet (PReg n q (r + 1) (r' + 1) × Unit) := by
      rw [hρ]
      refine ⟨hy.smul (inv_nonneg.2 h0.le), ?_⟩
      rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul, ← hT, inv_mul_cancel₀ h0.ne']
    have hinvρ : SiteInv ρ := by
      intro ν
      have h1 : siteShift ν (T⁻¹ • y) = T⁻¹ • siteShift ν y := rfl
      rw [hρ, h1, hinv ν]
    have htypρ : Typ (δ * n) ρ := by
      intro V i j hV
      rw [hρ, Matrix.mul_smul, htyp V i j hV, smul_zero]
    have hmain := h n ρ hn heven hst hinvρ htypρ W F hW hF hF0 hF1
    rw [hyρ, LinearMap.map_smul_of_tower, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_comm T]
    exact mul_le_mul_of_nonneg_right hmain h0.le

end StrongKDesign.MatchAdd

end
