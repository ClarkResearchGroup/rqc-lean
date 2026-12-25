import Designs.Weak.Relative.HigherMoments.Merging.PathPair

/-!
# Relative-error `k`-designs: the gap of a gate between two blocks

A gate `e` joins two disjoint blocks `A` and `B`. Its twirl contracts the squared Hilbert-Schmidt norm by `1 - c` on
matrices that are fixed by the twirls of `A` and `B` and killed by the twirl of `A ∪ B`. This file proves a value of `c`
that depends neither on the number of copies nor on the sizes of the blocks: `9/25` in general, and `103/200` if one of
the blocks is a single site.

## Main results

* `threeCE_le`: a bound `‖P V‖² ≤ c / (1 - s) ‖V‖²` for six conditional expectations with nested ranges;
* `siteGap_two`, `siteGap_three`, `siteGap_le`: for qubits, the contraction factors `1/4`, `1/3` and `97/200` for a gate
  between a single site and a block of two sites, of three sites, and of any size;
* **`pairGapAt_mergeP`**: the gap `mergeP` for all `q ≥ 2`.

**Proof idea.** The brickwork norm `2 q / (q² + 1)` gives the factor `16/25` for `q = 2` and `9/25` for `q ≥ 3`
(`hsN_gateCE_le_of_brickworkBound`). For qubits and a single site `y` this is improved by induction on the size of the
block `A`. Let the gate act on `x ∈ A` and `y`, and let `X ⊆ A` be a set of three sites that contains `x` (of two
sites if `|A| = 3`). The norm of `P = E_{x,y}` is controlled by two smaller problems: the same gate against the block
`X`, with factor `c`, and the block `X` against `A ∖ {x}`, with factor `s`. In the induction step `c = 1/3`
(`siteGap_three`) and `s = 16/25 · 97/200`, where `97/200` is the induction hypothesis and `16/25` comes from the
brickwork norm. Then `c / (1 - s) ≤ 97/200`.
-/

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

/-! ## Six conditional expectations with nested ranges -/

section Six

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E G J P Q R : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (hE : Rqc.IsCondExp E) (hG : Rqc.IsCondExp G) (hJ : Rqc.IsCondExp J) (hP : Rqc.IsCondExp P) (hR : Rqc.IsCondExp R)
  (hQE : ∀ X, Q (E X) = E X) (hRE : ∀ X, R (E X) = E X) (hRJ : ∀ X, R (J X) = J X) (hPJ : ∀ X, P (J X) = J X)
  (hEG : ∀ X, E (G X) = G X) (hPG : ∀ X, P (G X) = G X) (hPQ : ∀ X, P (Q X) = Q (P X))
  {c s : ℝ} (hc : ∀ U, R U = U → J U = 0 → hsN (P U) ≤ c * hsN U)
  (hs : ∀ U, Q U = U → E U = 0 → hsN (R U) ≤ s * hsN U)
include hE hG hJ hP hR hQE hRE hRJ hPJ hEG hPG hPQ hc hs

/-- One step of the improvement: a bound `‖P V‖² ≤ Λ ‖V‖²` for all `V` with `E V = V` and `G V = 0` implies a bound with
the constant `c / (c + (1 - s) (1 - Λ))`. -/
theorem threeCE_improve (hc1 : c < 1) (hs1 : s < 1) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ V, E V = V → G V = 0 → hsN (P V) ≤ Λ * hsN V) {V : Matrix ι ι ℂ} (hEV : E V = V) (hGV : G V = 0) :
    (c + (1 - s) * (1 - Λ)) * hsN (P V) ≤ c * hsN V := by
  have hRV : R V = V := by rw [← hEV, hRE]
  have hQV : Q V = V := by rw [← hEV, hQE]
  have hQw : Q (P V) = P V := by rw [← hPQ, hQV]
  -- the part of `P V` outside the range of `R`
  have h1 : (1 - s) * hsN (P V - E (P V)) ≤ hsN (P V - R (P V)) := by
    have a := hs (P V - E (P V)) (by rw [map_sub, hQw, hQE]) (by rw [map_sub, hE.idem, sub_self])
    have b := hsN_pythagoras hR (P V - E (P V))
    have e : P V - E (P V) - R (P V - E (P V)) = P V - R (P V) := by
      rw [map_sub, hRE]
      abel
    rw [e] at b
    linarith only [a, b]
  have h2 : hsN (P V - R (P V)) ≤ c * hsN (V - P V) := by
    obtain ⟨V', hV'⟩ : ∃ V', V' = V - J V := ⟨_, rfl⟩
    have e1 : V' - P V' = V - P V := by
      rw [hV', map_sub, hPJ]
      abel
    have hRV' : R V' = V' := by rw [hV', map_sub, hRV, hRJ]
    have a := hc V' hRV' (by rw [hV', map_sub, hJ.idem, sub_self])
    have b := hsN_pythagoras hP V'
    have d := hsN_pythagoras hR (V - P V)
    have e2 : V - P V - R (V - P V) = -(P V - R (P V)) := by
      rw [map_sub, hRV]
      abel
    rw [e1] at b
    rw [e2, hsN_neg] at d
    have f : (V'ᴴ * R (V - P V)).trace.re = hsN (V - P V) := by
      rw [← hR.trace_mul, hR.map_conjTranspose, hRV', ← e1]
      exact hsF_eq hP V'
    have hc1' : 0 < 1 - c := sub_pos.2 hc1
    have g := hsN_le_of_re_trace_eq (κ := (1 - c)⁻¹) (inv_nonneg.2 hc1'.le) f (by
      rw [inv_mul_eq_div, le_div_iff₀ hc1']
      linarith only [a, b])
    rw [inv_mul_eq_div, le_div_iff₀ hc1'] at g
    linarith only [g, d]
  have h3 : hsN (E (P V)) ≤ Λ * hsN (P V) := by
    have hGu : G (E (P V)) = 0 := by
      rw [hE.comp_eq_of_comp_eq hG hEG, hP.comp_eq_of_comp_eq hG hPG, hGV]
    refine hsN_le_of_re_trace_eq hΛ0 (congrArg Complex.re ?_) (hΛ (E (P V)) (hE.idem _) hGu)
    rw [← hP.map_conjTranspose, hP.trace_mul, hP.idem, ← hE.map_conjTranspose, hE.trace_mul, hE.trace_mul, hE.idem]
  have h4 := hsN_pythagoras hE (P V)
  have h5 := hsN_pythagoras hP V
  have h6 := mul_le_mul_of_nonneg_left (show (1 - Λ) * hsN (P V) ≤ hsN (P V - E (P V)) by linarith only [h3, h4])
    (sub_nonneg.2 hs1.le)
  rw [h5]
  linarith only [h1, h2, h6]

/-- **The bound from two smaller problems.** Let `c + s < 1`. If some bound `‖P V‖² ≤ Λ₀ ‖V‖²` with `Λ₀ < 1` holds for
all `V` with `E V = V` and `G V = 0`, then `‖P V‖² ≤ c / (1 - s) ‖V‖²` holds for these `V`. -/
theorem threeCE_le (hc0 : 0 < c) (hs0 : 0 ≤ s) (hcs : c + s < 1) {Λ₀ : ℝ} (hΛ₀ : Λ₀ < 1)
    (h0 : ∀ V, E V = V → G V = 0 → hsN (P V) ≤ Λ₀ * hsN V) {V : Matrix ι ι ℂ} (hEV : E V = V) (hGV : G V = 0) :
    hsN (P V) ≤ c / (1 - s) * hsN V := by
  have hs1 : 0 < 1 - s := by linarith only [hc0, hcs]
  obtain ⟨d, hd⟩ : ∃ d, d = c / (1 - s) := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ div_pos hc0 hs1
  have hd1 : d < 1 := hd ▸ (div_lt_one hs1).2 (by linarith only [hcs])
  have hcd : c = d * (1 - s) := by rw [hd, div_mul_cancel₀ c hs1.ne']
  rw [← hd]
  -- the smallest valid constant that is at least `d`
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ Λ, Λ ∈ S ↔ d ≤ Λ ∧ ∀ V, E V = V → G V = 0 → hsN (P V) ≤ Λ * hsN V :=
    ⟨{Λ | d ≤ Λ ∧ ∀ V, E V = V → G V = 0 → hsN (P V) ≤ Λ * hsN V}, fun _ => Iff.rfl⟩
  have hne : max d Λ₀ ∈ S := (hS _).2 ⟨le_max_left _ _, fun V h₁ h₂ =>
    (h0 V h₁ h₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hsN_nonneg V))⟩
  have hbdd : BddBelow S := ⟨d, fun Λ h => ((hS Λ).1 h).1⟩
  obtain ⟨m, hm⟩ : ∃ m, m = sInf S := ⟨_, rfl⟩
  have hm1 : m < 1 := hm ▸ (csInf_le hbdd hne).trans_lt (max_lt hd1 hΛ₀)
  have hdm : d ≤ m := hm ▸ le_csInf ⟨_, hne⟩ fun Λ h => ((hS Λ).1 h).1
  have hmS : ∀ V, E V = V → G V = 0 → hsN (P V) ≤ m * hsN V := fun V h₁ h₂ => by
    rcases (hsN_nonneg V).eq_or_lt with hV | hV
    · have h := h0 V h₁ h₂
      rw [← hV, mul_zero] at h ⊢
      exact h
    · rw [← div_le_iff₀ hV, hm]
      exact le_csInf ⟨_, hne⟩ fun Λ h => (div_le_iff₀ hV).2 (((hS Λ).1 h).2 V h₁ h₂)
  have key : m ≤ d := by
    by_contra hlt
    have hlt' : d < m := not_le.1 hlt
    have hpos : 0 < d + (1 - m) := by linarith only [hd0, hm1]
    have hmem : d / (d + (1 - m)) ∈ S := by
      refine (hS _).2 ⟨?_, fun V h₁ h₂ => ?_⟩
      · rw [le_div_iff₀ hpos]
        have := mul_nonneg hd0.le (sub_nonneg.2 hdm)
        linarith only [this]
      · have h := threeCE_improve hE hG hJ hP hR hQE hRE hRJ hPJ hEG hPG hPQ hc hs (by linarith only [hcs, hs0])
          (sub_pos.1 hs1) (hd0.le.trans hdm) hmS h₁ h₂
        rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
        refine le_of_mul_le_mul_left ?_ hs1
        rw [hcd] at h
        linarith only [h]
    have h : m ≤ d / (d + (1 - m)) := hm.trans_le (csInf_le hbdd hmem)
    rw [le_div_iff₀ hpos] at h
    have := mul_pos (sub_pos.2 hlt') (sub_pos.2 hm1)
    linarith only [h, this]
  exact (hmS V hEV hGV).trans (mul_le_mul_of_nonneg_right key (hsN_nonneg V))

end Six

/-! ## Qubits: a single site against a block -/

section Site

variable {n t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- `τ` is a contraction factor for the gates between a block of `a` qubits and a single site: if `|A| = a`, `x ∈ A`
and `y ∉ A`, then `‖E_{x,y} V‖² ≤ τ ‖V‖²` for all `V` that the twirl of `A` fixes and the twirl of `A ∪ {y}` maps to
zero. -/
def SiteGap (n t : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (a : ℕ) (τ : ℝ) : Prop :=
  ∀ (A : Finset (Fin n)) (x y : Fin n), A.card = a → x ∈ A → y ∉ A →
    ∀ V : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ, regionCE t 0 α A V = V →
      regionCE t 0 α (insert y A) V = 0 → hsN (regionCE t 0 α {x, y} V) ≤ τ * hsN V

/-- The norm of the two gate layers on a path of `a + 1` sites gives a contraction factor. -/
theorem siteGap_of_brickworkBound {a : ℕ} {c : ℝ} (h : PathGap.BrickworkBound 2 (t + 0) (a + 1) c) :
    SiteGap n t α a (c ^ 2) := by
  intro A x y hA hx hy V hAV h0
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have hd : Disjoint A {y} := Finset.disjoint_singleton_right.2 hy
  have hU : A ∪ {y} = insert y A := by rw [Finset.union_comm, Finset.insert_eq]
  have hcomm := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := 2) t 0 α hd) V
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hAV] at hcomm
  have hyx : ({y} : Finset (Fin n)) ⊆ {x, y} := by simp
  have hyA : ({y} : Finset (Fin n)) ⊆ insert y A := by simp
  have key := hsN_gateCE_le_of_brickworkBound (q := 2) (t := t) α (A := A) (B := {y}) (e := ⟨(x, y), hxy⟩) (c := c) hd
    hx (Finset.mem_singleton_self y) (by rw [hA, Finset.card_singleton]; exact h)
    (V := regionCE t 0 α {y} V) hcomm ((isCondExp_regionCE t 0 α {y}).idem V)
    (by rw [hU, regionCE_regionCE_of_subset' α t 0 hyA, h0])
  rw [gateCE_eq_regionCE_pair] at key
  change hsN (regionCE t 0 α {x, y} (regionCE t 0 α {y} V)) ≤ _ at key
  rw [regionCE_regionCE_of_subset' α t 0 hyx] at key
  exact key.trans (mul_le_mul_of_nonneg_left (hsN_map_le (isCondExp_regionCE t 0 α {y}) V) (sq_nonneg c))

/-- A block of two qubits against a single site: the factor `1/4`. -/
theorem siteGap_two : SiteGap n t α 2 (1 / 4) := by
  have h := siteGap_of_brickworkBound (n := n) (α := α) (PathGap.Qubit.brickworkBound_three_half (t + 0))
  rwa [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num] at h

/-- The factor `16/25` for a block of any size, from the brickwork norm. -/
theorem siteGap_of_pos {a : ℕ} (ha : 1 ≤ a) : SiteGap n t α a (16 / 25) := by
  have h := siteGap_of_brickworkBound (n := n) (α := α)
    (brickworkBound_two_overlap (q := 2) le_rfl (show 2 ≤ a + 1 by omega) (t + 0))
  rwa [PathGap.two_mul_overlap_two, show ((4 : ℝ) / 5) ^ 2 = 16 / 25 by norm_num] at h

/-- The factor for a block `A` from two smaller problems, for a set `X ⊆ A` that contains the end `x` of the gate: the
same gate against the block `X`, with factor `c`, and `X` against `A ∖ {x}`, with factor `s`. -/
theorem siteGap_of_subset {c s : ℝ} (hc0 : 0 < c) (hs0 : 0 ≤ s) (hcs : c + s < 1) {A X : Finset (Fin n)} {x y : Fin n}
    (hX : X ⊆ A) (hx : x ∈ X) (hy : y ∉ A)
    (hc : ∀ U : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ, regionCE t 0 α X U = U →
      regionCE t 0 α (insert y X) U = 0 → hsN (regionCE t 0 α {x, y} U) ≤ c * hsN U)
    (hs : ∀ U : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ, regionCE t 0 α (A.erase x) U = U →
      regionCE t 0 α A U = 0 → hsN (regionCE t 0 α X U) ≤ s * hsN U)
    {V : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ} (hAV : regionCE t 0 α A V = V)
    (h0 : regionCE t 0 α (insert y A) V = 0) : hsN (regionCE t 0 α {x, y} V) ≤ c / (1 - s) * hsN V := by
  have hxA := hX hx
  have hd : Disjoint ({x, y} : Finset (Fin n)) (A.erase x) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨Finset.notMem_erase x A, fun h => hy (Finset.mem_of_mem_erase h)⟩
  have hpX : ({x, y} : Finset (Fin n)) ⊆ insert y X :=
    Finset.insert_subset (Finset.mem_insert_of_mem hx) (Finset.singleton_subset_iff.2 (Finset.mem_insert_self y X))
  have hpA : ({x, y} : Finset (Fin n)) ⊆ insert y A :=
    Finset.insert_subset (Finset.mem_insert_of_mem hxA) (Finset.singleton_subset_iff.2 (Finset.mem_insert_self y A))
  have hcomm : ∀ Z : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ,
      regionCE t 0 α {x, y} (regionCE t 0 α (A.erase x) Z) = regionCE t 0 α (A.erase x) (regionCE t 0 α {x, y} Z) := by
    intro Z
    have h := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := 2) t 0 α hd) Z
    rwa [LinearMap.comp_apply, LinearMap.comp_apply] at h
  have hstart : ∀ U : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ, regionCE t 0 α A U = U →
      regionCE t 0 α (insert y A) U = 0 → hsN (regionCE t 0 α {x, y} U) ≤ 16 / 25 * hsN U :=
    siteGap_of_pos (n := n) (t := t) (α := α) (Finset.card_pos.2 ⟨x, hxA⟩) A x y rfl hxA hy
  have hE := fun B : Finset (Fin n) => isCondExp_regionCE (q := 2) t 0 α B
  have hfix := fun {S T : Finset (Fin n)} (h : S ⊆ T) => siteTw_regionCE_subset_fix (q := 2) α t 0 h
  exact threeCE_le (hE A) (hE (insert y A)) (hE (insert y X)) (hE {x, y}) (hE X) (hfix (Finset.erase_subset x A))
    (hfix hX) (hfix (Finset.subset_insert y X)) (hfix hpX) (hfix (Finset.subset_insert y A)) (hfix hpA) hcomm hc hs hc0
    hs0 hcs (by norm_num) hstart hAV h0

/-- A block of three qubits against a single site: the factor `1/3`. -/
theorem siteGap_three : SiteGap n t α 3 (1 / 3) := by
  intro A x y hA hx hy V hAV h0
  have hcard : (A.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hA]
  obtain ⟨x', hx'⟩ : (A.erase x).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hne, hx'A⟩ := Finset.mem_erase.1 hx'
  have hX : ({x', x} : Finset (Fin n)) ⊆ A := Finset.insert_subset hx'A (Finset.singleton_subset_iff.2 hx)
  have key := siteGap_of_subset (n := n) (t := t) (α := α) (c := 1 / 4) (s := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) hX (by simp) hy (fun U h₁ h₂ => siteGap_two {x', x} x y (Finset.card_pair hne) (by simp)
      (fun h => hy (hX h)) U h₁ h₂)
    (fun U h₁ h₂ => siteGap_two (A.erase x) x' x hcard hx' (Finset.notMem_erase x A) U h₁
      (by rw [Finset.insert_erase hx]; exact h₂)) hAV h0
  rwa [show (1 : ℝ) / 4 / (1 - 1 / 4) = 1 / 3 by norm_num] at key

/-- The induction step: the factor `97/200` passes from blocks of `a ≥ 3` qubits to blocks of `a + 1` qubits. -/
theorem siteGap_succ {a : ℕ} (ha : 3 ≤ a) (h : SiteGap n t α a (97 / 200)) : SiteGap n t α (a + 1) (97 / 200) := by
  intro A x y hA hx hy V hAV h0
  have hcard : (A.erase x).card = a := by rw [Finset.card_erase_of_mem hx, hA, Nat.add_sub_cancel]
  obtain ⟨x', hx'⟩ : (A.erase x).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hne', hx'A⟩ := Finset.mem_erase.1 hx'
  have hcard' : ((A.erase x).erase x').card = a - 1 := by rw [Finset.card_erase_of_mem hx', hcard]
  obtain ⟨x'', hx''⟩ : ((A.erase x).erase x').Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hne'', hx''e⟩ := Finset.mem_erase.1 hx''
  obtain ⟨hne, hx''A⟩ := Finset.mem_erase.1 hx''e
  have hX : ({x'', x', x} : Finset (Fin n)) ⊆ A :=
    Finset.insert_subset hx''A (Finset.insert_subset hx'A (Finset.singleton_subset_iff.2 hx))
  have hXc : ({x'', x', x} : Finset (Fin n)).card = 3 := Finset.card_eq_three.2 ⟨x'', x', x, hne'', hne, hne', rfl⟩
  have hB : Disjoint ((A.erase x).erase x') {x', x} := by
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨Finset.notMem_erase x' _, fun h => Finset.notMem_erase x A (Finset.mem_of_mem_erase h)⟩
  have hBU : (A.erase x).erase x' ∪ {x', x} = A := by
    rw [Finset.union_comm, Finset.insert_union, ← Finset.insert_eq, Finset.insert_comm, Finset.insert_erase hx',
      Finset.insert_erase hx]
  have key := siteGap_of_subset (n := n) (t := t) (α := α) (c := 1 / 3) (s := 16 / 25 * (97 / 200)) (by norm_num)
    (by norm_num) (by norm_num) hX (by simp) hy (fun U h₁ h₂ => siteGap_three {x'', x', x} x y hXc (by simp)
      (fun h => hy (hX h)) U h₁ h₂) (fun U h₁ h₂ => ?_) hAV h0
  · exact key.trans (mul_le_mul_of_nonneg_right (by norm_num) (hsN_nonneg V))
  · -- `Y = E_{x',x} U` is fixed by the twirls of `{x', x}` and of the rest of `A`
    have b1 := h (A.erase x) x' x hcard hx' (Finset.notMem_erase x A) U h₁ (by rw [Finset.insert_erase hx]; exact h₂)
    have hcomm := LinearMap.congr_fun (regionCE_comm_of_disjoint (q := 2) t 0 α hB) U
    have hBf : regionCE t 0 α ((A.erase x).erase x') U = U := by
      rw [← h₁, siteTw_regionCE_subset_fix α t 0 (Finset.erase_subset x' _)]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hBf] at hcomm
    have hpA : ({x', x} : Finset (Fin n)) ⊆ A := (Finset.subset_insert x'' _).trans hX
    have b2 := hsN_gateCE_le_of_brickworkBound (q := 2) (t := t) α (A := (A.erase x).erase x') (B := {x', x})
      (e := ⟨(x'', x'), hne''⟩) hB hx'' (Finset.mem_insert_self x' _)
      (brickworkBound_two_overlap (q := 2) le_rfl (by rw [Finset.card_pair hne', hcard']; omega) (t + 0))
      (V := regionCE t 0 α {x', x} U) hcomm ((isCondExp_regionCE t 0 α _).idem U)
      (by rw [hBU, regionCE_regionCE_of_subset' α t 0 hpA, h₂])
    rw [gateCE_eq_regionCE_pair, PathGap.two_mul_overlap_two] at b2
    change hsN (regionCE t 0 α {x'', x'} (regionCE t 0 α {x', x} U)) ≤ _ at b2
    have hsub : ({x'', x'} : Finset (Fin n)) ⊆ {x'', x', x} :=
      Finset.insert_subset_insert _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x' _))
    have b3 := hsN_map_le (isCondExp_regionCE (q := 2) t 0 α {x'', x', x})
      (regionCE t 0 α {x'', x'} (regionCE t 0 α {x', x} U))
    rw [regionCE_regionCE_of_subset' α t 0 hsub, regionCE_regionCE_of_subset' α t 0 (Finset.subset_insert x'' _)] at b3
    linarith only [b1, b2, b3]

/-- **A block of qubits against a single site**: the factor `97/200`, for blocks of any size. -/
theorem siteGap_le {a : ℕ} (ha : 1 ≤ a) : SiteGap n t α a (97 / 200) := by
  have mono : ∀ {a : ℕ} {τ : ℝ}, τ ≤ 97 / 200 → SiteGap n t α a τ → SiteGap n t α a (97 / 200) :=
    fun hτ h A x y hA hx hy V h₁ h₂ => (h A x y hA hx hy V h₁ h₂).trans (mul_le_mul_of_nonneg_right hτ (hsN_nonneg V))
  rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
  · intro A x y hA hx hy V _ h0
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hA
    rw [Finset.mem_singleton.1 hx, Finset.pair_comm, h0]
    have : hsN (0 : Matrix (PReg n 2 t 0 × α) (PReg n 2 t 0 × α) ℂ) = 0 := by simp [hsN]
    rw [this]
    exact mul_nonneg (by norm_num) (hsN_nonneg V)
  · exact mono (by norm_num) siteGap_two
  · induction a, h3 using Nat.le_induction with
    | base => exact mono (by norm_num) siteGap_three
    | succ a h3 ih => exact siteGap_succ h3 (ih (by omega))

end Site

/-! ## The gap of a merge -/

/-- For `q ≥ 3` the brickwork norm `2 q / (q² + 1)` is at most `3/5`. -/
theorem two_mul_overlap_le {q : ℕ} (hq : 3 ≤ q) : 2 * PathGap.overlap q ≤ 3 / 5 := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have h : (0 : ℝ) < (q : ℝ) ^ 2 + 1 := by positivity
  rw [PathGap.overlap, ← mul_div_assoc, div_le_iff₀ h]
  nlinarith only [h3]

/-- **The gap of a gate between two blocks.** The twirl of a gate that joins two disjoint blocks has gap `9/25`, and gap
`103/200` if one of the blocks is a single site, for every number of copies and all `q ≥ 2`. -/
theorem pairGapAt_mergeP {n q t : ℕ} (α : Type*) [Fintype α] [DecidableEq α] (hq : 2 ≤ q) {A B : Finset (Fin n)}
    {e : Edge n} (hAB : Disjoint A B) (h₁ : e.1.1 ∈ A) (h₂ : e.1.2 ∈ B) :
    PairGapAt t α q A B e (mergeP A.card B.card) := by
  intro V hA hB h0
  have hAc : 1 ≤ A.card := Finset.card_pos.2 ⟨_, h₁⟩
  have hBc : 1 ≤ B.card := Finset.card_pos.2 ⟨_, h₂⟩
  have hV := hsN_nonneg V
  have key := hsN_gateCE_le_of_brickworkBound α hAB h₁ h₂
    (brickworkBound_two_overlap hq (show 2 ≤ A.card + B.card by omega) (t + 0)) hA hB h0
  rcases hq.eq_or_lt with rfl | h3
  · rw [PathGap.two_mul_overlap_two] at key
    unfold mergeP
    split_ifs with hm
    · rw [show (1 : ℝ) - 103 / 200 = 97 / 200 by norm_num, gateCE_eq_regionCE_pair]
      rcases min_le_iff.1 hm with h | h
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h hAc)
        rw [Finset.mem_singleton.1 h₁, Finset.pair_comm]
        refine siteGap_le hBc B e.1.2 z rfl h₂ (Finset.disjoint_singleton_left.1 hAB) V hB ?_
        rw [Finset.insert_eq]
        exact h0
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h hBc)
        rw [Finset.mem_singleton.1 h₂]
        refine siteGap_le hAc A e.1.1 z rfl h₁ (Finset.disjoint_singleton_right.1 hAB) V hA ?_
        rw [Finset.insert_eq, Finset.union_comm]
        exact h0
    · linarith only [key]
  · have h9 : (2 * PathGap.overlap q) ^ 2 ≤ 9 / 25 := by
      refine (pow_le_pow_left₀ (mul_nonneg zero_le_two (PathGap.overlap_nonneg q)) (two_mul_overlap_le h3) 2).trans_eq
        ?_
      norm_num
    refine key.trans (mul_le_mul_of_nonneg_right (h9.trans ?_) hV)
    unfold mergeP
    split_ifs <;> norm_num

end StrongKDesign

end
