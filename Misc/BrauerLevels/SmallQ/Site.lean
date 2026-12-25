import Mathlib
import Misc.BrauerLevels.SmallQ.NoGo

/-!
# Proposition site: no coset-adapted single-site basis (note §5, L342–368), parts (a)–(c)

Proofs for `Misc/BrauerLevels/SmallQ/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
One site of dimension `q`, so `Hilb (fun _ : Fin 1 => q) t`; the note's level `t` is `t + 1` here.

Main results:

* `siteDim : SiteDim` (L345, L351): `U_ab = L(g) R(h) ι 𝒮_t` with `g(last) = a`, `h(last) = b`
  (`SmallQ.Uab_eq_map`), and `L(g) R(h) ι` is injective for `q ≥ 1`;
* `siteDisjointLeft : SiteDisjointLeft`, `siteDisjointRight : SiteDisjointRight` (L346, L353–359):
  `Tr ι = q`, `Tr L(τ) ι = 1` for a transposition `τ = (last j)` (`SmallQ.Tr_L_swap_iota`,
  `SmallQ.Tr_R_swap_iota`, valid on every `N` sites), then the norm comparison `q = q³`;
* `siteNoAdapted : SiteNoAdapted` (L365–366), double counting over `a` for one fixed `b`.

The counting input (`AvoidCountLt`, `SiteNoAdaptedF3`, `CatalanIneq`) is in `SmallQ/Count.lean`.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

namespace SmallQ

/-! ### `Tr L(τ) ι = 1` and `Tr R(τ) ι = 1` for `τ = (last j)` (any number of sites) -/

section TrSwap

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

theorem swap_last_castSucc_apply (j k : Fin t) :
    swap (Fin.last t) (Fin.castSucc j) (Fin.castSucc k) =
      if k = j then Fin.last t else Fin.castSucc k := by
  split_ifs with h
  · subst h; exact swap_apply_right _ _
  · exact swap_apply_of_ne_of_ne (Fin.castSucc_ne_last k)
      fun h' => h (Fin.castSucc_injective _ h')

/-- `Tr L((last j)) ι = 1` on `Hilb` (L356). -/
theorem Tr_L_swap_iota (j : Fin t) (v : Hilb q t) :
    Tr (L (swap (Fin.last t) (Fin.castSucc j)) (iota v)) = v := by
  ext y
  rw [Tr_eq_ptrace, ptrace_apply]
  simp only [L_apply, iota_apply]
  rw [Finset.sum_eq_single (fun s => (y s).2 j)]
  · have hr : restrict (fun s => ((extend y (fun s => (y s).2 j) s).1,
        (extend y (fun s => (y s).2 j) s).2 ∘ swap (Fin.last t) (Fin.castSucc j))) = y := by
      funext s
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · simp [restrict, extend]
      · simp only [restrict, extend, Function.comp_apply, swap_last_castSucc_apply]
        split_ifs with h
        · subst h; simp
        · simp
    rw [hr]
    simp [extend]
  · intro a _ ha
    obtain ⟨s, hs⟩ : ∃ s, a s ≠ (y s).2 j := by
      by_contra h; push Not at h; exact ha (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ s)]
    · simp
    · simp [extend, hs]
  · simp

/-- `Tr R((last j)) ι = 1` on `Hilb` (L359). -/
theorem Tr_R_swap_iota (j : Fin t) (v : Hilb q t) :
    Tr (R (swap (Fin.last t) (Fin.castSucc j)) (iota v)) = v := by
  ext y
  rw [Tr_eq_ptrace, ptrace_apply]
  simp only [R_apply, iota_apply]
  rw [Finset.sum_eq_single (fun s => (y s).1 j)]
  · have hr : restrict (fun s => ((extend y (fun s => (y s).1 j) s).1 ∘
        swap (Fin.last t) (Fin.castSucc j), (extend y (fun s => (y s).1 j) s).2)) = y := by
      funext s
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · simp only [restrict, extend, Function.comp_apply, swap_last_castSucc_apply]
        split_ifs with h
        · subst h; simp
        · simp
      · simp [restrict, extend]
    rw [hr]
    simp [extend]
  · intro a _ ha
    obtain ⟨s, hs⟩ : ∃ s, a s ≠ (y s).1 j := by
      by_contra h; push Not at h; exact ha (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ s)]
    · simp
    · simp [extend, Ne.symm hs]
  · simp

theorem norm_L_sq (g : Perm (Fin t)) (v : Hilb q t) : ‖L g v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h := inner_L_L g v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem norm_R_sq (h : Perm (Fin t)) (v : Hilb q t) : ‖R h v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h' := inner_R_R h v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h'
  exact_mod_cast h'

end TrSwap

/-! ### One site -/

section OneSite

variable {q t : ℕ}

local notation "Q" => (fun _ : Fin 1 => q)

/-- `M = L(g) R(h) ι : Hilb_t → Hilb_{t+1}`. -/
def M (g h : Perm (Fin (t + 1))) : Hilb Q t →ₗ[ℂ] Hilb Q (t + 1) := L g ∘ₗ R h ∘ₗ iota

theorem M_apply (g h : Perm (Fin (t + 1))) (v : Hilb Q t) : M g h v = L g (R h (iota v)) := rfl

theorem norm_M_sq (g h : Perm (Fin (t + 1))) (v : Hilb Q t) : ‖M g h v‖ ^ 2 = q * ‖v‖ ^ 2 := by
  rw [M_apply, norm_L_sq, norm_R_sq, norm_iota_sq]
  simp

theorem M_injective (hq : 1 ≤ q) (g h : Perm (Fin (t + 1))) : Function.Injective (M (q := q) g h) := by
  intro v w hvw
  have := congrArg (fun z => R h⁻¹ (L g⁻¹ z)) hvw
  simp only [M_apply] at this
  have e1 : ∀ z : Hilb Q (t + 1), R h⁻¹ (L g⁻¹ (L g (R h z))) = z := fun z => by
    rw [← LinearMap.comp_apply (L g⁻¹), L_inv_comp, LinearMap.id_apply, ← LinearMap.comp_apply,
      R_inv_comp, LinearMap.id_apply]
  rw [e1, e1] at this
  exact iota_injective (fun _ => hq) this

/-- The state `[σ]` of one site. -/
abbrev st (σ : Perm (Fin t)) : Hilb Q t := permStateN Q t fun _ => σ

theorem cfg_eq_const (c : Fin 1 → Perm (Fin t)) : c = fun _ => c 0 :=
  funext fun x => by rw [Subsingleton.elim x 0]

theorem M_st (g h : Perm (Fin (t + 1))) (σ : Perm (Fin t)) :
    M g h (st (q := q) σ) = (∏ _s : Fin 1, ((Real.sqrt q : ℝ) : ℂ)) • st (g * incl σ * h⁻¹) := by
  have := L_R_iotaPow_permStateN (q := Q) (k := 1) g h (fun _ => σ)
  rw [pow_one] at this
  exact this

theorem sqrt_ne_zero (hq : 1 ≤ q) : (∏ _s : Fin 1, ((Real.sqrt q : ℝ) : ℂ)) ≠ 0 := by
  rw [Fin.prod_univ_one]
  have : 0 < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
  exact_mod_cast this.ne'

/-- `U_ab = L(g) R(h) ι 𝒮_t` when `g(last) = a`, `h(last) = b` (L351). -/
theorem Uab_eq_map (hq : 1 ≤ q) {a b : Fin (t + 1)} (g h : Perm (Fin (t + 1)))
    (hg : g (Fin.last t) = a) (hh : h (Fin.last t) = b) :
    Uab q (t + 1) a b = (permSpan Q t).map (M g h) := by
  rw [permSpan, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨σ, hσ, rfl⟩
    have hfix : (g⁻¹ * σ * h) (Fin.last t) = Fin.last t := by
      simp [Perm.mul_apply, hh, show σ b = a from hσ, ← hg]
    obtain ⟨σ', hσ'⟩ := (apply_last_eq_last_iff _).1 hfix
    have hσ : σ = g * incl σ' * h⁻¹ := by rw [hσ']; group
    have hmem : M g h (st σ') ∈ Submodule.span ℂ (M g h '' Set.range (permStateN Q t)) :=
      Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩
    rw [M_st, ← hσ] at hmem
    have := Submodule.smul_mem _ (∏ _s : Fin 1, ((Real.sqrt q : ℝ) : ℂ))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (sqrt_ne_zero hq), one_smul] at this
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [cfg_eq_const c, M_st]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    show (g * incl (c 0) * h⁻¹) b = a
    simp [Perm.mul_apply, ← hh, hg]

theorem exists_last_eq (a : Fin (t + 1)) : ∃ g : Perm (Fin (t + 1)), g (Fin.last t) = a :=
  ⟨swap (Fin.last t) a, swap_apply_left _ _⟩

theorem finrank_Uab (hq : 1 ≤ q) (a b : Fin (t + 1)) :
    Module.finrank ℂ (Uab q (t + 1) a b) = Module.finrank ℂ (permSpan Q t) := by
  obtain ⟨g, hg⟩ := exists_last_eq a
  obtain ⟨h, hh⟩ := exists_last_eq b
  rw [Uab_eq_map hq g h hg hh]
  exact (Submodule.equivMapOfInjective _ (M_injective hq g h) _).finrank_eq.symm

/-- The core of (b): if `M(g,h) v = M(g',h') v'` with `(Tr R(h⁻¹) L(g⁻¹)) M(g',h') = 1`, then `v = 0`. -/
theorem eq_zero_of_M_eq (hq : 2 ≤ q) {g h g' h' : Perm (Fin (t + 1))} {v v' : Hilb Q t}
    (hD : Tr (R h⁻¹ (L g⁻¹ (M g' h' v'))) = v') (hvv : M g' h' v' = M g h v) : M g h v = 0 := by
  have hD0 : Tr (R h⁻¹ (L g⁻¹ (M g h v))) = (q : ℂ) • v := by
    rw [M_apply, ← LinearMap.comp_apply (L g⁻¹), L_inv_comp, LinearMap.id_apply,
      ← LinearMap.comp_apply (R h⁻¹), R_inv_comp, LinearMap.id_apply, Tr_iota]
    simp
  have hv' : v' = (q : ℂ) • v := by rw [← hD, hvv, hD0]
  have h1 := norm_M_sq g h v
  have h2 := norm_M_sq g' h' v'
  rw [hvv, hv', norm_smul, mul_pow, Complex.norm_natCast, h1] at h2
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hv0 : ‖v‖ ^ 2 = 0 := by
    have : (q : ℝ) * ‖v‖ ^ 2 * (q ^ 2 - 1) = 0 := by linear_combination h2.symm
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact h
    · nlinarith
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at hv0
  rw [hv0, map_zero]

theorem perm_inv_mul_swap {a a' : Fin (t + 1)} (haa : a ≠ a') :
    ∃ j : Fin t, (swap (Fin.last t) a)⁻¹ * (swap a a' * swap (Fin.last t) a) =
      swap (Fin.last t) (Fin.castSucc j) := by
  set g := swap (Fin.last t) a
  have hga : g⁻¹ a = Fin.last t := by simp [g, swap_inv]
  have hne : g⁻¹ a' ≠ Fin.last t := fun h => haa (g⁻¹.injective (hga.trans h.symm))
  obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hne
  refine ⟨j, ?_⟩
  rw [hj, ← hga, swap_apply_apply, inv_inv, mul_assoc]

theorem uab_inf_left (hq : 2 ≤ q) {a a' b : Fin (t + 1)} (haa : a ≠ a') :
    Uab q (t + 1) a b ⊓ Uab q (t + 1) a' b = ⊥ := by
  have hq1 : 1 ≤ q := by omega
  set g := swap (Fin.last t) a
  set h := swap (Fin.last t) b
  have hg : g (Fin.last t) = a := swap_apply_left _ _
  have hh : h (Fin.last t) = b := swap_apply_left _ _
  have hg' : (swap a a' * g) (Fin.last t) = a' := by simp [Perm.mul_apply, hg]
  rw [Uab_eq_map hq1 g h hg hh, Uab_eq_map hq1 _ h hg' hh, eq_bot_iff]
  rintro w ⟨⟨v, -, rfl⟩, ⟨v', -, hvv⟩⟩
  obtain ⟨j, hj⟩ := perm_inv_mul_swap (t := t) haa
  refine eq_zero_of_M_eq hq ?_ hvv
  have : R h⁻¹ (L g⁻¹ (M (swap a a' * g) h v')) =
      L (g⁻¹ * (swap a a' * g)) (R (h⁻¹ * h) (iota v')) := rfl
  rw [this, inv_mul_cancel, R_one, LinearMap.id_apply, hj, Tr_L_swap_iota]

theorem uab_inf_right (hq : 2 ≤ q) {a b b' : Fin (t + 1)} (hbb : b ≠ b') :
    Uab q (t + 1) a b ⊓ Uab q (t + 1) a b' = ⊥ := by
  have hq1 : 1 ≤ q := by omega
  set g := swap (Fin.last t) a
  set h := swap (Fin.last t) b
  have hg : g (Fin.last t) = a := swap_apply_left _ _
  have hh : h (Fin.last t) = b := swap_apply_left _ _
  have hh' : (swap b b' * h) (Fin.last t) = b' := by simp [Perm.mul_apply, hh]
  rw [Uab_eq_map hq1 g h hg hh, Uab_eq_map hq1 g _ hg hh', eq_bot_iff]
  rintro w ⟨⟨v, -, rfl⟩, ⟨v', -, hvv⟩⟩
  obtain ⟨j, hj⟩ := perm_inv_mul_swap (t := t) hbb
  refine eq_zero_of_M_eq hq ?_ hvv
  have : R h⁻¹ (L g⁻¹ (M g (swap b b' * h) v')) =
      L (g⁻¹ * g) (R (h⁻¹ * (swap b b' * h)) (iota v')) := rfl
  rw [this, inv_mul_cancel, L_one, LinearMap.id_apply, hj, Tr_R_swap_iota]

end OneSite

end SmallQ

open SmallQ

/-- **Prop. site (a)** (L345). -/
theorem siteDim : SiteDim := fun _ _ hq a b => finrank_Uab hq a b

/-- **Prop. site (b)** (L346), `a ≠ a'`. -/
theorem siteDisjointLeft : SiteDisjointLeft := by
  intro q t hq a a' b haa
  cases t with
  | zero => exact a.elim0
  | succ t => exact uab_inf_left hq haa

/-- **Prop. site (b)** (L346), `b ≠ b'`. -/
theorem siteDisjointRight : SiteDisjointRight := by
  intro q t hq a b b' hbb
  cases t with
  | zero => exact a.elim0
  | succ t => exact uab_inf_right hq hbb

/-- **Prop. site (c)** (L365–366): double counting. -/
theorem siteNoAdapted : SiteNoAdapted := by
  classical
  rintro q t hq hlt ⟨ι, _, B, hB, hspan, hadapt⟩
  have hq1 : 1 ≤ q := by omega
  let Bab : Fin (t + 1) → Fin (t + 1) → Finset ι := fun a b =>
    Finset.univ.filter fun i => B i ∈ Uab q (t + 1) a b
  have hspanab : ∀ a b, Submodule.span ℂ (B '' ↑(Bab a b)) = Uab q (t + 1) a b := by
    intro a b
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.1 hi).2
    · obtain ⟨s, hs⟩ := hadapt a b
      rw [← hs]
      refine Submodule.span_mono (Set.image_mono fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      rw [← hs]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hcard : ∀ a b, (Bab a b).card = Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) t) := by
    intro a b
    rw [← finrank_Uab hq1 a b, ← hspanab, finrank_span_image hB]
  have hdisj : (↑(Finset.univ : Finset (Fin (t + 1))) : Set (Fin (t + 1))).PairwiseDisjoint
      fun a => Bab a 0 := by
    intro a _ a' _ haa
    refine Finset.disjoint_left.2 fun i hi hi' => hB.ne_zero i ?_
    have := uab_inf_left hq haa (b := 0)
    rw [eq_bot_iff] at this
    exact (Submodule.mem_bot ℂ).1 (this ⟨(Finset.mem_filter.1 hi).2, (Finset.mem_filter.1 hi').2⟩)
  have hle := Finset.card_le_univ (Finset.univ.biUnion fun a => Bab a 0)
  rw [Finset.card_biUnion hdisj] at hle
  simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hι : Fintype.card ι = Module.finrank ℂ (permSpan (fun _ : Fin 1 => q) (t + 1)) := by
    rw [← hspan, finrank_span_eq_card hB]
  omega

end BrauerLevels
