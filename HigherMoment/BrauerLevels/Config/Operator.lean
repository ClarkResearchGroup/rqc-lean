import Mathlib
import BrauerLevels.Config.Defs
import BrauerLevels.Config.Cycles

/-!
# The concrete tower of the note's §2: proofs

Proofs about the definitions of `BrauerLevels/Config/Defs.lean` (line numbers refer to
`BrauerLevels/note/main.tex`). Throughout, `q : Fin N → ℕ` are the local dimensions,
`|c⟩ = permStateN q t c`, `incl` and `del` are the maps of `PermDefs.lean`.

Main results:

* **`L`, `R` are commuting unitary representations** (L41–42, L117–122): `L_one`, `L_mul`, `R_one`,
  `R_mul`, `L_comp_R`, `adjoint_L : L(g)† = L(g⁻¹)`, `adjoint_R`, bundled as `Lrep`, `Rrep`.
* **Action on permutation states** (L143): `L_permStateN : L g |c⟩ = |g c⟩`,
  `R_permStateN : R h |c⟩ = |c h⁻¹⟩`.
* **`ι` on permutation states**: `iota_permStateN : ι |c⟩ = (∏ₓ √qₓ) |incl ∘ c⟩`.
* **Partial trace** (Corollary adj, L159–169; L168): `Tr_eq_ptrace` (`Tr = ι†` is the explicit partial
  trace), `sum_permState_snoc` (site-wise `Tr_last |σ⟩ = q^{[σ(t)=t]} q^{-1/2} |σ̄⟩`, i.e.
  `Tr_last V(σ) = q^{[σ(t)=t]} V(σ̄)` for the unnormalized operators), and
  `Tr_permStateN : Tr |c⟩ = (∏ₓ trConst qₓ σₓ) |c̄⟩` with `trConst q σ = q^{[σ(t)=t]} q^{-1/2}`.
* **Consequences** (L165): `Tr_iota : Tr ∘ ι = (∏ₓ qₓ) · id`, `inner_iota_iota`, `norm_iota_sq`,
  `iota_injective` (all `qₓ ≥ 1`).
* **(A1), (A2)** (L47–48, L166): `iota_L`, `iota_R`; `L_R_iotaPow : L(π) R(π) ι^{(k)} = ι^{(k)}` for
  every `k` and every `π ∈ S_{t+k}` fixing the first `t` points, via the explicit form
  `iotaPow_apply`. This holds on all of `Hilb`, not only on the configuration space.
* **Invariant subspaces**: `L`, `R`, `ι`, `Tr` map `permSpan` and every `S π` into themselves
  (`L_mem_S`, `R_mem_S`, `iota_mem_S`, `Tr_mem_S`, `*_mem_permSpan`).
* **Lemma Padm** (L181–190): `P_L`, `P_R` (`P_π` commutes with `L`, `R`), `P_iota : P_π ι = ι P_π`,
  `P_Tr : Tr P_π = P_π Tr`, all from `starProjection_map_eq` (a map `T` with `T K ⊆ K'` and a
  formal adjoint `T'` with `T' K' ⊆ K` intertwines the orthogonal projections).
* **Labels**: `mem_cfgOf_iff : c ∈ 𝒞_t(π) ↔ π ≤ π(c)` (L176), `pairSetoid_iff`,
  `coderanged_eq_completeDerangement` (for `N ≥ 1` the note's `R_t` is BrickworkGap's `𝔇_N`;
  `completeDerangement_subset_coderanged` holds for all `N`), `not_mem_coderanged_iff`
  (`c ∉ R_t` iff `c` has a common partial matching of size `1`).
* **Tower-shaped forms** (for `Levels/Statement.lean`): `iota_comp_L`, `iota_comp_R` (A1 as `∘ₗ`),
  `L_R_iotaPow'` (A2 in the form of `Tower.A2`), `P_comp_L`, `P_comp_R`, `P_comp_iota`, `Tr_comp_P`
  (Lemma Padm in the form of `Tower.Admissible`).
* **The configuration space `permSpan`** (README design decision): restrictions `Lc`, `Rc`
  (monoid homs into `Module.End ℂ (permSpan q t)`), `iotac`, `Trc`, `iotaPowc`, `Pc π`, with
  `Lc_comp_Rc`, `adjoint_Lc : (Lc g)† = Lc g⁻¹`, `adjoint_Rc`, `adjoint_iotac : iotac† = Trc`,
  (A1) `iotac_comp_Lc`, `iotac_comp_Rc`, (A2) `Lc_Rc_iotaPowc`, and Lemma Padm `Pc_comp_Lc`,
  `Pc_comp_Rc`, `Pc_comp_iotac`, `Trc_comp_Pc`.
* **Towards Lemma Jcomb** (L194–195): `iotaPow_permStateN : ι^{(k)} |c⟩ = (∏ₓ √qₓ)^k |incl^{(k)} ∘ c⟩`,
  `L_R_iotaPow_permStateN : L(g) R(h) ι^{(k)} |c⟩ = (∏ₓ √qₓ)^k |g · incl^{(k)}(c) · h⁻¹⟩`,
  `hasMatching_iff` (`c'` has a common matching of size `k` iff `c' = g · incl^{(k)}(c) · h⁻¹`
  site-wise), with `exists_inclPow_eq` and `exists_perm_comp_eq`.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ} {q : Fin N → ℕ} {t : ℕ}

/-! ### Evaluation lemmas -/

theorem L_apply (g : Perm (Fin t)) (v : Hilb q t) (x : Cfg q t) :
    L g v x = v fun s => ((x s).1, (x s).2 ∘ g) := rfl

theorem R_apply (h : Perm (Fin t)) (v : Hilb q t) (x : Cfg q t) :
    R h v x = v fun s => ((x s).1 ∘ h, (x s).2) := rfl

theorem iota_apply (v : Hilb q t) (x : Cfg q (t + 1)) :
    iota v x = v (restrict x) *
      ∏ s, if (x s).1 (Fin.last t) = (x s).2 (Fin.last t) then (1 : ℂ) else 0 := rfl

theorem permStateN_apply' (c : Fin N → Perm (Fin t)) (x : Cfg q t) :
    permStateN q t c x = ∏ s, permState (q s) t (c s) (x s) := rfl

theorem permState_apply' (q : ℕ) (σ : Perm (Fin t)) (x : Site q t) :
    permState q t σ x =
      if x.2 = x.1 ∘ σ.symm then (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) else 0 := rfl

/-- The normalization `q^{-(t+1)/2} = q^{-t/2} q^{-1/2}`. -/
theorem permNorm_succ (q t : ℕ) :
    ((((Real.sqrt q)⁻¹ ^ (t + 1) : ℝ)) : ℂ) =
      (((Real.sqrt q)⁻¹ ^ t : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ) := by
  push_cast; ring

theorem eq_comp_symm_iff {α β : Type*} (f₁ f₂ : α → β) (g : Perm α) :
    f₁ = f₂ ∘ g.symm ↔ ∀ k, f₁ (g k) = f₂ k := by
  constructor
  · rintro rfl k; simp
  · intro h; funext k; simpa using h (g.symm k)

/-- Re-indexing a Euclidean space along an equivalence moves to the other side of the inner
product as its inverse. -/
theorem inner_comp_equiv {ι : Type*} [Fintype ι] (e : ι ≃ ι) (v w : EuclideanSpace ℂ ι) :
    inner ℂ (WithLp.toLp 2 (fun x => v (e x)) : EuclideanSpace ℂ ι) w =
      inner ℂ v (WithLp.toLp 2 (fun x => w (e.symm x)) : EuclideanSpace ℂ ι) := by
  simp only [PiLp.inner_apply]
  exact Fintype.sum_equiv e _ _ fun x => by simp

/-! ### `L` and `R` -/

/-- Ket re-indexing by `g`. -/
def ketEquiv (g : Perm (Fin t)) : Cfg q t ≃ Cfg q t where
  toFun x s := ((x s).1, (x s).2 ∘ g)
  invFun x s := ((x s).1, (x s).2 ∘ g.symm)
  left_inv x := funext fun s => Prod.ext rfl (funext fun k => by simp)
  right_inv x := funext fun s => Prod.ext rfl (funext fun k => by simp)

/-- Bra re-indexing by `h`. -/
def braEquiv (h : Perm (Fin t)) : Cfg q t ≃ Cfg q t where
  toFun x s := ((x s).1 ∘ h, (x s).2)
  invFun x s := ((x s).1 ∘ h.symm, (x s).2)
  left_inv x := funext fun s => Prod.ext (funext fun k => by simp) rfl
  right_inv x := funext fun s => Prod.ext (funext fun k => by simp) rfl

@[simp] theorem L_one : (L 1 : Hilb q t →ₗ[ℂ] Hilb q t) = LinearMap.id := rfl

@[simp] theorem R_one : (R 1 : Hilb q t →ₗ[ℂ] Hilb q t) = LinearMap.id := rfl

theorem L_mul (g h : Perm (Fin t)) :
    (L (g * h) : Hilb q t →ₗ[ℂ] Hilb q t) = L g ∘ₗ L h := rfl

theorem R_mul (g h : Perm (Fin t)) :
    (R (g * h) : Hilb q t →ₗ[ℂ] Hilb q t) = R g ∘ₗ R h := rfl

/-- `L` as a monoid homomorphism into `End(Hilb)`. -/
def Lrep : Perm (Fin t) →* Module.End ℂ (Hilb q t) where
  toFun := L
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `R` as a monoid homomorphism into `End(Hilb)`. -/
def Rrep : Perm (Fin t) →* Module.End ℂ (Hilb q t) where
  toFun := R
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `L` and `R` commute. -/
theorem L_comp_R (g h : Perm (Fin t)) :
    (L g ∘ₗ R h : Hilb q t →ₗ[ℂ] Hilb q t) = R h ∘ₗ L g := rfl

theorem L_inv_comp (g : Perm (Fin t)) : (L g⁻¹ ∘ₗ L g : Hilb q t →ₗ[ℂ] Hilb q t) = LinearMap.id := by
  rw [← L_mul, inv_mul_cancel, L_one]

theorem L_comp_inv (g : Perm (Fin t)) : (L g ∘ₗ L g⁻¹ : Hilb q t →ₗ[ℂ] Hilb q t) = LinearMap.id := by
  rw [← L_mul, mul_inv_cancel, L_one]

theorem R_inv_comp (g : Perm (Fin t)) : (R g⁻¹ ∘ₗ R g : Hilb q t →ₗ[ℂ] Hilb q t) = LinearMap.id := by
  rw [← R_mul, inv_mul_cancel, R_one]

theorem R_comp_inv (g : Perm (Fin t)) : (R g ∘ₗ R g⁻¹ : Hilb q t →ₗ[ℂ] Hilb q t) = LinearMap.id := by
  rw [← R_mul, mul_inv_cancel, R_one]

theorem inner_L (g : Perm (Fin t)) (v w : Hilb q t) :
    inner ℂ (L g v) w = inner ℂ v (L g⁻¹ w) :=
  inner_comp_equiv (ketEquiv g) v w

theorem inner_R (h : Perm (Fin t)) (v w : Hilb q t) :
    inner ℂ (R h v) w = inner ℂ v (R h⁻¹ w) :=
  inner_comp_equiv (braEquiv h) v w

/-- `L` is unitary: `L(g)† = L(g⁻¹)`. -/
theorem adjoint_L (g : Perm (Fin t)) :
    LinearMap.adjoint (L g : Hilb q t →ₗ[ℂ] Hilb q t) = L g⁻¹ := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro v w
  rw [inner_L, inv_inv]

/-- `R` is unitary: `R(h)† = R(h⁻¹)`. -/
theorem adjoint_R (h : Perm (Fin t)) :
    LinearMap.adjoint (R h : Hilb q t →ₗ[ℂ] Hilb q t) = R h⁻¹ := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro v w
  rw [inner_R, inv_inv]

theorem inner_L_L (g : Perm (Fin t)) (v w : Hilb q t) :
    inner ℂ (L g v) (L g w) = inner ℂ v w := by
  rw [inner_L, ← LinearMap.comp_apply, L_inv_comp, LinearMap.id_apply]

theorem inner_R_R (h : Perm (Fin t)) (v w : Hilb q t) :
    inner ℂ (R h v) (R h w) = inner ℂ v w := by
  rw [inner_R, ← LinearMap.comp_apply, R_inv_comp, LinearMap.id_apply]

/-- `L g |c⟩ = |g c⟩`. -/
theorem L_permStateN (g : Perm (Fin t)) (c : Fin N → Perm (Fin t)) :
    L g (permStateN q t c) = permStateN q t (fun x => g * c x) := by
  ext x
  simp only [L_apply, permStateN_apply']
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [permState_apply']
  refine if_congr ?_ rfl rfl
  rw [eq_comp_symm_iff, eq_comp_symm_iff]
  rfl

/-- `R h |c⟩ = |c h⁻¹⟩`. -/
theorem R_permStateN (h : Perm (Fin t)) (c : Fin N → Perm (Fin t)) :
    R h (permStateN q t c) = permStateN q t (fun x => c x * h⁻¹) := by
  ext x
  simp only [R_apply, permStateN_apply']
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [permState_apply']
  refine if_congr ?_ rfl rfl
  rw [eq_comp_symm_iff, eq_comp_symm_iff]
  constructor
  · intro H k
    simpa using H (h⁻¹ k)
  · intro H k
    simpa using H (h k)

/-! ### `ι` on permutation states -/

theorem incl_symm_castSucc (σ : Perm (Fin t)) (k : Fin t) :
    (incl σ).symm (Fin.castSucc k) = Fin.castSucc (σ.symm k) := by
  rw [← Perm.inv_def, ← incl_inv, incl_apply_castSucc]; rfl

theorem incl_symm_last (σ : Perm (Fin t)) : (incl σ).symm (Fin.last t) = Fin.last t := by
  rw [← Perm.inv_def, ← incl_inv, incl_apply_last]

/-- Site-wise: `V(σ) ⊗ 1 = V(incl σ)`, with the normalizations of the permutation states. -/
theorem permState_restrict_mul (q : ℕ) (σ : Perm (Fin t)) (y : Site q (t + 1)) :
    permState q t σ (y.1 ∘ Fin.castSucc, y.2 ∘ Fin.castSucc) *
        (if y.1 (Fin.last t) = y.2 (Fin.last t) then (1 : ℂ) else 0) =
      ((Real.sqrt q : ℝ) : ℂ) * permState q (t + 1) (incl σ) y := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Fin.elim0 (y.1 (Fin.last t))
  have hcond : y.2 = y.1 ∘ (incl σ).symm ↔
      y.2 ∘ Fin.castSucc = (y.1 ∘ Fin.castSucc) ∘ σ.symm ∧ y.1 (Fin.last t) = y.2 (Fin.last t) := by
    constructor
    · intro h
      refine ⟨funext fun k => ?_, ?_⟩
      · simp [h, incl_symm_castSucc]
      · simp [h, incl_symm_last]
    · rintro ⟨h1, h2⟩
      funext x
      induction x using Fin.lastCases with
      | last => simp [incl_symm_last, h2]
      | cast k => simpa [incl_symm_castSucc] using congrFun h1 k
  have hs : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
    exact_mod_cast this.ne'
  simp only [permState_apply', hcond, permNorm_succ]
  by_cases hA : y.2 ∘ Fin.castSucc = (y.1 ∘ Fin.castSucc) ∘ σ.symm <;>
    by_cases hB : y.1 (Fin.last t) = y.2 (Fin.last t) <;> simp only [hA, hB, and_self, and_true,
      and_false, ite_true, ite_false, mul_one, mul_zero]
  push_cast
  field_simp

/-- `ι |c⟩ = (∏ₓ √qₓ) |incl ∘ c⟩` (L122, L143). -/
theorem iota_permStateN (c : Fin N → Perm (Fin t)) :
    iota (permStateN q t c) =
      (∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) • permStateN q (t + 1) (fun s => incl (c s)) := by
  ext x
  rw [iota_apply, permStateN_apply', PiLp.smul_apply, smul_eq_mul, permStateN_apply',
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => permState_restrict_mul (q s) (c s) (x s)

/-! ### The partial trace -/

/-- Extension of an index by the values `a s` on the last replica (ket and bra). -/
def extend (y : Cfg q t) (a : (s : Fin N) → Fin (q s)) : Cfg q (t + 1) :=
  fun s => (Fin.snoc (α := fun _ => Fin (q s)) (y s).1 (a s),
    Fin.snoc (α := fun _ => Fin (q s)) (y s).2 (a s))

/-- The explicit partial trace over the last replica of every site. -/
def ptrace : Hilb q (t + 1) →ₗ[ℂ] Hilb q t where
  toFun w := WithLp.toLp 2 fun y => ∑ a : (s : Fin N) → Fin (q s), w (extend y a)
  map_add' v w := by ext y; simp [Finset.sum_add_distrib]
  map_smul' c v := by ext y; simp [Finset.mul_sum]

theorem ptrace_apply (w : Hilb q (t + 1)) (y : Cfg q t) :
    ptrace w y = ∑ a : (s : Fin N) → Fin (q s), w (extend y a) := rfl

@[simp] theorem restrict_extend (y : Cfg q t) (a : (s : Fin N) → Fin (q s)) :
    restrict (extend y a) = y := by
  funext s
  ext k <;> simp [restrict, extend]

/-- Splitting an index of `t + 1` replicas into its first `t` replicas and the last ket and bra. -/
def splitLast : Cfg q (t + 1) ≃
    Cfg q t × ((s : Fin N) → Fin (q s)) × ((s : Fin N) → Fin (q s)) where
  toFun x := (restrict x, fun s => (x s).1 (Fin.last t), fun s => (x s).2 (Fin.last t))
  invFun p := fun s => (Fin.snoc (α := fun _ => Fin (q s)) (p.1 s).1 (p.2.1 s),
    Fin.snoc (α := fun _ => Fin (q s)) (p.1 s).2 (p.2.2 s))
  left_inv x := by
    funext s
    ext k
    · induction k using Fin.lastCases <;> simp [restrict]
    · induction k using Fin.lastCases <;> simp [restrict]
  right_inv p := by
    obtain ⟨y, a, b⟩ := p
    ext s k <;> simp [restrict]

/-- `Tr` is the partial trace over the last replica of every site. -/
theorem Tr_eq_ptrace : (Tr : Hilb q (t + 1) →ₗ[ℂ] Hilb q t) = ptrace := by
  symm
  unfold Tr
  rw [LinearMap.eq_adjoint_iff]
  intro w v
  simp only [PiLp.inner_apply, ptrace_apply, iota_apply, RCLike.inner_apply]
  rw [← Fintype.sum_equiv splitLast.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Fintype.sum_prod_type, map_sum, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  have hsymm : ∀ b, splitLast.symm (y, a, b) = fun s =>
      (Fin.snoc (α := fun _ => Fin (q s)) (y s).1 (a s),
        Fin.snoc (α := fun _ => Fin (q s)) (y s).2 (b s)) := fun _ => rfl
  rw [Finset.sum_eq_single a]
  · rw [hsymm]
    have : restrict (extend y a) = y := restrict_extend y a
    simp only [Fin.snoc_last, ite_true, Finset.prod_const_one, mul_one]
    exact congrArg₂ (fun u u' => v u * (starRingEnd ℂ) (w u')) this.symm rfl
  · intro b _ hb
    obtain ⟨s, hs⟩ : ∃ s, a s ≠ b s := by
      by_contra h; push Not at h; exact hb (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ s)]
    · simp
    · simp [hsymm, hs]
  · simp

/-! ### `Tr` on permutation states (Corollary adj) -/

/-- The site-wise constant of `Tr`: `q^{[σ(last) = last]} · q^{-1/2}`. -/
def trConst (q : ℕ) (σ : Perm (Fin (t + 1))) : ℂ :=
  (if σ (Fin.last t) = Fin.last t then (q : ℂ) else 1) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ)

theorem apply_castSucc_eq_castSucc_del (σ : Perm (Fin (t + 1))) (k : Fin t)
    (h : σ (Fin.castSucc k) ≠ Fin.last t) : σ (Fin.castSucc k) = Fin.castSucc (del σ k) := by
  rw [castSucc_del]; simp only [h, ↓reduceIte]

/-- Site-wise partial trace (L168): `Tr_last |σ⟩ = q^{[σ(last) = last]} q^{-1/2} |σ̄⟩`, i.e.
`Tr_last V(σ) = q^{[σ(t)=t]} V(σ̄)` once the normalizations `q^{-t/2}` of the states are included. -/
theorem sum_permState_snoc (q : ℕ) (σ : Perm (Fin (t + 1))) (y : Site q t) :
    ∑ a : Fin q, permState q (t + 1) σ
        (Fin.snoc (α := fun _ => Fin q) y.1 a, Fin.snoc (α := fun _ => Fin q) y.2 a) =
      trConst q σ * permState q t (del σ) y := by
  simp only [permState_apply', eq_comp_symm_iff, trConst]
  by_cases hfix : σ (Fin.last t) = Fin.last t
  · have key : ∀ a : Fin q, (∀ k, Fin.snoc (α := fun _ => Fin q) y.2 a (σ k) =
        Fin.snoc (α := fun _ => Fin q) y.1 a k) ↔ ∀ k, y.2 (del σ k) = y.1 k := by
      intro a
      rw [Fin.forall_fin_succ']
      have hne : ∀ k : Fin t, σ (Fin.castSucc k) ≠ Fin.last t := fun k h' =>
        Fin.castSucc_ne_last k (σ.injective (h'.trans hfix.symm))
      simp only [hfix, Fin.snoc_last, and_true]
      refine forall_congr' fun k => ?_
      rw [apply_castSucc_eq_castSucc_del σ k (hne k), Fin.snoc_castSucc, Fin.snoc_castSucc]
    simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hfix, ↓reduceIte, permNorm_succ]
    split_ifs <;> ring
  · obtain ⟨m, j0, hm, hj0, hdel⟩ := exists_perm_castSucc_eq hfix
    have key : ∀ a : Fin q, (∀ k, Fin.snoc (α := fun _ => Fin q) y.2 a (σ k) =
        Fin.snoc (α := fun _ => Fin q) y.1 a k) ↔ a = y.2 j0 ∧ ∀ k, y.2 (del σ k) = y.1 k := by
      intro a
      rw [Fin.forall_fin_succ']
      simp only [hj0, Fin.snoc_last, Fin.snoc_castSucc]
      constructor
      · rintro ⟨H, Hl⟩
        refine ⟨Hl.symm, fun k => ?_⟩
        by_cases hk : k = m
        · subst hk
          have := H k
          rw [hm, Fin.snoc_last] at this
          rw [hdel, Hl]; exact this
        · have hne : σ (Fin.castSucc k) ≠ Fin.last t := fun h' =>
            hk (Fin.castSucc_injective _ (σ.injective (h'.trans hm.symm)))
          have := H k
          rwa [apply_castSucc_eq_castSucc_del σ k hne, Fin.snoc_castSucc] at this
      · rintro ⟨rfl, D⟩
        refine ⟨fun k => ?_, rfl⟩
        by_cases hk : k = m
        · subst hk
          rw [hm, Fin.snoc_last, ← hdel, D]
        · have hne : σ (Fin.castSucc k) ≠ Fin.last t := fun h' =>
            hk (Fin.castSucc_injective _ (σ.injective (h'.trans hm.symm)))
          rw [apply_castSucc_eq_castSucc_del σ k hne, Fin.snoc_castSucc, D]
    simp only [key, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hfix, one_mul,
      permNorm_succ]
    split_ifs <;> ring

/-- `Tr |c⟩ = (∏ₓ q^{[σₓ(last) = last]} q^{-1/2}) |c̄⟩` (Corollary adj, L159–169; L168). -/
theorem Tr_permStateN (c : Fin N → Perm (Fin (t + 1))) :
    Tr (permStateN q (t + 1) c) =
      (∏ s, trConst (q s) (c s)) • permStateN q t (fun s => del (c s)) := by
  ext y
  rw [Tr_eq_ptrace, ptrace_apply, PiLp.smul_apply, smul_eq_mul, permStateN_apply',
    ← Finset.prod_mul_distrib]
  simp only [permStateN_apply']
  calc ∑ a : (s : Fin N) → Fin (q s), ∏ s, permState (q s) (t + 1) (c s) (extend y a s)
      = ∏ s, ∑ b : Fin (q s), permState (q s) (t + 1) (c s)
          (Fin.snoc (α := fun _ => Fin (q s)) (y s).1 b,
            Fin.snoc (α := fun _ => Fin (q s)) (y s).2 b) :=
        (Fintype.prod_sum (fun s b => permState (q s) (t + 1) (c s)
          (Fin.snoc (α := fun _ => Fin (q s)) (y s).1 b,
            Fin.snoc (α := fun _ => Fin (q s)) (y s).2 b))).symm
    _ = _ := Finset.prod_congr rfl fun s _ => sum_permState_snoc (q s) (c s) (y s)

/-- `Tr ∘ ι = (∏ₓ qₓ) · id` (L165). -/
theorem Tr_iota (v : Hilb q t) : Tr (iota v) = ((∏ s, q s : ℕ) : ℂ) • v := by
  ext y
  rw [Tr_eq_ptrace, ptrace_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [iota_apply, restrict_extend]
  have h1 : ∀ a : (s : Fin N) → Fin (q s), (∏ s, if (extend y a s).1 (Fin.last t) =
      (extend y a s).2 (Fin.last t) then (1 : ℂ) else 0) = 1 := fun a =>
    Finset.prod_eq_one fun s _ => by simp [extend]
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul]

/-- `⟨ι u, ι v⟩ = (∏ₓ qₓ) ⟨u, v⟩` (L165). -/
theorem inner_iota_iota (u v : Hilb q t) :
    inner ℂ (iota u) (iota v) = ((∏ s, q s : ℕ) : ℂ) * inner ℂ u v := by
  rw [← LinearMap.adjoint_inner_right, ← Tr, Tr_iota, inner_smul_right]

theorem norm_iota_sq (v : Hilb q t) : ‖iota v‖ ^ 2 = ((∏ s, q s : ℕ) : ℝ) * ‖v‖ ^ 2 := by
  have h := inner_iota_iota v v
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖iota v‖ ^ 2 : ℝ) : ℂ) = ((((∏ s, q s : ℕ) : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at h ⊢; exact h
  exact Complex.ofReal_injective h2

/-- `ι` is injective when every `qₓ ≥ 1` (L165). -/
theorem iota_injective (hq : ∀ s, 0 < q s) :
    Function.Injective (iota : Hilb q t →ₗ[ℂ] Hilb q (t + 1)) := by
  intro u v h
  have hc : ((∏ s, q s : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => (hq s).ne')
  have := congrArg Tr h
  rw [Tr_iota, Tr_iota] at this
  exact smul_right_injective _ hc this

/-! ### Axiom (A1) -/

/-- (A1) for `L`: `ι L(g) = L(incl g) ι` (L47, L166). -/
theorem iota_L (g : Perm (Fin t)) (v : Hilb q t) : iota (L g v) = L (incl g) (iota v) := by
  ext x
  rw [iota_apply, L_apply, L_apply, iota_apply]
  have : restrict (fun s => ((x s).1, (x s).2 ∘ ⇑(incl g))) =
      fun s => ((restrict x s).1, (restrict x s).2 ∘ ⇑g) := by
    funext s; ext k <;> simp [restrict]
  rw [this]
  simp

/-- (A1) for `R`: `ι R(h) = R(incl h) ι` (L47, L166). -/
theorem iota_R (h : Perm (Fin t)) (v : Hilb q t) : iota (R h v) = R (incl h) (iota v) := by
  ext x
  rw [iota_apply, R_apply, R_apply, iota_apply]
  have : restrict (fun s => ((x s).1 ∘ ⇑(incl h), (x s).2)) =
      fun s => ((restrict x s).1 ∘ ⇑h, (restrict x s).2) := by
    funext s; ext k <;> simp [restrict]
  rw [this]
  simp

/-! ### Axiom (A2) -/

/-- Restriction of an index of `t + k` replicas to the first `t`. -/
def restrictN {k : ℕ} (x : Cfg q (t + k)) : Cfg q t :=
  fun s => ((x s).1 ∘ Fin.castAdd k, (x s).2 ∘ Fin.castAdd k)

/-- Ket and bra indices agree on the replicas `≥ t` of every site. -/
def DiagFrom (t : ℕ) {k : ℕ} (x : Cfg q (t + k)) : Prop :=
  ∀ s, ∀ m : Fin (t + k), t ≤ m.val → (x s).1 m = (x s).2 m

open Classical in
/-- Explicit form of `ι^{(k)}`: `(ι^{(k)} v)(x) = [ket = bra on the last k replicas] v(x|_t)`. -/
theorem iotaPow_apply (k : ℕ) (v : Hilb q t) (x : Cfg q (t + k)) :
    iotaPow k v x = if DiagFrom t x then v (restrictN x) else 0 := by
  classical
  induction k with
  | zero =>
    have hD : DiagFrom t x := fun s m hm => absurd m.isLt (by omega)
    simp only [hD, ↓reduceIte]
    rfl
  | succ k ih =>
    show iota (iotaPow k v) x = _
    rw [iota_apply, ih, Fintype.prod_boole]
    have hr : restrictN (restrict x) = restrictN x := by
      funext s; ext i <;> simp [restrictN, restrict] <;> rfl
    have hD : (DiagFrom t (restrict x) ∧
        ∀ s, (x s).1 (Fin.last (t + k)) = (x s).2 (Fin.last (t + k))) ↔ DiagFrom t x := by
      constructor
      · rintro ⟨h1, h2⟩ s m hm
        induction m using Fin.lastCases with
        | last => exact h2 s
        | cast m => exact h1 s m (by simpa using hm)
      · intro h
        exact ⟨fun s m hm => h s _ (by simpa using hm),
          fun s => h s _ (by simp)⟩
    rw [hr, ← hD]
    by_cases h1 : DiagFrom t (restrict x) <;>
      by_cases h2 : ∀ s, (x s).1 (Fin.last (t + k)) = (x s).2 (Fin.last (t + k)) <;>
      simp [h1, h2]

/-- A permutation fixing the first `t` points pointwise preserves the points `≥ t`. -/
theorem le_apply_iff {k : ℕ} {π : Perm (Fin (t + k))}
    (hπ : ∀ i : Fin t, π (Fin.castAdd k i) = Fin.castAdd k i) (m : Fin (t + k)) :
    t ≤ (π m).val ↔ t ≤ m.val := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have := hπ ⟨m, hm⟩
    have e : Fin.castAdd k ⟨m, hm⟩ = m := Fin.ext rfl
    rw [e] at this
    rw [this] at h
    omega
  · intro h
    by_contra hm
    push Not at hm
    have := hπ ⟨π m, hm⟩
    have e : Fin.castAdd k ⟨(π m).val, hm⟩ = π m := Fin.ext rfl
    rw [e] at this
    have := π.injective this
    rw [this] at hm
    omega

/-- (A2) (L48, L166): `L(π) R(π) ι^{(k)} = ι^{(k)}` for every `π ∈ S_{t+k}` fixing the first `t` points. -/
theorem L_R_iotaPow {k : ℕ} (π : Perm (Fin (t + k)))
    (hπ : ∀ i : Fin t, π (Fin.castAdd k i) = Fin.castAdd k i) (v : Hilb q t) :
    L π (R π (iotaPow k v)) = iotaPow k v := by
  classical
  ext x
  rw [L_apply, R_apply, iotaPow_apply, iotaPow_apply]
  have hr : restrictN (fun s => ((x s).1 ∘ π, (x s).2 ∘ π)) = restrictN x := by
    funext s; ext i <;> simp [restrictN, hπ]
  have hD : DiagFrom t (fun s => ((x s).1 ∘ π, (x s).2 ∘ π)) ↔ DiagFrom t x := by
    constructor
    · intro h s m hm
      have := h s (π.symm m) (by rw [← le_apply_iff hπ]; simpa using hm)
      simpa using this
    · intro h s m hm
      exact h s (π m) ((le_apply_iff hπ m).2 hm)
  simp only [hr, hD]

/-! ### Invariant subspaces -/

/-- A linear map sending each `|c⟩`, `c ∈ A`, to a multiple of `|φ c⟩` with `φ c ∈ B` maps
`span{|c⟩ : c ∈ A}` into `span{|c⟩ : c ∈ B}`. -/
theorem mem_span_of_permStateN {t t' : ℕ} (f : Hilb q t →ₗ[ℂ] Hilb q t')
    (A : Set (Fin N → Perm (Fin t))) (B : Set (Fin N → Perm (Fin t')))
    (φ : (Fin N → Perm (Fin t)) → Fin N → Perm (Fin t')) (a : (Fin N → Perm (Fin t)) → ℂ)
    (hf : ∀ c, f (permStateN q t c) = a c • permStateN q t' (φ c)) (hφ : ∀ c ∈ A, φ c ∈ B)
    {v : Hilb q t} (hv : v ∈ Submodule.span ℂ (permStateN q t '' A)) :
    f v ∈ Submodule.span ℂ (permStateN q t' '' B) := by
  refine (Submodule.map_span_le f _ _).2 ?_ (Submodule.mem_map_of_mem hv)
  rintro _ ⟨c, hc, rfl⟩
  rw [hf]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ c, hφ c hc, rfl⟩)

theorem permSpan_eq_span_image (q : Fin N → ℕ) (t : ℕ) :
    permSpan q t = Submodule.span ℂ (permStateN q t '' Set.univ) := by
  rw [Set.image_univ]; rfl

variable {π : Setoid (Fin N)}

theorem mem_cfgOf_iff (c : Fin N → Perm (Fin t)) : c ∈ cfgOf t π ↔ π ≤ coinc c := by
  rw [Setoid.le_def]
  exact ⟨fun h x y hxy => Setoid.ker_def.2 (h x y hxy), fun h x y hxy => Setoid.ker_def.1 (h hxy)⟩

theorem L_mem_S (g : Perm (Fin t)) {v : Hilb q t} (hv : v ∈ S q t π) : L g v ∈ S q t π :=
  mem_span_of_permStateN (L g) _ _ (fun c x => g * c x) (fun _ => 1)
    (fun c => by rw [one_smul, L_permStateN]) (fun c hc x y hxy => by simp [hc x y hxy]) hv

theorem R_mem_S (h : Perm (Fin t)) {v : Hilb q t} (hv : v ∈ S q t π) : R h v ∈ S q t π :=
  mem_span_of_permStateN (R h) _ _ (fun c x => c x * h⁻¹) (fun _ => 1)
    (fun c => by rw [one_smul, R_permStateN]) (fun c hc x y hxy => by simp [hc x y hxy]) hv

theorem iota_mem_S {v : Hilb q t} (hv : v ∈ S q t π) : iota v ∈ S q (t + 1) π :=
  mem_span_of_permStateN iota _ _ (fun c x => incl (c x)) (fun _ => ∏ s, ((Real.sqrt (q s) : ℝ) : ℂ))
    iota_permStateN (fun c hc x y hxy => by simp [hc x y hxy]) hv

theorem Tr_mem_S {w : Hilb q (t + 1)} (hw : w ∈ S q (t + 1) π) : Tr w ∈ S q t π :=
  mem_span_of_permStateN Tr _ _ (fun c x => del (c x)) (fun c => ∏ s, trConst (q s) (c s))
    Tr_permStateN (fun c hc x y hxy => by simp [hc x y hxy]) hw

theorem L_mem_permSpan (g : Perm (Fin t)) {v : Hilb q t} (hv : v ∈ permSpan q t) :
    L g v ∈ permSpan q t := by
  rw [permSpan_eq_span_image] at hv ⊢
  exact mem_span_of_permStateN (L g) _ _ (fun c x => g * c x) (fun _ => 1)
    (fun c => by rw [one_smul, L_permStateN]) (fun _ _ => Set.mem_univ _) hv

theorem R_mem_permSpan (h : Perm (Fin t)) {v : Hilb q t} (hv : v ∈ permSpan q t) :
    R h v ∈ permSpan q t := by
  rw [permSpan_eq_span_image] at hv ⊢
  exact mem_span_of_permStateN (R h) _ _ (fun c x => c x * h⁻¹) (fun _ => 1)
    (fun c => by rw [one_smul, R_permStateN]) (fun _ _ => Set.mem_univ _) hv

theorem iota_mem_permSpan {v : Hilb q t} (hv : v ∈ permSpan q t) : iota v ∈ permSpan q (t + 1) := by
  rw [permSpan_eq_span_image] at hv ⊢
  exact mem_span_of_permStateN iota _ _ (fun c x => incl (c x))
    (fun _ => ∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) iota_permStateN (fun _ _ => Set.mem_univ _) hv

theorem Tr_mem_permSpan {w : Hilb q (t + 1)} (hw : w ∈ permSpan q (t + 1)) :
    Tr w ∈ permSpan q t := by
  rw [permSpan_eq_span_image] at hw ⊢
  exact mem_span_of_permStateN Tr _ _ (fun c x => del (c x)) (fun c => ∏ s, trConst (q s) (c s))
    Tr_permStateN (fun _ _ => Set.mem_univ _) hw

/-! ### `P_π` is admissible (Lemma Padm) -/

/-- If `T` maps `K` into `K'` and a map `T'` with `⟨T x, y⟩ = ⟨x, T' y⟩` maps `K'` into `K`, then
`T` intertwines the orthogonal projections: `P_{K'} T = T P_K`. -/
theorem starProjection_map_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (K : Submodule ℂ E) (K' : Submodule ℂ F)
    [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection] (T : E →ₗ[ℂ] F) (T' : F →ₗ[ℂ] E)
    (hadj : ∀ x y, inner ℂ (T x) y = inner ℂ x (T' y)) (hT : ∀ v ∈ K, T v ∈ K')
    (hT' : ∀ w ∈ K', T' w ∈ K) (v : E) : K'.starProjection (T v) = T (K.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hT _ (K.starProjection_apply_mem v)) fun w hw => ?_
  rw [← map_sub, hadj]
  exact Submodule.starProjection_inner_eq_zero (K := K) v _ (hT' w hw)

/-- `P_π` commutes with `L(g)` (Lemma Padm, L186). -/
theorem P_L (g : Perm (Fin t)) (v : Hilb q t) : P q t π (L g v) = L g (P q t π v) :=
  starProjection_map_eq _ _ (L g) (L g⁻¹) (inner_L g) (fun _ hv => L_mem_S g hv)
    (fun _ hw => L_mem_S g⁻¹ hw) v

/-- `P_π` commutes with `R(h)` (Lemma Padm, L186). -/
theorem P_R (h : Perm (Fin t)) (v : Hilb q t) : P q t π (R h v) = R h (P q t π v) :=
  starProjection_map_eq _ _ (R h) (R h⁻¹) (inner_R h) (fun _ hv => R_mem_S h hv)
    (fun _ hw => R_mem_S h⁻¹ hw) v

/-- `P_π ι = ι P_π` (Lemma Padm, L187–188). -/
theorem P_iota (v : Hilb q t) : P q (t + 1) π (iota v) = iota (P q t π v) :=
  starProjection_map_eq _ _ iota Tr (fun x y => (LinearMap.adjoint_inner_right iota x y).symm)
    (fun _ hv => iota_mem_S hv) (fun _ hw => Tr_mem_S hw) v

/-- `Tr P_π = P_π Tr` (Lemma Padm, L189). -/
theorem P_Tr (w : Hilb q (t + 1)) : P q t π (Tr w) = Tr (P q (t + 1) π w) :=
  starProjection_map_eq _ _ Tr iota (fun x y => LinearMap.adjoint_inner_left iota y x)
    (fun _ hw => Tr_mem_S hw) (fun _ hv => iota_mem_S hv) w

/-! ### Labels -/

/-- The pair partition relates `a, b` iff `a = b` or `{a, b} = {x, y}`. -/
theorem pairSetoid_iff (x y a b : Fin N) :
    pairSetoid x y a b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rw [pairSetoid, Setoid.ker_def]
  by_cases ha : a = y <;> by_cases hb : b = y <;> simp only [ha, hb, ↓reduceIte] <;>
    aesop

/-- Complete derangements (BrickworkGap's `𝔇_N`) are coderanged. -/
theorem completeDerangement_subset_coderanged (N t : ℕ) :
    completeDerangement N t ⊆ coderanged N t := by
  rintro c hc ⟨a, b, h⟩
  exact hc ⟨b, fun i j => (h i).trans (h j).symm⟩

/-- For `N ≥ 1`, the note's coderanged configurations `R_t` are BrickworkGap's complete
derangements `𝔇_N`. (At `N = 0` they differ: `coderanged 0 t = ∅` for `t ≥ 1`.) -/
theorem coderanged_eq_completeDerangement (hN : 0 < N) (t : ℕ) :
    coderanged N t = completeDerangement N t := by
  refine Set.Subset.antisymm ?_ (completeDerangement_subset_coderanged N t)
  rintro c hc ⟨k, hk⟩
  exact hc ⟨c ⟨0, hN⟩ k, k, fun x => hk x ⟨0, hN⟩⟩

/-- A configuration is not coderanged iff it has a common partial matching of size `1`. -/
theorem not_mem_coderanged_iff (c : Fin N → Perm (Fin t)) :
    c ∉ coderanged N t ↔ HasMatching c 1 := by
  simp only [coderanged, Set.mem_ofPred_eq, not_not, HasMatching]
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩,
      ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩, fun x _ => h x⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a 0, b 0, fun x => h x 0⟩

/-! ### Forms matching `Levels/Statement.lean` (`Tower`, `Tower.A2`, `Tower.Admissible`) -/

/-- (A1) for `L` as an equality of maps. -/
theorem iota_comp_L (g : Perm (Fin t)) :
    (iota ∘ₗ L g : Hilb q t →ₗ[ℂ] Hilb q (t + 1)) = L (incl g) ∘ₗ iota :=
  LinearMap.ext (iota_L g)

/-- (A1) for `R` as an equality of maps. -/
theorem iota_comp_R (h : Perm (Fin t)) :
    (iota ∘ₗ R h : Hilb q t →ₗ[ℂ] Hilb q (t + 1)) = R (incl h) ∘ₗ iota :=
  LinearMap.ext (iota_R h)

/-- The two ways of saying that `π ∈ S_{t+k}` fixes the first `t` points agree. -/
theorem fixFirst_iff {k : ℕ} (π : Perm (Fin (t + k))) :
    (∀ i : Fin (t + k), (i : ℕ) < t → π i = i) ↔
      ∀ i : Fin t, π (Fin.castAdd k i) = Fin.castAdd k i := by
  constructor
  · intro h i
    exact h _ i.isLt
  · intro h i hi
    have := h ⟨i, hi⟩
    rwa [show (Fin.castAdd k ⟨i, hi⟩ : Fin (t + k)) = i from Fin.ext rfl] at this

/-- (A2) in the shape of `Tower.A2`: `L(π) R(π) ι^{(k)} = ι^{(k)}` as maps. -/
theorem L_R_iotaPow' {k : ℕ} (π : Perm (Fin (t + k)))
    (hπ : ∀ i : Fin (t + k), (i : ℕ) < t → π i = i) :
    (L π ∘ₗ R π ∘ₗ iotaPow k : Hilb q t →ₗ[ℂ] Hilb q (t + k)) = iotaPow k :=
  LinearMap.ext (L_R_iotaPow π ((fixFirst_iff π).1 hπ))

theorem P_comp_L (g : Perm (Fin t)) :
    ((P q t π : Hilb q t →ₗ[ℂ] Hilb q t)) ∘ₗ L g = L g ∘ₗ (P q t π : Hilb q t →ₗ[ℂ] Hilb q t) :=
  LinearMap.ext (P_L g)

theorem P_comp_R (h : Perm (Fin t)) :
    ((P q t π : Hilb q t →ₗ[ℂ] Hilb q t)) ∘ₗ R h = R h ∘ₗ (P q t π : Hilb q t →ₗ[ℂ] Hilb q t) :=
  LinearMap.ext (P_R h)

theorem P_comp_iota :
    ((P q (t + 1) π : Hilb q (t + 1) →ₗ[ℂ] Hilb q (t + 1))) ∘ₗ iota =
      iota ∘ₗ (P q t π : Hilb q t →ₗ[ℂ] Hilb q t) :=
  LinearMap.ext P_iota

theorem Tr_comp_P :
    Tr ∘ₗ (P q (t + 1) π : Hilb q (t + 1) →ₗ[ℂ] Hilb q (t + 1)) =
      (P q t π : Hilb q t →ₗ[ℂ] Hilb q t) ∘ₗ Tr :=
  LinearMap.ext fun w => (P_Tr w).symm

/-! ### The configuration space `permSpan` (README: the tower's `H t`) -/

/-- `L` restricted to `permSpan`, as a representation. -/
def Lc : Perm (Fin t) →* Module.End ℂ (permSpan q t) where
  toFun g := (L g).restrict fun _ hv => L_mem_permSpan g hv
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

/-- `R` restricted to `permSpan`, as a representation. -/
def Rc : Perm (Fin t) →* Module.End ℂ (permSpan q t) where
  toFun h := (R h).restrict fun _ hv => R_mem_permSpan h hv
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

/-- `ι` restricted to `permSpan`. -/
def iotac : permSpan q t →ₗ[ℂ] permSpan q (t + 1) :=
  iota.restrict fun _ hv => iota_mem_permSpan hv

/-- `Tr` restricted to `permSpan`. -/
def Trc : permSpan q (t + 1) →ₗ[ℂ] permSpan q t :=
  Tr.restrict fun _ hw => Tr_mem_permSpan hw

@[simp] theorem coe_Lc (g : Perm (Fin t)) (v : permSpan q t) : (Lc g v : Hilb q t) = L g v := rfl

@[simp] theorem coe_Rc (h : Perm (Fin t)) (v : permSpan q t) : (Rc h v : Hilb q t) = R h v := rfl

@[simp] theorem coe_iotac (v : permSpan q t) : (iotac v : Hilb q (t + 1)) = iota (v : Hilb q t) :=
  rfl

@[simp] theorem coe_Trc (w : permSpan q (t + 1)) : (Trc w : Hilb q t) = Tr (w : Hilb q (t + 1)) :=
  rfl

theorem Lc_comp_Rc (g h : Perm (Fin t)) :
    (Lc g ∘ₗ Rc h : Module.End ℂ (permSpan q t)) = Rc h ∘ₗ Lc g :=
  LinearMap.ext fun _ => rfl

/-- The restricted `L` is unitary. -/
theorem adjoint_Lc (g : Perm (Fin t)) :
    LinearMap.adjoint (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q t) (Lc g) =
      (Lc (q := q) g⁻¹ : permSpan q t →ₗ[ℂ] permSpan q t) := by
  symm
  refine (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q t) _ _).2 ?_
  intro v w
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_Lc, coe_Lc, inner_L, inv_inv]

/-- The restricted `R` is unitary. -/
theorem adjoint_Rc (h : Perm (Fin t)) :
    LinearMap.adjoint (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q t) (Rc h) =
      (Rc (q := q) h⁻¹ : permSpan q t →ₗ[ℂ] permSpan q t) := by
  symm
  refine (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q t) _ _).2 ?_
  intro v w
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_Rc, coe_Rc, inner_R, inv_inv]

/-- The adjoint of the restricted `ι` (the tower's `Tr`) is the restricted `Tr`. -/
theorem adjoint_iotac :
    LinearMap.adjoint (𝕜 := ℂ) (E := permSpan q t) (F := permSpan q (t + 1)) iotac =
      (Trc : permSpan q (t + 1) →ₗ[ℂ] permSpan q t) := by
  symm
  refine (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := permSpan q (t + 1)) (F := permSpan q t) _ _).2 ?_
  intro w v
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_Trc, coe_iotac]
  exact LinearMap.adjoint_inner_left iota (v : Hilb q t) (w : Hilb q (t + 1))

theorem iotac_comp_Lc (g : Perm (Fin t)) :
    (iotac ∘ₗ Lc g : permSpan q t →ₗ[ℂ] permSpan q (t + 1)) = Lc (incl g) ∘ₗ iotac :=
  LinearMap.ext fun v => Subtype.ext (iota_L g (v : Hilb q t))

theorem iotac_comp_Rc (h : Perm (Fin t)) :
    (iotac ∘ₗ Rc h : permSpan q t →ₗ[ℂ] permSpan q (t + 1)) = Rc (incl h) ∘ₗ iotac :=
  LinearMap.ext fun v => Subtype.ext (iota_R h (v : Hilb q t))

/-- The iterate of `iotac`, with the recursion of `Tower.iotaPow`. -/
def iotaPowc : (k : ℕ) → permSpan q t →ₗ[ℂ] permSpan q (t + k)
  | 0 => LinearMap.id
  | k + 1 => iotac ∘ₗ iotaPowc k

@[simp] theorem coe_iotaPowc (k : ℕ) (v : permSpan q t) :
    (iotaPowc k v : Hilb q (t + k)) = iotaPow k (v : Hilb q t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (iotac (iotaPowc k v) : Hilb q (t + k + 1)) = iota (iotaPow k (v : Hilb q t))
    rw [coe_iotac, ih]

/-- (A2) on `permSpan`, in the shape of `Tower.A2`. -/
theorem Lc_Rc_iotaPowc {k : ℕ} (π : Perm (Fin (t + k)))
    (hπ : ∀ i : Fin (t + k), (i : ℕ) < t → π i = i) :
    (Lc π ∘ₗ Rc π ∘ₗ iotaPowc k : permSpan q t →ₗ[ℂ] permSpan q (t + k)) = iotaPowc k :=
  LinearMap.ext fun v => Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_Lc, coe_Rc, coe_iotaPowc]
    exact L_R_iotaPow π ((fixFirst_iff π).1 hπ) _

theorem S_le_permSpan : S q t π ≤ permSpan q t :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem P_mem_S (v : Hilb q t) : P q t π v ∈ S q t π :=
  Submodule.starProjection_apply_mem _ v

/-- `P_π` restricted to `permSpan`. -/
def Pc (π : Setoid (Fin N)) : Module.End ℂ (permSpan q t) :=
  (P q t π : Hilb q t →ₗ[ℂ] Hilb q t).restrict fun v _ => S_le_permSpan (P_mem_S v)

@[simp] theorem coe_Pc (v : permSpan q t) : (Pc π v : Hilb q t) = P q t π v := rfl

/-- Lemma Padm on `permSpan`, in the shape of `Tower.Admissible`. -/
theorem Pc_comp_Lc (g : Perm (Fin t)) :
    (Pc π ∘ₗ Lc g : Module.End ℂ (permSpan q t)) = Lc g ∘ₗ Pc π :=
  LinearMap.ext fun v => Subtype.ext (P_L g (v : Hilb q t))

theorem Pc_comp_Rc (h : Perm (Fin t)) :
    (Pc π ∘ₗ Rc h : Module.End ℂ (permSpan q t)) = Rc h ∘ₗ Pc π :=
  LinearMap.ext fun v => Subtype.ext (P_R h (v : Hilb q t))

theorem Pc_comp_iotac :
    (Pc π ∘ₗ iotac : permSpan q t →ₗ[ℂ] permSpan q (t + 1)) = iotac ∘ₗ Pc π :=
  LinearMap.ext fun v => Subtype.ext (P_iota (v : Hilb q t))

theorem Trc_comp_Pc :
    (Trc ∘ₗ Pc π : permSpan q (t + 1) →ₗ[ℂ] permSpan q t) = Pc π ∘ₗ Trc :=
  LinearMap.ext fun w => Subtype.ext <| by
    simp only [LinearMap.comp_apply, coe_Trc, coe_Pc]
    exact (P_Tr (w : Hilb q (t + 1))).symm

/-! ### `ι^{(k)}` on permutation states and matchings (towards Lemma Jcomb, L194–195) -/

theorem inclPow_castAdd (k : ℕ) (σ : Perm (Fin t)) (i : Fin t) :
    inclPow k σ (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show (Fin.castAdd (k + 1) i : Fin (t + (k + 1))) = Fin.castSucc (Fin.castAdd k i) from
      Fin.ext rfl]
    show incl (inclPow k σ) _ = _
    rw [incl_apply_castSucc, ih]
    rfl

theorem inclPow_natAdd (k : ℕ) (σ : Perm (Fin t)) (j : Fin k) :
    inclPow k σ (Fin.natAdd t j) = Fin.natAdd t j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    show incl (inclPow k σ) _ = _
    induction j using Fin.lastCases with
    | last =>
      rw [show (Fin.natAdd t (Fin.last k) : Fin (t + (k + 1))) = Fin.last (t + k) from
        Fin.ext rfl, incl_apply_last]
    | cast j =>
      rw [show (Fin.natAdd t (Fin.castSucc j) : Fin (t + (k + 1))) =
        Fin.castSucc (Fin.natAdd t j) from Fin.ext rfl, incl_apply_castSucc, ih]

/-- `ι^{(k)} |c⟩ = (∏ₓ √qₓ)^k |incl^{(k)} ∘ c⟩`. -/
theorem iotaPow_permStateN (k : ℕ) (c : Fin N → Perm (Fin t)) :
    iotaPow k (permStateN q t c) =
      (∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) ^ k •
        permStateN q (t + k) (fun s => inclPow k (c s)) := by
  induction k with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ k ih =>
    show iota (iotaPow k (permStateN q t c)) = _
    rw [ih, map_smul, iota_permStateN, smul_smul, ← pow_succ]
    rfl

/-- `L(g) R(h) ι^{(k)} |c⟩ = (∏ₓ √qₓ)^k |g · incl^{(k)}(c) · h⁻¹⟩`. -/
theorem L_R_iotaPow_permStateN {k : ℕ} (g h : Perm (Fin (t + k))) (c : Fin N → Perm (Fin t)) :
    L g (R h (iotaPow k (permStateN q t c))) =
      (∏ s, ((Real.sqrt (q s) : ℝ) : ℂ)) ^ k •
        permStateN q (t + k) (fun s => g * inclPow k (c s) * h⁻¹) := by
  rw [iotaPow_permStateN, map_smul, map_smul, R_permStateN, L_permStateN]
  simp only [mul_assoc]

/-- A permutation fixing the last `k` points is `incl^{(k)}` of a permutation. -/
theorem exists_inclPow_eq {k : ℕ} (τ : Perm (Fin (t + k)))
    (hτ : ∀ j : Fin k, τ (Fin.natAdd t j) = Fin.natAdd t j) :
    ∃ σ : Perm (Fin t), inclPow k σ = τ := by
  induction k with
  | zero => exact ⟨τ, rfl⟩
  | succ k ih =>
    have hl : τ (Fin.last (t + k)) = Fin.last (t + k) := by
      have := hτ (Fin.last k)
      rwa [show (Fin.natAdd t (Fin.last k) : Fin (t + (k + 1))) = Fin.last (t + k) from
        Fin.ext rfl] at this
    obtain ⟨g, rfl⟩ := (apply_last_eq_last_iff τ).1 hl
    obtain ⟨σ, hσ⟩ := ih g fun j => by
      have := hτ (Fin.castSucc j)
      rw [show (Fin.natAdd t (Fin.castSucc j) : Fin (t + (k + 1))) =
        Fin.castSucc (Fin.natAdd t j) from Fin.ext rfl, incl_apply_castSucc] at this
      exact Fin.castSucc_injective _ this
    exact ⟨σ, by rw [← hσ]; rfl⟩

/-- Any two embeddings into a finite type differ by a permutation. -/
theorem exists_perm_comp_eq {α κ : Type*} [Fintype α] (e₁ e₂ : κ ↪ α) :
    ∃ g : Perm α, ∀ i, g (e₁ i) = e₂ i := by
  classical
  let e : {x // x ∈ Set.range e₁} ≃ {x // x ∈ Set.range e₂} :=
    (Equiv.ofInjective e₁ e₁.injective).symm.trans (Equiv.ofInjective e₂ e₂.injective)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
  simp [e, Equiv.ofInjective_symm_apply]

/-- `g · incl^{(k)}(c) · h⁻¹` has the common matching `h(t + i) ↦ g(t + i)` of size `k`. -/
theorem hasMatching_inclPow {k : ℕ} (g h : Perm (Fin (t + k))) (c : Fin N → Perm (Fin t)) :
    HasMatching (fun x => g * inclPow k (c x) * h⁻¹) k :=
  ⟨⟨fun i => g (Fin.natAdd t i), g.injective.comp (Fin.natAdd_injective k t)⟩,
    ⟨fun i => h (Fin.natAdd t i), h.injective.comp (Fin.natAdd_injective k t)⟩,
    fun x i => by simp [Perm.mul_apply, inclPow_natAdd]⟩

/-- A configuration has a common matching of size `k` iff it is `g · incl^{(k)}(c) · h⁻¹` site-wise
for some `g, h ∈ S_{t+k}` and `c : Fin N → S_t`; with `L_R_iotaPow_permStateN` this identifies the
states `L(g) R(h) ι^{(k)} |c⟩` with the `|c'⟩`, `HasMatching c' k`, up to nonzero factors. -/
theorem hasMatching_iff {k : ℕ} (c' : Fin N → Perm (Fin (t + k))) :
    HasMatching c' k ↔ ∃ (g h : Perm (Fin (t + k))) (c : Fin N → Perm (Fin t)),
      c' = fun x => g * inclPow k (c x) * h⁻¹ := by
  constructor
  · rintro ⟨a, b, hab⟩
    let e : Fin k ↪ Fin (t + k) := ⟨Fin.natAdd t, Fin.natAdd_injective k t⟩
    obtain ⟨g, hg⟩ := exists_perm_comp_eq e a
    obtain ⟨h, hh⟩ := exists_perm_comp_eq e b
    have hfix : ∀ x, ∃ σ, inclPow k σ = g⁻¹ * c' x * h := fun x =>
      exists_inclPow_eq _ fun j => by
        have hgj : g (Fin.natAdd t j) = a j := hg j
        have hhj : h (Fin.natAdd t j) = b j := hh j
        rw [Perm.mul_apply, Perm.mul_apply, hhj, hab x j, ← hgj]
        simp
    choose σ hσ using hfix
    refine ⟨g, h, σ, funext fun x => ?_⟩
    rw [hσ x]
    simp [mul_assoc]
  · rintro ⟨g, h, c, rfl⟩
    exact hasMatching_inclPow g h c

end BrauerLevels
