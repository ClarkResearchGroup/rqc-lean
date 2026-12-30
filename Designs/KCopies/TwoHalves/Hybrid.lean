import RqcLean.Channel.Cascade.Call
import Designs.KCopies.TwoHalves.Basic

/-!
# The two-block lift: the hybrid argument

Steps L6 and L7 of `Notes/plans/CASCADE_PLAN.md`. A fixed-word experiment `c` on a word `w` of length `r ≤ k` is run
on `U = g₁ᴴ g₂`. Each query `Q(U)` is two calls, one to each factor: `Q(g₁ᴴ g₂)` is `sndOp(g₁) · fstOp(g₂)` or
`sndOp(g₂) · fstOp(g₁)` (`Query.apply_split`). Let `τ` carry the degrees up to `k`, let `ν` be left invariant on the
moments of `τ`, and let `μᵢ` and `ν` satisfy the overlap bound with `ηᵢ`. Then the real experiment (`g₁ ∼ μ₁`, `g₂ ∼ μ₂`)
and the ideal one (`g₁, g₂ ∼ ν`) differ in total variation by at most `(2r + 1)(√(2η₁) + √(2η₂))`.

Sources: `two-factor-cascade-strong-designs.pdf` (22 Dec 2026), section 4; Anthropic note 000117, "Two weak make one
strong, against quantum queries" (github.com/anthropics/crypto-notes, MIT / CC0), Theorem 4.2 and the Lean files
`TwoWeak/Adaptive/{Hybrid, Compact}.lean`, from which the order of the hybrids is adapted.

## Pure dynamics

The input `ρ = B Bᴴ` is purified to the vector `(s, (z, ·)) ↦ B s z` with a reference `z` (`vin`). The channel of round
`j` is replaced by its Stinespring isometry `x ↦ ∑ᵢ Kᵢ x ⊗ |i⟩` (`dil`), which records the Kraus index in the
environment `Env j = (Reg × α) × (Fin j → κ)`. `psi w c v₀ U j` is the state after `j` rounds; `kOutput` is its partial
trace over the environment (`ptr_psi`), so `kProb w c U o = ‖(Sₒ ⊗ 1) psi‖²` when `Mₒ = Sₒᴴ Sₒ`
(`kProb_eq_vecNormSq`).

## Main results

* `hybrid_tv_le`: the total variation bound above (L7).
* `kProb_mem_moments_right`, `kProb_mem_moments_left`: `g ↦ kProb w c (A g) o` and `g ↦ kProb w c (gᴴ B) o` are
  moment functions of `τ`.
* `mul_mem_degSpan`: bidegrees add under products; `polyDegLe_psi`: the state after `j` rounds has degree at most `j`.
-/

open Matrix Rqc.Cascade
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q : ℕ}

/-! ## Degree -/

section Degree

theorem parRep_mul_parRep (a b a' b' : ℕ) (U : Matrix (Reg n q) (Reg n q) ℂ) (x y : PReg n q a b)
    (x' y' : PReg n q a' b') :
    parRep a b U x y * parRep a' b' U x' y' =
      parRep (a + a') (b + b') U (Fin.append x.1 x'.1, Fin.append x.2 x'.2)
        (Fin.append y.1 y'.1, Fin.append y.2 y'.2) := by
  simp only [parRep, of_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  ring

/-- Bidegrees add under products. -/
theorem mul_mem_degSpan {a b a' b' : ℕ} {f f' : UG (Reg n q) → ℂ} (hf : f ∈ degSpan n q a b)
    (hf' : f' ∈ degSpan n q a' b') : f * f' ∈ degSpan n q (a + a') (b + b') := by
  have h := Submodule.mul_mem_mul hf hf'
  rw [degSpan, degSpan, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  intro F hF
  obtain ⟨_, ⟨p, rfl⟩, _, ⟨p', rfl⟩, rfl⟩ := Set.mem_mul.1 hF
  exact Submodule.subset_span ⟨((Fin.append p.1.1 p'.1.1, Fin.append p.1.2 p'.1.2),
    (Fin.append p.2.1 p'.2.1, Fin.append p.2.2 p'.2.2)), funext fun U => (parRep_mul_parRep _ _ _ _ _ _ _ _ _).symm⟩

theorem entry_mem_degSpan (x y : Reg n q) :
    (fun g : UG (Reg n q) => (g : Matrix (Reg n q) (Reg n q) ℂ) x y) ∈ degSpan n q 1 0 :=
  Submodule.subset_span ⟨((fun _ => x, Fin.elim0), (fun _ => y, Fin.elim0)), funext fun U => by simp [parRep]⟩

theorem star_entry_mem_degSpan (x y : Reg n q) :
    (fun g : UG (Reg n q) => star ((g : Matrix (Reg n q) (Reg n q) ℂ) x y)) ∈ degSpan n q 0 1 :=
  Submodule.subset_span ⟨((Fin.elim0, fun _ => x), (Fin.elim0, fun _ => y)), funext fun U => by simp [parRep]⟩

theorem const_mem_degSpan (c : ℂ) : (fun _ : UG (Reg n q) => c) ∈ degSpan n q 0 0 := by
  have h : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ degSpan n q 0 0 :=
    Submodule.subset_span ⟨((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0)), funext fun U => by simp [parRep]⟩
  convert (degSpan n q 0 0).smul_mem c h using 1
  funext g; simp

/-- Every entry of `F` has one bidegree `(a, b)` with `a + b ≤ d`. -/
def PolyDegLe {X : Type} (d : ℕ) (F : UG (Reg n q) → X → ℂ) : Prop :=
  ∃ a b, a + b ≤ d ∧ ∀ x, (fun g => F g x) ∈ degSpan n q a b

theorem polyDegLe_const {X : Type} (v : X → ℂ) : PolyDegLe (n := n) (q := q) 0 fun _ => v :=
  ⟨0, 0, le_rfl, fun x => const_mem_degSpan (v x)⟩

theorem polyDegLe_zero {X : Type} (d : ℕ) : PolyDegLe (n := n) (q := q) d fun _ => (0 : X → ℂ) :=
  ⟨0, 0, Nat.zero_le _, fun _ => Submodule.zero_mem _⟩

theorem PolyDegLe.mono {X : Type} {d d' : ℕ} (h : d ≤ d') {F : UG (Reg n q) → X → ℂ} (hF : PolyDegLe d F) : PolyDegLe d' F :=
  let ⟨a, b, hab, hF⟩ := hF
  ⟨a, b, hab.trans h, hF⟩

theorem PolyDegLe.mulVec_const {X X' : Type} [Fintype X] {d : ℕ} {F : UG (Reg n q) → X → ℂ} (hF : PolyDegLe d F)
    (M : Matrix X' X ℂ) : PolyDegLe d fun g => M *ᵥ F g := by
  obtain ⟨a, b, hab, h⟩ := hF
  refine ⟨a, b, hab, fun x => ?_⟩
  convert (degSpan n q a b).sum_mem (t := Finset.univ) fun y _ => (degSpan n q a b).smul_mem (M x y) (h y) using 1
  funext g; simp [mulVec, dotProduct, Finset.sum_apply]

/-- Every entry of the matrix family `P` lies in `S`. -/
def LinFam {ι ι' : Type} (S : Submodule ℂ (UG (Reg n q) → ℂ)) (P : UG (Reg n q) → Matrix ι ι' ℂ) : Prop :=
  ∀ x y, (fun g => P g x y) ∈ S

theorem PolyDegLe.mulVec_linFam {X X' : Type} [Fintype X] {d a' b' : ℕ} {F : UG (Reg n q) → X → ℂ} (hF : PolyDegLe d F)
    {P : UG (Reg n q) → Matrix X' X ℂ} (hP : LinFam (degSpan n q a' b') P) :
    PolyDegLe (d + (a' + b')) fun g => P g *ᵥ F g := by
  obtain ⟨a, b, hab, h⟩ := hF
  refine ⟨a' + a, b' + b, by omega, fun x => ?_⟩
  convert (degSpan n q (a' + a) (b' + b)).sum_mem (t := Finset.univ) fun y _ => mul_mem_degSpan (hP x y) (h y)
    using 1
  funext g; simp [mulVec, dotProduct, Finset.sum_apply]

theorem PolyDegLe.isCoeff {Y X : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k d : ℕ}
    (hτ : CarriesDeg τ k) (hd : d ≤ k) {F : UG (Reg n q) → X → ℂ} (hF : PolyDegLe d F) : IsCoeff τ F := by
  obtain ⟨a, b, hab, h⟩ := hF
  exact fun x => hτ a b (hab.trans hd) (h x)

theorem linFam_id : LinFam (degSpan n q 1 0) fun g : UG (Reg n q) => (g : Matrix (Reg n q) (Reg n q) ℂ) :=
  entry_mem_degSpan

theorem linFam_transpose :
    LinFam (degSpan n q 1 0) fun g : UG (Reg n q) => (g : Matrix (Reg n q) (Reg n q) ℂ)ᵀ :=
  fun x y => entry_mem_degSpan y x

theorem linFam_conjTranspose :
    LinFam (degSpan n q 0 1) fun g : UG (Reg n q) => (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ :=
  fun x y => star_entry_mem_degSpan y x

theorem linFam_map_star :
    LinFam (degSpan n q 0 1) fun g : UG (Reg n q) => (g : Matrix (Reg n q) (Reg n q) ℂ).map star :=
  fun x y => star_entry_mem_degSpan x y

theorem LinFam.mul_left {ι ι' ι'' : Type} [Fintype ι'] {S : Submodule ℂ (UG (Reg n q) → ℂ)}
    {P : UG (Reg n q) → Matrix ι' ι'' ℂ} (hP : LinFam S P) (A : Matrix ι ι' ℂ) : LinFam S fun g => A * P g :=
  fun x y => by
    convert S.sum_mem (t := Finset.univ) fun z _ => S.smul_mem (A x z) (hP z y) using 1
    funext g; simp [Matrix.mul_apply, Finset.sum_apply]

theorem LinFam.mul_right {ι ι' ι'' : Type} [Fintype ι'] {S : Submodule ℂ (UG (Reg n q) → ℂ)}
    {P : UG (Reg n q) → Matrix ι ι' ℂ} (hP : LinFam S P) (B : Matrix ι' ι'' ℂ) : LinFam S fun g => P g * B :=
  fun x y => by
    convert S.sum_mem (t := Finset.univ) fun z _ => S.smul_mem (B z y) (hP x z) using 1
    funext g; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]

theorem LinFam.kronecker_one {ι ι' E : Type} [DecidableEq E] {S : Submodule ℂ (UG (Reg n q) → ℂ)}
    {P : UG (Reg n q) → Matrix ι ι' ℂ} (hP : LinFam S P) : LinFam S fun g => P g ⊗ₖ (1 : Matrix E E ℂ) :=
  fun x y => by
    convert S.smul_mem ((1 : Matrix E E ℂ) x.2 y.2) (hP x.1 y.1) using 1
    funext g; simp only [kroneckerMap_apply, Pi.smul_apply, smul_eq_mul]; ring

end Degree

/-! ## The two calls of a query -/

section Calls

variable {ι : Type}

theorem map_star_mul' [Fintype ι] (A B : Matrix ι ι ℂ) : (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.mul_apply]

theorem transpose_conjTranspose_eq_map_star (A : Matrix ι ι ℂ) : Aᴴᵀ = A.map star := by
  ext i j; simp

theorem map_star_conjTranspose_eq_transpose (A : Matrix ι ι ℂ) : Aᴴ.map star = Aᵀ := by
  ext i j; simp

theorem conjTranspose_map_star_mul_self [Fintype ι] (A : Matrix ι ι ℂ) : (A.map star)ᴴ * A.map star = (Aᴴ * A)ᵀ := by
  ext i j; simp [Matrix.mul_apply, mul_comm]

theorem conjTranspose_transpose_mul_self [Fintype ι] (A : Matrix ι ι ℂ) : Aᵀᴴ * Aᵀ = (A * Aᴴ)ᵀ := by
  ext i j; simp [Matrix.mul_apply, mul_comm]

/-- The operation that the first of the two calls of a query applies to its factor. -/
def _root_.StrongDesign.Query.fstOp : Query → Matrix ι ι ℂ → Matrix ι ι ℂ
  | .fwd, g => g
  | .trans, g => g.map star
  | .adj, g => g
  | .conj, g => g.map star

/-- The operation that the second call of a query applies to its factor. -/
def _root_.StrongDesign.Query.sndOp : Query → Matrix ι ι ℂ → Matrix ι ι ℂ
  | .fwd, g => gᴴ
  | .trans, g => gᵀ
  | .adj, g => gᴴ
  | .conj, g => gᵀ

/-- Whether the first call of a query goes to the second factor. -/
def _root_.StrongDesign.Query.fstTwo : Query → Bool
  | .fwd => true
  | .trans => false
  | .adj => false
  | .conj => true

/-- **A query is two calls.** `Q(g₁ᴴ g₂)` is `sndOp(g₁) · fstOp(g₂)` or `sndOp(g₂) · fstOp(g₁)`. -/
theorem Query.apply_split [Fintype ι] (Q : Query) (g₁ g₂ : Matrix ι ι ℂ) :
    Q.apply (g₁ᴴ * g₂) = if Q.fstTwo then Q.sndOp g₁ * Q.fstOp g₂ else Q.sndOp g₂ * Q.fstOp g₁ := by
  cases Q
  · simp [Query.apply, Query.fstTwo, Query.sndOp, Query.fstOp]
  · simp [Query.apply, Query.fstTwo, Query.sndOp, Query.fstOp, transpose_mul, transpose_conjTranspose_eq_map_star]
  · simp [Query.apply, Query.fstTwo, Query.sndOp, Query.fstOp, conjTranspose_mul]
  · show (g₁ᴴ * g₂).map star = g₁ᵀ * g₂.map star
    rw [map_star_mul', map_star_conjTranspose_eq_transpose]

theorem Query.fstOp_mul [Fintype ι] (Q : Query) (A B : Matrix ι ι ℂ) : Q.fstOp (A * B) = Q.fstOp A * Q.fstOp B := by
  cases Q <;> simp [Query.fstOp]

theorem Query.fstOp_isometry [Fintype ι] [DecidableEq ι] (Q : Query) {g : Matrix ι ι ℂ} (hg : g ∈ unitaryGroup ι ℂ) :
    (Q.fstOp g)ᴴ * Q.fstOp g = 1 := by
  have h := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup hg
  cases Q <;> simp only [Query.fstOp, h, conjTranspose_map_star_mul_self, transpose_one]

theorem Query.sndOp_isometry [Fintype ι] [DecidableEq ι] (Q : Query) {g : Matrix ι ι ℂ} (hg : g ∈ unitaryGroup ι ℂ) :
    (Q.sndOp g)ᴴ * Q.sndOp g = 1 := by
  have h := Rqc.mul_conjTranspose_self_of_mem_unitaryGroup hg
  cases Q <;> simp only [Query.sndOp, conjTranspose_conjTranspose, h, conjTranspose_transpose_mul_self, transpose_one]

theorem Query.linFam_fstOp (Q : Query) :
    ∃ a b, a + b = 1 ∧ LinFam (degSpan n q a b) fun g : UG (Reg n q) => Q.fstOp (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases Q
  exacts [⟨1, 0, rfl, linFam_id⟩, ⟨0, 1, rfl, linFam_map_star⟩, ⟨1, 0, rfl, linFam_id⟩, ⟨0, 1, rfl, linFam_map_star⟩]

theorem Query.linFam_sndOp (Q : Query) :
    ∃ a b, a + b = 1 ∧ LinFam (degSpan n q a b) fun g : UG (Reg n q) => Q.sndOp (g : Matrix (Reg n q) (Reg n q) ℂ) := by
  cases Q
  exacts [⟨0, 1, rfl, linFam_conjTranspose⟩, ⟨1, 0, rfl, linFam_transpose⟩, ⟨0, 1, rfl, linFam_conjTranspose⟩,
    ⟨1, 0, rfl, linFam_transpose⟩]

theorem Query.linFam_apply_mul_left (Q : Query) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    ∃ a b, a + b = 1 ∧ LinFam (degSpan n q a b) fun g : UG (Reg n q) => Q.apply (A * (g : Matrix (Reg n q) (Reg n q) ℂ)) := by
  cases Q
  · exact ⟨1, 0, rfl, linFam_id.mul_left A⟩
  · refine ⟨1, 0, rfl, ?_⟩
    simp only [Query.apply, transpose_mul]
    exact linFam_transpose.mul_right Aᵀ
  · refine ⟨0, 1, rfl, ?_⟩
    simp only [Query.apply, conjTranspose_mul]
    exact linFam_conjTranspose.mul_right Aᴴ
  · refine ⟨0, 1, rfl, ?_⟩
    simp only [Query.apply, map_star_mul']
    exact linFam_map_star.mul_left (A.map star)

theorem Query.linFam_apply_conjTranspose_mul (Q : Query) (B : Matrix (Reg n q) (Reg n q) ℂ) :
    ∃ a b, a + b = 1 ∧
      LinFam (degSpan n q a b) fun g : UG (Reg n q) => Q.apply ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B) := by
  cases Q
  · exact ⟨0, 1, rfl, linFam_conjTranspose.mul_right B⟩
  · refine ⟨0, 1, rfl, ?_⟩
    simp only [Query.apply, transpose_mul, transpose_conjTranspose_eq_map_star]
    exact linFam_map_star.mul_left Bᵀ
  · refine ⟨1, 0, rfl, ?_⟩
    simp only [Query.apply, conjTranspose_mul, conjTranspose_conjTranspose]
    exact linFam_id.mul_left Bᴴ
  · refine ⟨1, 0, rfl, ?_⟩
    simp only [Query.apply, map_star_mul', map_star_conjTranspose_eq_transpose]
    exact linFam_transpose.mul_right (B.map star)

end Calls

/-! ## Pure dynamics -/

section Pure

/-- The matrix of a vector on `H × E`, with rows in `H`. -/
def reshape {H E : Type} (v : H × E → ℂ) : Matrix H E ℂ := of fun s e => v (s, e)

/-- The partial trace over `E` of `|v⟩⟨v|`. -/
def ptr {H E : Type} [Fintype E] (v : H × E → ℂ) : Matrix H H ℂ := reshape v * (reshape v)ᴴ

theorem mul_conjTranspose_self_apply {H E : Type} [Fintype E] (A : Matrix H E ℂ) (s s' : H) :
    (A * Aᴴ) s s' = ∑ e, A s e * star (A s' e) := by
  simp [Matrix.mul_apply]

theorem reshape_kronecker_one_mulVec {H H' E : Type} [Fintype H] [Fintype E] [DecidableEq E] (M : Matrix H' H ℂ)
    (v : H × E → ℂ) : reshape ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) = M * reshape v := by
  ext s e
  rw [reshape, of_apply, kronecker_one_mulVec_apply]
  simp [mulVec, dotProduct, Matrix.mul_apply, reshape]

theorem ptr_kronecker_one_mulVec {H E : Type} [Fintype H] [Fintype E] [DecidableEq E] (M : Matrix H H ℂ)
    (v : H × E → ℂ) : ptr ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) = M * ptr v * Mᴴ := by
  rw [ptr, ptr, reshape_kronecker_one_mulVec, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The expectation of `M` in the partial trace is the expectation of `M ⊗ 1` in the vector. -/
theorem trace_mul_ptr {H E : Type} [Fintype H] [Fintype E] [DecidableEq E] (M : Matrix H H ℂ) (v : H × E → ℂ) :
    (M * ptr v).trace = star v ⬝ᵥ ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) := by
  have h1 (s : H) (e : E) : ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) (s, e) = (M * reshape v) s e := by
    rw [← reshape_kronecker_one_mulVec]; rfl
  rw [ptr, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := (reshape v)ᴴ), conjTranspose_apply, dotProduct,
    Fintype.sum_prod_type, Pi.star_apply, h1]
  rw [Finset.sum_comm]
  rfl

variable {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]

/-- The environment after `j` rounds: a reference for the input, and the Kraus index of each round. -/
abbrev Env (n q : ℕ) (α κ : Type) (j : ℕ) := (Reg n q × α) × (Fin j → κ)

/-- The space of the pure state after `j` rounds. -/
abbrev Sp (n q : ℕ) (α κ : Type) (j : ℕ) := (Reg n q × α) × Env n q α κ j

/-- `M ⊗ 1` on register, ancilla and environment. -/
def qx (α E : Type) [DecidableEq α] [DecidableEq E] (M : Matrix (Reg n q) (Reg n q) ℂ) :
    Matrix ((Reg n q × α) × E) ((Reg n q × α) × E) ℂ :=
  (M ⊗ₖ (1 : Matrix α α ℂ)) ⊗ₖ (1 : Matrix E E ℂ)

omit [Fintype κ] [DecidableEq κ] in
theorem qx_mul (E : Type) [Fintype E] [DecidableEq E] (A B : Matrix (Reg n q) (Reg n q) ℂ) :
    qx α E (A * B) = qx α E A * qx α E B := by
  simp only [qx, ← mul_kronecker_mul, Matrix.mul_one]

omit [Fintype κ] [DecidableEq κ] in
theorem qx_isometry (E : Type) [Fintype E] [DecidableEq E] {M : Matrix (Reg n q) (Reg n q) ℂ} (hM : Mᴴ * M = 1) :
    (qx α E M)ᴴ * qx α E M = 1 :=
  conjTranspose_kronecker_one_mul_self (conjTranspose_kronecker_one_mul_self hM)

omit [Fintype α] [Fintype κ] [DecidableEq κ] in
theorem LinFam.toQx (α E : Type) [DecidableEq α] [DecidableEq E] {S : Submodule ℂ (UG (Reg n q) → ℂ)}
    {P : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ} (hP : LinFam S P) : LinFam S fun g => qx α E (P g) :=
  (hP.kronecker_one (E := α)).kronecker_one (E := E)

/-- The Stinespring isometry `x ↦ ∑ᵢ Kᵢ x ⊗ |i⟩`. -/
def stine {H : Type} (K : κ → Matrix H H ℂ) : Matrix (H × κ) H ℂ := of fun a t => K a.2 a.1 t

omit [DecidableEq κ] in
theorem stine_isometry {H : Type} [Fintype H] [DecidableEq H] {K : κ → Matrix H H ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1) :
    (stine K)ᴴ * stine K = 1 := by
  rw [← hK]; ext t t'
  simp only [Matrix.mul_apply, conjTranspose_apply, stine, of_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] in
/-- The environment after `j + 1` rounds is that after `j` rounds and one Kraus index. -/
def envEquiv (n q : ℕ) (α κ : Type) (j : ℕ) : Sp n q α κ (j + 1) ≃ ((Reg n q × α) × κ) × Env n q α κ j where
  toFun a := ((a.1, a.2.2 0), (a.2.1, Fin.tail a.2.2))
  invFun b := (b.1.1, (b.2.1, Fin.cons b.1.2 b.2.2))
  left_inv a := by simp
  right_inv b := by simp

/-- The Stinespring isometry of a round, from the state after `j` rounds to the state after `j + 1` rounds. -/
def dil (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) (j : ℕ) :
    Matrix (Sp n q α κ (j + 1)) (Sp n q α κ j) ℂ :=
  (stine K ⊗ₖ (1 : Matrix (Env n q α κ j) (Env n q α κ j) ℂ)).submatrix (envEquiv n q α κ j) id

theorem dil_isometry {K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ} (hK : ∑ i, (K i)ᴴ * K i = 1) (j : ℕ) :
    (dil K j)ᴴ * dil K j = 1 := by
  rw [dil, conjTranspose_submatrix, submatrix_mul_equiv,
    conjTranspose_kronecker_one_mul_self (stine_isometry hK), submatrix_id_id]

theorem dil_mulVec_apply (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) (j : ℕ) (v : Sp n q α κ j → ℂ)
    (s z : Reg n q × α) (p : Fin (j + 1) → κ) :
    (dil K j *ᵥ v) (s, (z, p)) = ∑ t, K (p 0) s t * v (t, (z, Fin.tail p)) := by
  have e : (dil K j *ᵥ v) (s, (z, p)) =
      ((stine K ⊗ₖ (1 : Matrix (Env n q α κ j) (Env n q α κ j) ℂ)) *ᵥ v) ((s, p 0), (z, Fin.tail p)) := rfl
  rw [e, kronecker_one_mulVec_apply]
  simp [mulVec, dotProduct, stine]

omit [DecidableEq α] [DecidableEq κ] in
theorem sum_env_succ {j : ℕ} {β : Type} [AddCommMonoid β] (F : κ → Env n q α κ j → β) :
    ∑ e : Env n q α κ (j + 1), F (e.2 0) (e.1, Fin.tail e.2) = ∑ i, ∑ e, F i e := by
  have h (z : Reg n q × α) :
      (∑ p : Fin (j + 1) → κ, F (p 0) (z, Fin.tail p)) = ∑ i, ∑ p : Fin j → κ, F i (z, p) := by
    rw [← (Fin.consEquiv fun _ : Fin (j + 1) => κ).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv]
  rw [Fintype.sum_prod_type]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

theorem ptr_dil (K : κ → Matrix (Reg n q × α) (Reg n q × α) ℂ) (j : ℕ) (v : Sp n q α κ j → ℂ) :
    ptr (dil K j *ᵥ v) = krausApply K (ptr v) := by
  have e (i : κ) : K i * ptr v * (K i)ᴴ = (K i * reshape v) * (K i * reshape v)ᴴ := by
    rw [ptr, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hr (s : Reg n q × α) (x : Env n q α κ (j + 1)) :
      reshape (dil K j *ᵥ v) s x = (K (x.2 0) * reshape v) s (x.1, Fin.tail x.2) := by
    obtain ⟨z, p⟩ := x
    rw [reshape, of_apply, dil_mulVec_apply]
    simp [Matrix.mul_apply, reshape]
  ext s s'
  rw [krausApply, Matrix.sum_apply]
  simp only [e]
  simp only [ptr, mul_conjTranspose_self_apply, hr]
  exact sum_env_succ fun i x => (K i * reshape v) s x * star ((K i * reshape v) s' x)

/-- The purified input `(s, (z, ·)) ↦ B s z`. -/
def vin (B : Matrix (Reg n q × α) (Reg n q × α) ℂ) : Sp n q α κ 0 → ℂ := fun p => B p.1 p.2.1

omit [DecidableEq α] [DecidableEq κ] in
theorem ptr_vin (B : Matrix (Reg n q × α) (Reg n q × α) ℂ) : ptr (vin (κ := κ) B) = B * Bᴴ := by
  ext s s'
  rw [ptr, mul_conjTranspose_self_apply, mul_conjTranspose_self_apply, Fintype.sum_prod_type]
  simp [reshape, vin]

variable {r : ℕ}

/-- The state after `j` rounds of the purified experiment, on the matrix `U`. -/
def psi (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    (j : ℕ) → Sp n q α κ j → ℂ
  | 0 => v₀
  | j + 1 => if h : j < r then
      qx α (Env n q α κ (j + 1)) ((w ⟨j, h⟩).apply U) *ᵥ (dil (c.K ⟨j, h⟩) j *ᵥ psi w c v₀ U j) else 0

theorem psi_succ (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) {j : ℕ} (hj : j < r)
    (U : Matrix (Reg n q) (Reg n q) ℂ) :
    psi w c v₀ U (j + 1) =
      qx α (Env n q α κ (j + 1)) ((w ⟨j, hj⟩).apply U) *ᵥ (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ U j) := by
  rw [psi, dite_eq_left_of_eq_true (eq_true hj)]

/-- The mixed state after `j` rounds, round by round. -/
def outP (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ℕ → Matrix (Reg n q × α) (Reg n q × α) ℂ
  | 0 => c.ρ
  | j + 1 => if h : j < r then queryStep (w ⟨j, h⟩) U (c.K ⟨j, h⟩) (outP w c U j) else outP w c U j

omit [DecidableEq κ] in
theorem foldl_eq_outP (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∀ (m : ℕ) (hm : m ≤ r), Fin.foldl m (fun X (i : Fin m) =>
      queryStep (w (Fin.castLE hm i)) U (c.K (Fin.castLE hm i)) X) c.ρ = outP w c U m
  | 0, _ => by simp [outP]
  | m + 1, hm => by
    rw [Fin.foldl_succ_last]
    simp only [Fin.castLE_castSucc]
    rw [foldl_eq_outP w c U m (by omega), outP, dite_eq_left_of_eq_true (eq_true (by omega : m < r))]
    rfl

omit [DecidableEq κ] in
theorem kOutput_eq_outP (w : Word r) (c : KComb n q r α κ Ω) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    kOutput w c U = outP w c U r :=
  foldl_eq_outP w c U r le_rfl

theorem ptr_psi (w : Word r) (c : KComb n q r α κ Ω) {B : Matrix (Reg n q × α) (Reg n q × α) ℂ}
    (hB : B * Bᴴ = c.ρ) (U : Matrix (Reg n q) (Reg n q) ℂ) :
    ∀ j ≤ r, ptr (psi w c (vin B) U j) = outP w c U j
  | 0, _ => by rw [outP, ← hB]; exact ptr_vin B
  | j + 1, hj => by
    have hj' : j < r := by omega
    rw [psi_succ w c _ hj', outP, dite_eq_left_of_eq_true (eq_true hj'), qx, ptr_kronecker_one_mulVec, ptr_dil, ptr_psi w c hB U j (by omega)]
    rfl

/-- **The outcome probabilities as norms.** For `Mₒ = Sₒᴴ Sₒ`, `kProb w c U o = ‖(Sₒ ⊗ 1) psi‖²`. -/
theorem kProb_eq_vecNormSq (w : Word r) (c : KComb n q r α κ Ω) {B : Matrix (Reg n q × α) (Reg n q × α) ℂ}
    (hB : B * Bᴴ = c.ρ) {S : Ω → Matrix (Reg n q × α) (Reg n q × α) ℂ} (hS : ∀ o, (S o)ᴴ * S o = c.M o)
    (U : Matrix (Reg n q) (Reg n q) ℂ) (o : Ω) :
    kProb w c U o =
      vecNormSq ((S o ⊗ₖ (1 : Matrix (Env n q α κ r) (Env n q α κ r) ℂ)) *ᵥ psi w c (vin B) U r) := by
  rw [kProb, kOutput_eq_outP, ← ptr_psi w c hB U r le_rfl, trace_mul_ptr, ← hS, vecNormSq_eq_re]
  congr 1
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul]

theorem vecNormSq_vin (c : KComb n q r α κ Ω) {B : Matrix (Reg n q × α) (Reg n q × α) ℂ} (hB : B * Bᴴ = c.ρ) :
    vecNormSq (vin (κ := κ) B) = 1 := by
  have h := trace_mul_ptr (1 : Matrix (Reg n q × α) (Reg n q × α) ℂ) (vin (κ := κ) B)
  rw [Matrix.one_mul, ptr_vin, hB, c.ρ_trace, one_kronecker_one, one_mulVec] at h
  rw [vecNormSq_eq_re, ← h, Complex.one_re]

/-- The state after `j` rounds has degree at most `j` in `g`, when each letter applied to `F g` has degree `1`. -/
theorem polyDegLe_psi (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ)
    (F : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ)
    (hF : ∀ Q : Query, ∃ a b, a + b = 1 ∧ LinFam (degSpan n q a b) fun g => Q.apply (F g)) :
    ∀ j, PolyDegLe j fun g => psi w c v₀ (F g) j
  | 0 => polyDegLe_const v₀
  | j + 1 => by
    by_cases hj : j < r
    · obtain ⟨a, b, hab, hl⟩ := hF (w ⟨j, hj⟩)
      have h := ((polyDegLe_psi w c v₀ F hF j).mulVec_const (dil (c.K ⟨j, hj⟩) j)).mulVec_linFam
        (hl.toQx α (Env n q α κ (j + 1)))
      rw [hab] at h
      simpa only [psi_succ w c v₀ hj] using h
    · have h0 (U : Matrix (Reg n q) (Reg n q) ℂ) : psi w c v₀ U (j + 1) = 0 := by
        rw [psi, dite_eq_right_of_eq_false (eq_false hj)]
      simp only [h0]
      exact polyDegLe_zero _

end Pure

/-! ## The hybrid argument -/

section Hybrid

variable {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k r : ℕ}

theorem coe_mul_UG {ι : Type} [Fintype ι] [DecidableEq ι] (h g : UG ι) :
    ((h * g : UG ι) : Matrix ι ι ℂ) = (h : Matrix ι ι ℂ) * g := rfl

theorem conjTranspose_mul_mul_cancel (h g₁ g₂ : UG (Reg n q)) :
    ((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * (h * g₂ : UG (Reg n q)) =
      (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂ := by
  have hh : (h : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * h = 1 := Rqc.conjTranspose_mul_self_of_mem_unitaryGroup h.2
  rw [coe_mul_UG, coe_mul_UG, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (g₂ : Matrix (Reg n q) (Reg n q) ℂ), hh, Matrix.one_mul]

/-- A two-variable family of degree at most `d ≤ k` in each variable, on which left multiplication acts by
isometries, is a joint family. -/
theorem joint_of (hτ : CarriesDeg τ k) {d : ℕ} (hd : d ≤ k) {X : Type} [Fintype X]
    [DecidableEq X] {u : UG (Reg n q) → UG (Reg n q) → X → ℂ} (h₁ : ∀ g₂, PolyDegLe d fun g₁ => u g₁ g₂)
    (h₂ : ∀ g₁, PolyDegLe d fun g₂ => u g₁ g₂)
    (hS : ∀ h, ∃ S : Matrix X X ℂ, Sᴴ * S = 1 ∧ ∀ g₁ g₂, u (h * g₁) (h * g₂) = S *ᵥ u g₁ g₂) : Joint τ u where
  c₁ g₂ := (h₁ g₂).isCoeff hτ hd
  c₂ g₁ := (h₂ g₁).isCoeff hτ hd
  upd h g₁ g₂ g₁' g₂' := by
    obtain ⟨S, hS, hu⟩ := hS h
    rw [hu, hu, star_mulVec_dotProduct_mulVec hS]

theorem polyDegLe_psi_left (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) (g₂ : UG (Reg n q)) (j : ℕ) :
    PolyDegLe j fun g₁ : UG (Reg n q) => psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
  polyDegLe_psi w c v₀ (fun g => (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂)
    (fun Q => Query.linFam_apply_conjTranspose_mul Q _) j

theorem polyDegLe_psi_right (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) (g₁ : UG (Reg n q)) (j : ℕ) :
    PolyDegLe j fun g₂ : UG (Reg n q) => psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
  polyDegLe_psi w c v₀ (fun g => (g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g) (fun Q => Query.linFam_apply_mul_left Q _) j

/-- The states of the experiment on `g₁ᴴ g₂` form a joint family. -/
theorem joint_psi (hτ : CarriesDeg τ k) (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) {j : ℕ}
    (hjk : j ≤ k) :
    Joint τ fun g₁ g₂ : UG (Reg n q) => psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
  joint_of (X := Sp n q α κ j) hτ hjk (fun g₂ => polyDegLe_psi_left w c v₀ g₂ j) (fun g₁ => polyDegLe_psi_right w c v₀ g₁ j)
    fun h => ⟨1, by rw [conjTranspose_one, Matrix.one_mul], fun g₁ g₂ => by
      rw [conjTranspose_mul_mul_cancel, one_mulVec]⟩

/-- **One round**: the Stinespring isometry, then the two calls of the query. -/
theorem hdist_round_le {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J]
    [DecidableEq J] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}
    {η₁ η₂ : ℝ} {R₁ : Matrix (I₁ ⊕ J) I₁ ℂ} {K₁ : Matrix (I₁ ⊕ J) J ℂ} {R₂ : Matrix (I₂ ⊕ J) I₂ ℂ}
    {K₂ : Matrix (I₂ ⊕ J) J ℂ} (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) {j : ℕ}
    (hj : j < r) (hjk : j + 1 ≤ k)
    (unit : ∀ g₁ g₂ : UG (Reg n q), vecNormSq (psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) = 1) :
    (∀ g₁ g₂ : UG (Reg n q), vecNormSq (psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)) = 1) ∧
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
          psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1)) ≤
        hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
          psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
  have hD := dil_isometry (c.K_tp ⟨j, hj⟩) j
  have d0 : hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
        dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) =
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
        psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) :=
    hdist_mulVec μ₁ R₁ μ₂ R₂ ν K₁ K₂ hD _
  have u0 (g₁ g₂ : UG (Reg n q)) :
      vecNormSq (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) = 1 := by
    rw [vecNormSq_mulVec hD, unit]
  have J0 : Joint τ fun g₁ g₂ : UG (Reg n q) =>
      dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j :=
    joint_of (X := Sp n q α κ (j + 1)) hτ (Nat.le_of_succ_le hjk)
      (fun g₂ => (polyDegLe_psi_left w c v₀ g₂ j).mulVec_const _) (fun g₁ => (polyDegLe_psi_right w c v₀ g₁ j).mulVec_const _)
      fun h => ⟨1, by rw [conjTranspose_one, Matrix.one_mul], fun g₁ g₂ => by
        rw [conjTranspose_mul_mul_cancel, one_mulVec]⟩
  have JS := joint_psi hτ w c v₀ hjk
  have hsucc := psi_succ w c v₀ hj
  generalize w ⟨j, hj⟩ = Q at hsucc
  obtain ⟨a, b, hab, hfst⟩ := Query.linFam_fstOp (n := n) (q := q) Q
  have isoF (g : UG (Reg n q)) : (qx α (Env n q α κ (j + 1)) (Q.fstOp (g : Matrix (Reg n q) (Reg n q) ℂ)))ᴴ *
      qx α (Env n q α κ (j + 1)) (Q.fstOp (g : Matrix (Reg n q) (Reg n q) ℂ)) = 1 :=
    qx_isometry _ (Query.fstOp_isometry Q g.2)
  have isoS (g : UG (Reg n q)) : (qx α (Env n q α κ (j + 1)) (Q.sndOp (g : Matrix (Reg n q) (Reg n q) ℂ)))ᴴ *
      qx α (Env n q α κ (j + 1)) (Q.sndOp (g : Matrix (Reg n q) (Reg n q) ℂ)) = 1 :=
    qx_isometry _ (Query.sndOp_isometry Q g.2)
  have degF {F : UG (Reg n q) → Sp n q α κ (j + 1) → ℂ} (hF : PolyDegLe j F) :
      PolyDegLe (j + 1) fun g => qx α (Env n q α κ (j + 1)) (Q.fstOp (g : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ F g := by
    have h := hF.mulVec_linFam (hfst.toQx α (Env n q α κ (j + 1)))
    rwa [hab] at h
  have equivF (h g₁ g₂ : UG (Reg n q)) (g : UG (Reg n q) → UG (Reg n q)) (hg : g (h * g₁) = h * g g₁) :
      qx α (Env n q α κ (j + 1)) (Q.fstOp ((g (h * g₁) : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ (((h * g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)ᴴ *
            (h * g₂ : UG (Reg n q))) j) =
        qx α (Env n q α κ (j + 1)) (Q.fstOp (h : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (qx α (Env n q α κ (j + 1)) (Q.fstOp ((g g₁ : UG (Reg n q)) : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
            (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j)) := by
    rw [conjTranspose_mul_mul_cancel, hg, coe_mul_UG, Query.fstOp_mul, qx_mul, ← mulVec_mulVec]
  cases hb : Q.fstTwo
  · -- the first call goes to the first factor
    have e (g₁ g₂ : UG (Reg n q)) : psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1) =
        qx α (Env n q α κ (j + 1)) (Q.sndOp (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (qx α (Env n q α κ (j + 1)) (Q.fstOp (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
            (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j)) := by
      rw [hsucc, Query.apply_split, hb, ite_eq_right Bool.false_ne_true, qx_mul, ← mulVec_mulVec]
    have J1 : Joint τ fun g₁ g₂ : UG (Reg n q) =>
        qx α (Env n q α κ (j + 1)) (Q.fstOp (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) :=
      joint_of (X := Sp n q α κ (j + 1)) hτ hjk (fun g₂ => degF ((polyDegLe_psi_left w c v₀ g₂ j).mulVec_const _))
        (fun g₁ => (((polyDegLe_psi_right w c v₀ g₁ j).mulVec_const _).mulVec_const _).mono (Nat.le_succ j))
        fun h => ⟨_, isoF h, fun g₁ g₂ => equivF h g₁ g₂ id rfl⟩
    simp only [e] at JS ⊢
    refine ⟨fun g₁ g₂ => by rw [vecNormSq_mulVec (isoS g₂), vecNormSq_mulVec (isoF g₁), u0], ?_⟩
    rw [← d0]
    exact hdist_call₁₂_le hν h₁ h₂ J0 u0 _ _ isoF isoS J1 JS
  · -- the first call goes to the second factor
    have e (g₁ g₂ : UG (Reg n q)) : psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) (j + 1) =
        qx α (Env n q α κ (j + 1)) (Q.sndOp (g₁ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (qx α (Env n q α κ (j + 1)) (Q.fstOp (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
            (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j)) := by
      rw [hsucc, Query.apply_split, hb, ite_eq_left rfl, qx_mul, ← mulVec_mulVec]
    have J1 : Joint τ fun g₁ g₂ : UG (Reg n q) =>
        qx α (Env n q α κ (j + 1)) (Q.fstOp (g₂ : Matrix (Reg n q) (Reg n q) ℂ)) *ᵥ
          (dil (c.K ⟨j, hj⟩) j *ᵥ psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) :=
      joint_of (X := Sp n q α κ (j + 1)) hτ hjk
        (fun g₂ => (((polyDegLe_psi_left w c v₀ g₂ j).mulVec_const _).mulVec_const _).mono (Nat.le_succ j))
        (fun g₁ => degF ((polyDegLe_psi_right w c v₀ g₁ j).mulVec_const _))
        fun h => ⟨_, isoF h, fun g₁ g₂ => by
          rw [conjTranspose_mul_mul_cancel, coe_mul_UG, Query.fstOp_mul, qx_mul, ← mulVec_mulVec]⟩
    simp only [e] at JS ⊢
    refine ⟨fun g₁ g₂ => by rw [vecNormSq_mulVec (isoS g₁), vecNormSq_mulVec (isoF g₂), u0], ?_⟩
    rw [← d0]
    exact hdist_call₂₁_le hν h₁ h₂ J0 u0 _ _ isoF isoS J1 JS

/-- **The hybrid bound after `j` rounds**: the states stay unit vectors, and the distance between the real and the
ideal experiment is at most `(2j + 1)(√(2η₁) + √(2η₂))`. -/
theorem hdist_psi_le {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J]
    [DecidableEq J] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}
    {η₁ η₂ : ℝ} {R₁ : Matrix (I₁ ⊕ J) I₁ ℂ} {K₁ : Matrix (I₁ ⊕ J) J ℂ} {R₂ : Matrix (I₂ ⊕ J) I₂ ℂ}
    {K₂ : Matrix (I₂ ⊕ J) J ℂ} (hτ : CarriesDeg τ k) (hν : LeftInv τ ν) (h₁ : CloseReg τ μ₁ ν η₁ R₁ K₁)
    (h₂ : CloseReg τ μ₂ ν η₂ R₂ K₂) (hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ) (hr : r ≤ k)
    (w : Word r) (c : KComb n q r α κ Ω) (v₀ : Sp n q α κ 0 → ℂ) (hv₀ : vecNormSq v₀ = 1) :
    ∀ j ≤ r, (∀ g₁ g₂ : UG (Reg n q), vecNormSq (psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) = 1) ∧
      hdist μ₁ R₁ μ₂ R₂ ν K₁ K₂ (fun g₁ g₂ : UG (Reg n q) =>
          psi w c v₀ ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) j) ≤
        (2 * j + 1) * (√(2 * η₁) + √(2 * η₂))
  | 0, _ => ⟨fun _ _ => hv₀, (hdist_const_le (μ₂ := μ₂) hconst h₁.hR h₁.close h₂.hK h₂.close v₀ hv₀).trans_eq
      (by push_cast; ring)⟩
  | j + 1, hj => by
    obtain ⟨u, d⟩ := hdist_psi_le hτ hν h₁ h₂ hconst hr w c v₀ hv₀ j (by omega)
    obtain ⟨u', d'⟩ := hdist_round_le hτ hν h₁ h₂ w c v₀ (by omega : j < r) (by omega) u
    refine ⟨u', d'.trans ?_⟩
    have e : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) =
        (2 * (j : ℝ) + 1) * (√(2 * η₁) + √(2 * η₂)) + (2 * √(2 * η₁) + 2 * √(2 * η₂)) := by
      push_cast; ring
    rw [e]
    linarith

end Hybrid

/-! ## Main results -/

/-- **L7: the hybrid bound.** Let `τ` carry the degrees up to `k`, let `ν` be left invariant on the moments of `τ`, and
let `μᵢ` and `ν` satisfy the overlap bound with `ηᵢ`. Then an experiment with `r ≤ k` queries to `g₁ᴴ g₂` has outcome
distributions under `(μ₁, μ₂)` and under `(ν, ν)` at total variation distance at most `(2r + 1)(√(2η₁) + √(2η₂))`. -/
theorem hybrid_tv_le {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ} {k : ℕ}
    (hτ : CarriesDeg τ k) {I₁ I₂ J : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J]
    [DecidableEq J] {μ₁ : FinLaw (UG (Reg n q)) I₁} {μ₂ : FinLaw (UG (Reg n q)) I₂} {ν : FinLaw (UG (Reg n q)) J}
    (hν : LeftInv τ ν) {η₁ η₂ : ℝ} (h₁ : OverlapBound τ μ₁ ν η₁) (h₂ : OverlapBound τ μ₂ ν η₂) {r : ℕ} (hr : r ≤ k)
    (w : Word r) {α κ Ω : Type} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] [Fintype Ω]
    (c : KComb n q r α κ Ω) :
    tv (fun o => μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
          kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o)
      (fun o => ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
          kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) ≤
      (2 * r + 1) * (√(2 * η₁) + √(2 * η₂)) := by
  obtain ⟨R₁, K₁, c₁⟩ := h₁.exists_closeReg
  obtain ⟨R₂, K₂, c₂⟩ := h₂.exists_closeReg
  have hconst : (fun _ : UG (Reg n q) => (1 : ℂ)) ∈ coeffs τ := hτ 0 0 (Nat.zero_le _) (const_mem_degSpan 1)
  obtain ⟨B, hBpsd, hBB⟩ := exists_posSemidef_mul_self c.ρ_psd
  have hB : B * Bᴴ = c.ρ := by rw [hBpsd.isHermitian.eq, hBB]
  obtain ⟨S, hS, hSsum⟩ := exists_povm_factor c.M c.M_psd c.M_sum
  obtain ⟨hunit, hd⟩ := hdist_psi_le hτ hν c₁ c₂ hconst hr w c (vin B) (vecNormSq_vin c hB) r le_rfl
  have hN := sum_vecNormSq_kronecker (E := Env n q α κ r) S hSsum
  have hT := sum_vecNormSq_kronecker (E := I₁ ⊕ J) _ (sum_vecNormSq_kronecker (E := I₂ ⊕ J) _ hN)
  have hk (g₁ g₂ : UG (Reg n q)) (o : Ω) :=
    kProb_eq_vecNormSq w c hB hS ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o
  have hreal (o : Ω) : (μ₁.avg fun g₁ : UG (Reg n q) => μ₂.avg fun g₂ : UG (Reg n q) =>
      kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) =
      vecNormSq ((((S o ⊗ₖ (1 : Matrix (Env n q α κ r) (Env n q α κ r) ℂ)) ⊗ₖ
        (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)) ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ)) *ᵥ
          pur2 μ₁ R₁ μ₂ R₂ (fun g₁ g₂ : UG (Reg n q) =>
            psi w c (vin B) ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) r)) := by
    rw [vecNormSq_kronecker_mulVec_pur2 μ₁ c₁.hR μ₂ c₂.hR]
    simp only [hk]
  have hideal (o : Ω) : (ν.avg fun g₁ : UG (Reg n q) => ν.avg fun g₂ : UG (Reg n q) =>
      kProb w c ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) o) =
      vecNormSq ((((S o ⊗ₖ (1 : Matrix (Env n q α κ r) (Env n q α κ r) ℂ)) ⊗ₖ
        (1 : Matrix (I₂ ⊕ J) (I₂ ⊕ J) ℂ)) ⊗ₖ (1 : Matrix (I₁ ⊕ J) (I₁ ⊕ J) ℂ)) *ᵥ
          pur2 ν K₁ ν K₂ (fun g₁ g₂ : UG (Reg n q) =>
            psi w c (vin B) ((g₁ : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * g₂) r)) := by
    rw [vecNormSq_kronecker_mulVec_pur2 ν c₁.hK ν c₂.hK]
    simp only [hk]
  unfold tv
  simp only [hreal, hideal]
  refine (half_sum_abs_sub_le _ hT ?_ ?_).trans hd
  · rw [vecNormSq_pur2 μ₁ c₁.hR μ₂ c₂.hR]
    simp only [hunit, FinLaw.avg_const, le_refl]
  · rw [vecNormSq_pur2 ν c₁.hK ν c₂.hK]
    simp only [hunit, FinLaw.avg_const, le_refl]

/-- Outcome probabilities on `F g` are moment functions when each letter applied to `F g` has degree `1`. -/
theorem kProb_mem_moments_of {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ}
    {k : ℕ} (hτ : CarriesDeg τ k) {r : ℕ} (hr : r ≤ k) (w : Word r) {α κ Ω : Type} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] [Fintype Ω] (c : KComb n q r α κ Ω) (o : Ω)
    (F : UG (Reg n q) → Matrix (Reg n q) (Reg n q) ℂ)
    (hF : ∀ Q : Query, ∃ a b, a + b = 1 ∧ LinFam (degSpan n q a b) fun g => Q.apply (F g)) :
    (fun g : UG (Reg n q) => (kProb w c (F g) o : ℂ)) ∈ moments τ := by
  obtain ⟨B, hBpsd, hBB⟩ := exists_posSemidef_mul_self c.ρ_psd
  have hB : B * Bᴴ = c.ρ := by rw [hBpsd.isHermitian.eq, hBB]
  obtain ⟨S, hS, -⟩ := exists_povm_factor c.M c.M_psd c.M_sum
  have hc := ((polyDegLe_psi w c (vin B) F hF r).mulVec_const
    (S o ⊗ₖ (1 : Matrix (Env n q α κ r) (Env n q α κ r) ℂ))).isCoeff hτ hr
  have e : (fun g : UG (Reg n q) => (kProb w c (F g) o : ℂ)) = ∑ x, fun g : UG (Reg n q) =>
      star (((S o ⊗ₖ (1 : Matrix (Env n q α κ r) (Env n q α κ r) ℂ)) *ᵥ psi w c (vin B) (F g) r) x) *
        ((S o ⊗ₖ (1 : Matrix (Env n q α κ r) (Env n q α κ r) ℂ)) *ᵥ psi w c (vin B) (F g) r) x := by
    funext g
    rw [kProb_eq_vecNormSq w c hB hS, ← star_dotProduct_self, Finset.sum_apply]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun x _ => star_mul_mem_moments (hc x) (hc x)

/-- **L7, moments (right translation).** `g ↦ kProb w c (A g) o` is a moment function of `τ`. -/
theorem kProb_mem_moments_right {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ}
    {k : ℕ} (hτ : CarriesDeg τ k) {r : ℕ} (hr : r ≤ k) (w : Word r) {α κ Ω : Type} [Fintype α] [DecidableEq α]
    [Fintype κ] [Fintype Ω] (c : KComb n q r α κ Ω) (o : Ω) (A : Matrix (Reg n q) (Reg n q) ℂ) :
    (fun g : UG (Reg n q) => (kProb w c (A * g) o : ℂ)) ∈ moments τ := by
  classical
  exact kProb_mem_moments_of hτ hr w c o (fun g => A * g) fun Q => Query.linFam_apply_mul_left Q A

/-- **L7, moments (left translation).** `g ↦ kProb w c (gᴴ B) o` is a moment function of `τ`. -/
theorem kProb_mem_moments_left {Y : Type} [Fintype Y] [DecidableEq Y] {τ : UG (Reg n q) →* unitaryGroup Y ℂ}
    {k : ℕ} (hτ : CarriesDeg τ k) {r : ℕ} (hr : r ≤ k) (w : Word r) {α κ Ω : Type} [Fintype α] [DecidableEq α]
    [Fintype κ] [Fintype Ω] (c : KComb n q r α κ Ω) (o : Ω) (B : Matrix (Reg n q) (Reg n q) ℂ) :
    (fun g : UG (Reg n q) => (kProb w c ((g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B) o : ℂ)) ∈ moments τ := by
  classical
  exact kProb_mem_moments_of hτ hr w c o (fun g => (g : Matrix (Reg n q) (Reg n q) ℂ)ᴴ * B)
    fun Q => Query.linFam_apply_conjTranspose_mul Q B

end StrongKDesign

end
