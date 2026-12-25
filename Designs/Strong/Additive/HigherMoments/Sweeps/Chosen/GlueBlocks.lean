import RqcLean.Haar.Weingarten.GluingLower
import Designs.KCopies.Step3RegionsToAll.TwoRegions
import Designs.KCopies.Averages.RegionSplit

/-!
# Gluing of overlapping block twirls in an arbitrary temporal order

Blocks `A_0, …, A_M` of sites cover the register and are applied in this order. Suppose that in some *other*
(spatial) enumeration `e` of the blocks consecutive blocks `A_{e i}`, `A_{e (i+1)}` share a set `C_i` of at least `ℓ`
sites, the `C_i` are pairwise disjoint, and every block has at least `ℓ` sites (`BlockChain`). If `2 t² ≤ q^ℓ` then
the composition of the `t`-copy Haar twirls on the blocks is at most `exp(2 (M+1) t² / q^ℓ)` times the global Haar
twirl in the completely positive order (`groupTwirl_blocks_cpLe`, `regionCE_blocks_cpLe`).

Proof: in the CP order each block twirl is at most `(1 - γ)⁻¹` times the approximate twirl
`X ↦ D^{-t} Σ_σ tr(P_σ† X) P_σ` (`regionTwirl_cpLe_approxMap`). A composition of approximate twirls is a sum over one
permutation per block of kernels which factorize over the sites (`link_blockMat`). The quadratic form of one kernel
is bounded by its weight (`re_qform_blockMat_le`); the weight is at most `q^{-tn} ∏_i q^{-ℓ d(σ_{e i}, σ_{e (i+1)})}`
by the triangle inequality for the transposition distance `d`, applied along the list of blocks containing each site
of `C_i` (`weight_le`), and the sum over all permutations is `t! (1+γ(q^ℓ,t))^M` (`sum_weight_path`).

## Main results

* `seqComp`: composition of a family of maps, index `0` first;
* `BlockChain`: the geometric hypothesis;
* `groupTwirl_blocks_cpLe`: the gluing for representations with the copy ranges of the blocks;
* **`regionCE_blocks_cpLe`**: the gluing for the region twirls of an ordinary sector `(p, 0)` or `(0, p')`.
-/

open MeasureTheory Equiv Equiv.Perm Finset
open scoped Matrix Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign.Chosen

open StrongDesign Rqc Rqc.Weingarten

/-! ## Composition of a family of maps -/

section SeqComp

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The composition `Φ_{m-1} ∘ ⋯ ∘ Φ_0`: index `0` acts first. -/
def seqComp : {m : ℕ} → (Fin m → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)) → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)
  | 0, _ => LinearMap.id
  | m + 1, Φ => Φ (Fin.last m) ∘ₗ seqComp fun i => Φ i.castSucc

omit [Fintype J] [DecidableEq J] in
@[simp] theorem seqComp_zero (Φ : Fin 0 → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)) : seqComp Φ = LinearMap.id := rfl

omit [Fintype J] [DecidableEq J] in
theorem seqComp_succ {m : ℕ} (Φ : Fin (m + 1) → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)) :
    seqComp Φ = Φ (Fin.last m) ∘ₗ seqComp fun i => Φ i.castSucc := rfl

omit [Fintype J] [DecidableEq J] in
theorem isCP_seqComp {m : ℕ} {Φ : Fin m → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)} (h : ∀ i, IsCP (Φ i)) :
    IsCP (seqComp Φ) := by
  induction m with
  | zero => exact isCP_id
  | succ m ih => exact (h _).comp (ih fun i => h _)

omit [Fintype J] [DecidableEq J] in
/-- Termwise CP comparisons multiply along a composition. -/
theorem cpLe_seqComp {m : ℕ} {Φ Ψ : Fin m → (Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)} {c : Fin m → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hΦ : ∀ i, IsCP (Φ i)) (hΨ : ∀ i, IsCP (Ψ i))
    (h : ∀ i, CPLe (Φ i) (((c i : ℝ) : ℂ) • Ψ i)) :
    CPLe (seqComp Φ) (((∏ i, c i : ℝ) : ℂ) • seqComp Ψ) := by
  induction m with
  | zero => simpa using CPLe.refl (LinearMap.id : Matrix J J ℂ →ₗ[ℂ] Matrix J J ℂ)
  | succ m ih =>
    have ih' := ih (Φ := fun i => Φ i.castSucc) (Ψ := fun i => Ψ i.castSucc) (c := fun i => c i.castSucc)
      (fun i => hc _) (fun i => hΦ _) (fun i => hΨ _) (fun i => h _)
    have hcc : (0 : ℂ) ≤ ((c (Fin.last m) : ℝ) : ℂ) := by exact_mod_cast hc _
    have key := CPLe.comp (Γ := Φ (Fin.last m)) (Δ := ((c (Fin.last m) : ℝ) : ℂ) • Ψ (Fin.last m))
      ((hΨ _).smul hcc) (isCP_seqComp fun i => hΦ i.castSucc) (h _) ih'
    rw [seqComp_succ, seqComp_succ, Fin.prod_univ_castSucc]
    have e : ((((c (Fin.last m) : ℝ) : ℂ) • Ψ (Fin.last m)) ∘ₗ
          ((((∏ i : Fin m, c i.castSucc : ℝ)) : ℂ) • seqComp fun i => Ψ i.castSucc)) =
        ((((∏ i : Fin m, c i.castSucc) * c (Fin.last m) : ℝ)) : ℂ) •
          (Ψ (Fin.last m) ∘ₗ seqComp fun i => Ψ i.castSucc) := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      congr 1
      push_cast
      ring
    rwa [e] at key

end SeqComp

/-! ## The relative overlap of two permutations -/

section Rho

variable (q t : ℕ)

/-- `ρ(σ, τ) = q^{-d(σ,τ)}`, written as the fraction of strings fixed by `σ⁻¹ τ`. -/
def rho (σ τ : Perm (Fin t)) : ℝ := (ncnt (Fin q) σ τ : ℝ) / (q : ℝ) ^ t

theorem ncnt_comm {β : Type*} [Fintype β] [DecidableEq β] (σ τ : Perm (Fin t)) : ncnt β σ τ = ncnt β τ σ := by
  unfold ncnt
  congr 1
  exact Finset.filter_congr fun c _ => eq_comm

theorem ncnt_self {β : Type*} [Fintype β] [DecidableEq β] (σ : Perm (Fin t)) :
    ncnt β σ σ = Fintype.card β ^ t := by
  simp [ncnt]

theorem ncnt_le {β : Type*} [Fintype β] [DecidableEq β] (σ τ : Perm (Fin t)) :
    ncnt β σ τ ≤ Fintype.card β ^ t := by
  unfold ncnt
  refine (Finset.card_filter_le _ _).trans ?_
  simp

theorem ncnt_eq_pow_numCycles {β : Type*} [Fintype β] [DecidableEq β] (σ : Perm (Fin t)) :
    ncnt β σ 1 = Fintype.card β ^ numCycles σ := by
  rw [numCycles_eq_card_parts_partition, ← card_fun_comp_perm_eq σ, ncnt, Fintype.card_subtype]
  congr 1

/-- The triangle inequality of the transposition distance, in counting form. -/
theorem ncnt_mul_ncnt_le_group {β : Type*} [Fintype β] [DecidableEq β] [AddCommGroup β] (a b c : Perm (Fin t)) :
    ncnt β a b * ncnt β b c ≤ Fintype.card β ^ t * ncnt β a c := by
  unfold ncnt
  set S := Finset.univ.filter fun f : Fin t → β => f ∘ ⇑a = f ∘ ⇑b with hS
  set T := Finset.univ.filter fun f : Fin t → β => f ∘ ⇑b = f ∘ ⇑c with hT
  set U := Finset.univ.filter fun f : Fin t → β => f ∘ ⇑a = f ∘ ⇑c with hU
  have hcard : (Finset.univ : Finset (Fin t → β)).card = Fintype.card β ^ t := by simp
  rw [← Finset.card_product, ← hcard, mul_comm (Finset.univ : Finset (Fin t → β)).card]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun w => w.1 - w.2)
    (fun _ _ => Finset.mem_univ _) _ fun d _ => ?_
  set F := (S ×ˢ T).filter fun w => w.1 - w.2 = d with hF
  rcases F.eq_empty_or_nonempty with h | ⟨w0, hw0⟩
  · rw [h]; simp
  refine Finset.card_le_card_of_injOn (fun w => w.1 - w0.1) (fun w hw => ?_) (fun w hw w' hw' h => ?_)
  · rw [hF, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, hS, hT] at hw
    rw [hF, Finset.mem_filter, Finset.mem_product, hS, hT] at hw0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw0
    rw [Finset.mem_coe, hU, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd : w.1 - w0.1 = w.2 - w0.2 := by
      have h' : w.1 - w.2 = w0.1 - w0.2 := by rw [hw.2, hw0.2]
      exact sub_eq_sub_iff_sub_eq_sub.1 h'
    have h1 : (w.1 - w0.1) ∘ ⇑a = (w.1 - w0.1) ∘ ⇑b := by
      funext m
      simp only [Function.comp_apply, Pi.sub_apply]
      rw [show w.1 (a m) = w.1 (b m) from congrFun hw.1.1 m,
        show w0.1 (a m) = w0.1 (b m) from congrFun hw0.1.1 m]
    have h2 : (w.2 - w0.2) ∘ ⇑b = (w.2 - w0.2) ∘ ⇑c := by
      funext m
      simp only [Function.comp_apply, Pi.sub_apply]
      rw [show w.2 (b m) = w.2 (c m) from congrFun hw.1.2 m,
        show w0.2 (b m) = w0.2 (c m) from congrFun hw0.1.2 m]
    show (w.1 - w0.1) ∘ ⇑a = (w.1 - w0.1) ∘ ⇑c
    rw [h1, hd, h2]
  · rw [hF, Finset.mem_coe, Finset.mem_filter] at hw hw'
    have h1 : w.1 = w'.1 := sub_left_injective (b := w0.1) h
    refine Prod.ext h1 ?_
    have h2 : w.1 - w.2 = w'.1 - w'.2 := by rw [hw.2, hw'.2]
    rw [h1] at h2
    exact sub_right_injective h2

/-- The same for strings over `Fin q`. -/
theorem ncnt_mul_ncnt_le (hq : 1 ≤ q) (a b c : Perm (Fin t)) :
    ncnt (Fin q) a b * ncnt (Fin q) b c ≤ q ^ t * ncnt (Fin q) a c := by
  have : NeZero q := ⟨by omega⟩
  have h : ∀ σ τ : Perm (Fin t), ncnt (Fin q) σ τ = ncnt (ZMod q) σ τ := by
    intro σ τ
    rw [ncnt_eq σ τ, ncnt_eq_pow_numCycles, ncnt_eq (β := ZMod q) σ τ, ncnt_eq_pow_numCycles, Fintype.card_fin,
      ZMod.card]
  have key := ncnt_mul_ncnt_le_group (β := ZMod q) t a b c
  rwa [ZMod.card, ← h, ← h, ← h] at key

variable {q t}

theorem rho_nonneg (σ τ : Perm (Fin t)) : 0 ≤ rho q t σ τ := by unfold rho; positivity

theorem rho_le_one (hq : 1 ≤ q) (σ τ : Perm (Fin t)) : rho q t σ τ ≤ 1 := by
  have h0 : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (by exact_mod_cast hq) _
  rw [rho, div_le_one h0]
  have := ncnt_le (β := Fin q) t σ τ
  rw [Fintype.card_fin] at this
  exact_mod_cast this

theorem rho_self (hq : 1 ≤ q) (σ : Perm (Fin t)) : rho q t σ σ = 1 := by
  have h0 : (q : ℝ) ^ t ≠ 0 := (pow_pos (by exact_mod_cast hq) _).ne'
  rw [rho, ncnt_self, Fintype.card_fin, Nat.cast_pow, div_self h0]

theorem rho_comm (σ τ : Perm (Fin t)) : rho q t σ τ = rho q t τ σ := by rw [rho, rho, ncnt_comm]

theorem rho_triangle (hq : 1 ≤ q) (a b c : Perm (Fin t)) : rho q t a b * rho q t b c ≤ rho q t a c := by
  have h0 : (0 : ℝ) < (q : ℝ) ^ t := pow_pos (by exact_mod_cast hq) _
  have h : (ncnt (Fin q) a b : ℝ) * ncnt (Fin q) b c ≤ (q : ℝ) ^ t * ncnt (Fin q) a c := by
    exact_mod_cast ncnt_mul_ncnt_le q t hq a b c
  unfold rho
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h0 h0) h0]
  calc (ncnt (Fin q) a b : ℝ) * ncnt (Fin q) b c * (q : ℝ) ^ t
      ≤ (q : ℝ) ^ t * ncnt (Fin q) a c * (q : ℝ) ^ t := mul_le_mul_of_nonneg_right h h0.le
    _ = ncnt (Fin q) a c * ((q : ℝ) ^ t * (q : ℝ) ^ t) := by ring

/-- `Σ_b ρ(a, b)^ℓ = 1 + γ(q^ℓ, t)`. -/
theorem sum_rho_pow (hq : 1 ≤ q) (ℓ : ℕ) (a : Perm (Fin t)) :
    ∑ b : Perm (Fin t), rho q t a b ^ ℓ = 1 + glueGamma (q ^ ℓ) t := by
  have : NeZero (q ^ ℓ) := ⟨(pow_pos (by omega : 0 < q) ℓ).ne'⟩
  have hD : (0 : ℝ) < ((q : ℝ) ^ ℓ) ^ t := pow_pos (pow_pos (by exact_mod_cast hq) _) _
  have h1 : ∀ b : Perm (Fin t), rho q t a b ^ ℓ = (ncnt (Fin (q ^ ℓ)) (a * b⁻¹) 1 : ℝ) / ((q : ℝ) ^ ℓ) ^ t := by
    intro b
    rw [rho, ncnt_eq a b, ncnt_eq_pow_numCycles, ncnt_eq_pow_numCycles, Fintype.card_fin, Fintype.card_fin,
      div_pow]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (numCycles _), mul_comm t]
  rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.sum_div]
  have h2 : ∑ b : Perm (Fin t), (ncnt (Fin (q ^ ℓ)) (a * b⁻¹) 1 : ℝ) =
      ∑ c : Perm (Fin t), (ncnt (Fin (q ^ ℓ)) c 1 : ℝ) :=
    Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft a)) _ _ fun b => rfl
  rw [h2, sum_ncnt_eq, Fintype.card_fin, Nat.cast_pow, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hD.ne']

/-- The product of `ρ` over consecutive entries of a list. -/
def chainR (q t : ℕ) : List (Perm (Fin t)) → ℝ
  | [] => 1
  | [_] => 1
  | σ :: τ :: r => rho q t σ τ * chainR q t (τ :: r)

theorem chainR_nonneg : ∀ s : List (Perm (Fin t)), 0 ≤ chainR q t s
  | [] => zero_le_one
  | [_] => zero_le_one
  | σ :: τ :: r => mul_nonneg (rho_nonneg σ τ) (chainR_nonneg (τ :: r))

theorem chainR_le_one (hq : 1 ≤ q) : ∀ s : List (Perm (Fin t)), chainR q t s ≤ 1
  | [] => le_rfl
  | [_] => le_rfl
  | σ :: τ :: r => by
    have := mul_le_mul (rho_le_one hq σ τ) (chainR_le_one hq (τ :: r)) (chainR_nonneg _) zero_le_one
    simpa [chainR] using this

/-- **Triangle inequality along a list**: the product over consecutive entries is at most `ρ(a, b)` for any two
entries `a`, `b`. -/
theorem chainR_le_rho (hq : 1 ≤ q) : ∀ (s : List (Perm (Fin t))) (a b : Perm (Fin t)), a ∈ s → b ∈ s →
    chainR q t s ≤ rho q t a b := by
  intro s
  induction s with
  | nil => intro a b ha; simp at ha
  | cons σ r ih =>
    intro a b ha hb
    cases r with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      subst ha hb
      rw [rho_self hq]; rfl
    | cons τ r =>
      have hhead : ∀ c ∈ τ :: r, chainR q t (σ :: τ :: r) ≤ rho q t σ c := by
        intro c hc
        refine le_trans ?_ (rho_triangle hq σ τ c)
        exact mul_le_mul_of_nonneg_left (ih τ c List.mem_cons_self hc) (rho_nonneg _ _)
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hb with rfl | hb'
        · rw [rho_self hq]; exact chainR_le_one hq _
        · exact hhead b hb'
      · rcases List.mem_cons.1 hb with rfl | hb'
        · rw [rho_comm]; exact hhead a ha'
        · refine le_trans ?_ (ih a b ha' hb')
          exact mul_le_of_le_one_left (chainR_nonneg _) (rho_le_one hq _ _)

/-- The number of contraction loops along a list. -/
def chainW (q : ℕ) {t : ℕ} : List (Perm (Fin t)) → ℕ
  | [] => 1
  | [_] => 1
  | σ :: τ :: r => ncnt (Fin q) σ τ * chainW q (τ :: r)

theorem chainW_eq (hq : 1 ≤ q) : ∀ (s : List (Perm (Fin t))),
    (chainW q s : ℝ) * ((q : ℝ) ^ t) ^ (if s = [] then 0 else 1) = ((q : ℝ) ^ t) ^ s.length * chainR q t s := by
  have h0 : (q : ℝ) ^ t ≠ 0 := (pow_pos (by exact_mod_cast hq) _).ne'
  intro s
  induction s with
  | nil => simp [chainW, chainR]
  | cons σ r ih =>
    cases r with
    | nil => simp [chainW, chainR]
    | cons τ r =>
      simp only [reduceCtorEq, ↓reduceIte, pow_one] at ih ⊢
      have hr : (ncnt (Fin q) σ τ : ℝ) = (q : ℝ) ^ t * rho q t σ τ := by
        rw [rho, mul_div_cancel₀ _ h0]
      rw [chainW, chainR, List.length_cons, pow_succ, Nat.cast_mul]
      linear_combination ((ncnt (Fin q) σ τ : ℝ)) * ih +
        ((q : ℝ) ^ t) ^ (τ :: r).length * chainR q t (τ :: r) * hr

theorem chainW_concat (σ : Perm (Fin t)) : ∀ (f : Perm (Fin t)) (r : List (Perm (Fin t))),
    chainW q ((f :: r) ++ [σ]) = chainW q (f :: r) * ncnt (Fin q) ((f :: r).getLast (List.cons_ne_nil _ _)) σ := by
  intro f r
  induction r generalizing f with
  | nil => simp [chainW]
  | cons g r ih =>
    have := ih g
    simp only [List.cons_append] at this ⊢
    rw [chainW, this, chainW, List.getLast_cons (List.cons_ne_nil _ _), mul_assoc]

theorem chainW_mul_left (π : Perm (Fin t)) : ∀ s : List (Perm (Fin t)), chainW q (s.map (π * ·)) = chainW q s
  | [] => rfl
  | [_] => rfl
  | σ :: τ :: r => by
    have := chainW_mul_left π (τ :: r)
    simp only [List.map_cons] at this ⊢
    rw [chainW, chainW, this, ncnt_mul_left]

theorem chainW_mul_right (π : Perm (Fin t)) : ∀ s : List (Perm (Fin t)), chainW q (s.map (· * π)) = chainW q s
  | [] => rfl
  | [_] => rfl
  | σ :: τ :: r => by
    have := chainW_mul_right π (τ :: r)
    simp only [List.map_cons] at this ⊢
    rw [chainW, chainW, this, ncnt_mul_right]

end Rho

/-! ## The kernel of a composition of approximate block twirls -/

section Kernel

variable {n q t : ℕ}

/-- The permutations of the blocks of `L` which contain the site `x`, in temporal order. -/
def seqAt (L : List (Finset (Fin n) × Perm (Fin t))) (x : Fin n) : List (Perm (Fin t)) :=
  (L.filter fun c => decide (x ∈ c.1)).map Prod.snd

theorem seqAt_append (L : List (Finset (Fin n) × Perm (Fin t))) (c : Finset (Fin n) × Perm (Fin t)) (x : Fin n) :
    seqAt (L ++ [c]) x = if x ∈ c.1 then seqAt L x ++ [c.2] else seqAt L x := by
  unfold seqAt
  by_cases h : x ∈ c.1 <;> simp [List.filter_append, h]

/-- The kernel of one site: the strings `i, a, j, b` of the `t` copies (input, output, input', output'). -/
def siteKer (q : ℕ) {t : ℕ} : List (Perm (Fin t)) → (i a j b : Fin t → Fin q) → ℂ
  | [], i, a, j, b => if i = a ∧ j = b then 1 else 0
  | f :: r, i, a, j, b =>
      if j = i ∘ ⇑f ∧ b = a ∘ ⇑((f :: r).getLast (List.cons_ne_nil _ _)) then (chainW q (f :: r) : ℂ) else 0

/-- Appending a block that contains the site. -/
theorem siteKer_concat (s : List (Perm (Fin t))) (σ : Perm (Fin t)) (i a j b : Fin t → Fin q) :
    ∑ c : Fin t → Fin q, ∑ d : Fin t → Fin q, siteKer q s i c j d * siteKer q [σ] c a d b =
      siteKer q (s ++ [σ]) i a j b := by
  have h1 : ∀ c d : Fin t → Fin q, siteKer q [σ] c a d b = if d = c ∘ ⇑σ ∧ b = a ∘ ⇑σ then 1 else 0 := by
    intro c d
    simp [siteKer, chainW]
  have h2 : ∀ c : Fin t → Fin q, ∑ d : Fin t → Fin q, siteKer q s i c j d * siteKer q [σ] c a d b =
      if b = a ∘ ⇑σ then siteKer q s i c j (c ∘ ⇑σ) else 0 := by
    intro c
    simp only [h1, mul_ite, mul_one, mul_zero]
    by_cases hb : b = a ∘ ⇑σ
    · simp only [hb, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hb]
  rw [Finset.sum_congr rfl fun c _ => h2 c]
  cases s with
  | nil =>
    simp only [List.nil_append, siteKer, chainW, List.getLast_singleton, Nat.cast_one]
    by_cases hb : b = a ∘ ⇑σ
    · simp only [hb, ↓reduceIte, and_true]
      simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp [hb]
  | cons f r =>
    have hlast : (f :: (r ++ [σ])).getLast (List.cons_ne_nil _ _) = σ := by simp
    have hW := chainW_concat (q := q) σ f r
    simp only [List.cons_append] at hW ⊢
    simp only [siteKer, hlast, hW]
    by_cases hb : b = a ∘ ⇑σ
    · by_cases hj : j = i ∘ ⇑f
      · simp only [hb, hj, true_and, and_self, ↓reduceIte, Nat.cast_mul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        unfold ncnt
        congr 2
        exact Finset.filter_congr fun c _ => eq_comm
      · simp [hj]
    · simp [hb]

/-- Appending a block that does not contain the site. -/
theorem siteKer_skip (s : List (Perm (Fin t))) (i a j b : Fin t → Fin q) :
    ∑ c : Fin t → Fin q, ∑ d : Fin t → Fin q, siteKer q s i c j d * siteKer q [] c a d b =
      siteKer q s i a j b := by
  simp [siteKer, ite_and, mul_ite, Finset.sum_ite_eq']

/-- The register of `t` copies, copy by copy. -/
abbrev Cop (n q t : ℕ) := Fin t → (Fin n → Fin q)

/-- The kernel of all sites. -/
def allKer (L : List (Finset (Fin n) × Perm (Fin t))) (i a j b : Cop n q t) : ℂ :=
  ∏ x, siteKer q (seqAt L x) (fun m => i m x) (fun m => a m x) (fun m => j m x) (fun m => b m x)

/-- The normalization `∏ q^{-t |A|}`. -/
def normL (q : ℕ) (L : List (Finset (Fin n) × Perm (Fin t))) : ℝ :=
  (L.map fun c => (((q : ℝ) ^ t) ^ c.1.card)⁻¹).prod

/-- The Choi matrix of the composition of the approximate block twirls with the permutations of `L`. -/
def blockMat (q : ℕ) (L : List (Finset (Fin n) × Perm (Fin t))) :
    Matrix (Cop n q t × Cop n q t) (Cop n q t × Cop n q t) ℂ :=
  Matrix.of fun u v => (normL q L : ℂ) * allKer L u.1 u.2 v.1 v.2

theorem sum_cop (f : Fin n → (Fin t → Fin q) → (Fin t → Fin q) → ℂ) :
    ∑ c : Cop n q t, ∑ d : Cop n q t, ∏ x, f x (fun m => c m x) (fun m => d m x) =
      ∏ x, ∑ c : Fin t → Fin q, ∑ d : Fin t → Fin q, f x c d := by
  have h : ∀ g : (Fin n → (Fin t → Fin q)) → ℂ, ∑ c : Cop n q t, g (fun x m => c m x) = ∑ c, g c :=
    fun g => Fintype.sum_equiv (Equiv.piComm fun (_ : Fin t) (_ : Fin n) => Fin q) _ _ fun c => rfl
  rw [h fun c' => ∑ d : Cop n q t, ∏ x, f x (c' x) (fun m => d m x)]
  have h' : ∀ c : Fin n → (Fin t → Fin q), ∑ d : Cop n q t, ∏ x, f x (c x) (fun m => d m x) =
      ∏ x, ∑ d : Fin t → Fin q, f x (c x) d := by
    intro c
    rw [h fun d' => ∏ x, f x (c x) (d' x), Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [Finset.sum_congr rfl fun c _ => h' c, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **The link product** of the kernel of `L` with one more block. -/
theorem link_blockMat (L : List (Finset (Fin n) × Perm (Fin t))) (c : Finset (Fin n) × Perm (Fin t))
    (i a j b : Cop n q t) :
    ∑ x : Cop n q t, ∑ y : Cop n q t, blockMat q L (i, x) (j, y) * blockMat q [c] (x, a) (y, b) =
      blockMat q (L ++ [c]) (i, a) (j, b) := by
  have hn : normL q (L ++ [c]) = normL q L * normL q [c] := by simp [normL]
  have hk : ∑ x : Cop n q t, ∑ y : Cop n q t, allKer L i x j y * allKer [c] x a y b =
      allKer (L ++ [c]) i a j b := by
    unfold allKer
    simp only [← Finset.prod_mul_distrib]
    rw [sum_cop fun s c' d' => siteKer q (seqAt L s) (fun m => i m s) c' (fun m => j m s) d' *
      siteKer q (seqAt [c] s) c' (fun m => a m s) d' (fun m => b m s)]
    refine Finset.prod_congr rfl fun s _ => ?_
    have h1 : seqAt [c] s = if s ∈ c.1 then [c.2] else [] := by
      by_cases h : s ∈ c.1 <;> simp [seqAt, h]
    rw [seqAt_append, h1]
    split_ifs
    · exact siteKer_concat _ _ _ _ _ _
    · exact siteKer_skip _ _ _ _ _
  simp only [blockMat, Matrix.of_apply]
  rw [hn, ← hk]
  push_cast
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem blockMat_nil (i a j b : Cop n q t) :
    blockMat q ([] : List (Finset (Fin n) × Perm (Fin t))) (i, a) (j, b) = if i = a ∧ j = b then 1 else 0 := by
  have h : ∀ u v : Cop n q t, (∀ x, (fun m => u m x) = fun m => v m x) ↔ u = v := by
    intro u v
    exact ⟨fun h => funext fun m => funext fun x => congrFun (h x) m, fun h x => h ▸ rfl⟩
  have e : allKer ([] : List (Finset (Fin n) × Perm (Fin t))) i a j b = if i = a ∧ j = b then 1 else 0 := by
    simp only [allKer, seqAt, List.filter_nil, List.map_nil, siteKer]
    rw [Fintype.prod_ite_zero, Finset.prod_const_one]
    congr 1
    simp only [forall_and, h]
  simp [blockMat, normL, e]

/-! ### Invariance under simultaneous permutations of the copies -/

theorem allKer_covered {L : List (Finset (Fin n) × Perm (Fin t))} (hc : ∀ x, seqAt L x ≠ [])
    (i a j b : Cop n q t) :
    allKer L i a j b = ∏ x, if (fun m => j m x) = (fun m => i m x) ∘ ⇑((seqAt L x).head (hc x)) ∧
        (fun m => b m x) = (fun m => a m x) ∘ ⇑((seqAt L x).getLast (hc x))
      then (chainW q (seqAt L x) : ℂ) else 0 := by
  refine Finset.prod_congr rfl fun x _ => ?_
  have key : ∀ (s : List (Perm (Fin t))) (hs : s ≠ []) (i a j b : Fin t → Fin q),
      siteKer q s i a j b = if j = i ∘ ⇑(s.head hs) ∧ b = a ∘ ⇑(s.getLast hs) then (chainW q s : ℂ) else 0 := by
    intro s hs i a j b
    cases s with
    | nil => exact absurd rfl hs
    | cons f r => rfl
  exact key _ _ _ _ _ _

theorem seqAt_map (g : Perm (Fin t) → Perm (Fin t)) (L : List (Finset (Fin n) × Perm (Fin t))) (x : Fin n) :
    seqAt (L.map fun c => (c.1, g c.2)) x = (seqAt L x).map g := by
  unfold seqAt
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

theorem normL_map (g : Perm (Fin t) → Perm (Fin t)) (L : List (Finset (Fin n) × Perm (Fin t))) :
    normL q (L.map fun c => (c.1, g c.2)) = normL q L := by
  unfold normL
  rw [List.map_map]
  rfl

theorem blockMat_perm_left {L : List (Finset (Fin n) × Perm (Fin t))} (hc : ∀ x, seqAt L x ≠ [])
    (π : Perm (Fin t)) (u v : Cop n q t × Cop n q t) :
    blockMat q L (pairAct (Fin n → Fin q) π u) v = blockMat q (L.map fun c => (c.1, π * c.2)) u v := by
  have hc' : ∀ x, seqAt (L.map fun c => (c.1, π * c.2)) x ≠ [] := by
    intro x
    rw [seqAt_map (π * ·)]
    simpa using hc x
  simp only [blockMat, Matrix.of_apply, pairAct_apply]
  rw [normL_map (π * ·), allKer_covered hc, allKer_covered hc']
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  have e := seqAt_map (π * ·) L x
  have h1 : (seqAt (L.map fun c => (c.1, π * c.2)) x).head (hc' x) = π * (seqAt L x).head (hc x) := by
    have key : ∀ (l : List (Perm (Fin t))) (hl : l ≠ []) (g : Perm (Fin t) → Perm (Fin t)),
        l = (seqAt L x).map g → l.head hl = g ((seqAt L x).head (hc x)) := by
      rintro l hl g rfl
      rw [List.head_map]
    exact key _ _ _ e
  have h2 : (seqAt (L.map fun c => (c.1, π * c.2)) x).getLast (hc' x) = π * (seqAt L x).getLast (hc x) := by
    have key : ∀ (l : List (Perm (Fin t))) (hl : l ≠ []) (g : Perm (Fin t) → Perm (Fin t)),
        l = (seqAt L x).map g → l.getLast hl = g ((seqAt L x).getLast (hc x)) := by
      rintro l hl g rfl
      rw [List.getLast_map]
    exact key _ _ _ e
  rw [h1, h2, e, chainW_mul_left]
  rfl

theorem blockMat_perm_right {L : List (Finset (Fin n) × Perm (Fin t))} (hc : ∀ x, seqAt L x ≠ [])
    (π : Perm (Fin t)) (u v : Cop n q t × Cop n q t) :
    blockMat q L u (pairAct (Fin n → Fin q) π v) = blockMat q (L.map fun c => (c.1, c.2 * π⁻¹)) u v := by
  have hc' : ∀ x, seqAt (L.map fun c => (c.1, c.2 * π⁻¹)) x ≠ [] := by
    intro x
    rw [seqAt_map (· * π⁻¹)]
    simpa using hc x
  simp only [blockMat, Matrix.of_apply, pairAct_apply]
  rw [normL_map (· * π⁻¹), allKer_covered hc, allKer_covered hc']
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  have e := seqAt_map (· * π⁻¹) L x
  have h1 : (seqAt (L.map fun c => (c.1, c.2 * π⁻¹)) x).head (hc' x) = (seqAt L x).head (hc x) * π⁻¹ := by
    have key : ∀ (l : List (Perm (Fin t))) (hl : l ≠ []) (g : Perm (Fin t) → Perm (Fin t)),
        l = (seqAt L x).map g → l.head hl = g ((seqAt L x).head (hc x)) := by
      rintro l hl g rfl
      rw [List.head_map]
    exact key _ _ _ e
  have h2 : (seqAt (L.map fun c => (c.1, c.2 * π⁻¹)) x).getLast (hc' x) = (seqAt L x).getLast (hc x) * π⁻¹ := by
    have key : ∀ (l : List (Perm (Fin t))) (hl : l ≠ []) (g : Perm (Fin t) → Perm (Fin t)),
        l = (seqAt L x).map g → l.getLast hl = g ((seqAt L x).getLast (hc x)) := by
      rintro l hl g rfl
      rw [List.getLast_map]
    exact key _ _ _ e
  rw [h1, h2, e, chainW_mul_right]
  have key : ∀ (w z : Fin t → Fin q) (f : Perm (Fin t)), w ∘ ⇑π = z ∘ ⇑f ↔ w = z ∘ ⇑(f * π⁻¹) := by
    intro w z f
    constructor
    · intro h
      funext m
      have := congrFun h (π⁻¹ m)
      simpa using this
    · rintro rfl
      funext m
      simp
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · exact key (fun m => v.1 m x) (fun m => u.1 m x) _
  · exact key (fun m => v.2 m x) (fun m => u.2 m x) _

/-- A kernel with all sites covered has quadratic form at most its weight. -/
theorem re_qform_blockMat_le {L : List (Finset (Fin n) × Perm (Fin t))} (hc : ∀ x, seqAt L x ≠ [])
    (y : Cop n q t × Cop n q t → ℂ) :
    (qform (blockMat q L) y).re ≤ (normL q L * ∏ x, (chainW q (seqAt L x) : ℝ)) *
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Cop n q t × Cop n q t))‖ ^ 2 := by
  set R : Cop n q t × Cop n q t → Cop n q t × Cop n q t := fun u =>
    (fun m x => u.1 ((seqAt L x).head (hc x) m) x, fun m x => u.2 ((seqAt L x).getLast (hc x) m) x) with hR
  have hRinj : Function.Injective R := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (funext fun m => funext fun x => ?_) (funext fun m => funext fun x => ?_)
    · have := congrFun (congrFun h1 (((seqAt L x).head (hc x))⁻¹ m)) x
      simpa [hR] using this
    · have := congrFun (congrFun h2 (((seqAt L x).getLast (hc x))⁻¹ m)) x
      simpa [hR] using this
  set Re : Cop n q t × Cop n q t ≃ Cop n q t × Cop n q t :=
    Equiv.ofBijective R (Finite.injective_iff_bijective.1 hRinj)
  set w : ℝ := normL q L * ∏ x, (chainW q (seqAt L x) : ℝ) with hw
  have hw0 : 0 ≤ w := by
    refine mul_nonneg (List.prod_nonneg fun a ha => ?_) (by positivity)
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha
    positivity
  have hent : ∀ u v, blockMat q L u v = if v = Re u then (w : ℂ) else 0 := by
    intro u v
    have hiff : (∀ x, (fun m => v.1 m x) = (fun m => u.1 m x) ∘ ⇑((seqAt L x).head (hc x)) ∧
        (fun m => v.2 m x) = (fun m => u.2 m x) ∘ ⇑((seqAt L x).getLast (hc x))) ↔ v = Re u := by
      change _ ↔ v = R u
      constructor
      · intro h
        exact Prod.ext (funext fun m => funext fun x => congrFun (h x).1 m)
          (funext fun m => funext fun x => congrFun (h x).2 m)
      · rintro rfl x
        exact ⟨rfl, rfl⟩
    rw [blockMat, Matrix.of_apply, allKer_covered hc, Fintype.prod_ite_zero]
    simp only [hiff]
    split_ifs
    · rw [hw]; push_cast; rfl
    · rw [mul_zero]
  have hq : qform (blockMat q L) y = (w : ℂ) * ∑ u, star (y u) * y (Re u) := by
    rw [qform_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hent, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hq, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (re_sum_star_mul_comp_le y Re) hw0

end Kernel

/-! ## The geometric hypothesis and the weights -/

section Weights

variable {n q t M : ℕ}

/-- The blocks `A_0, …, A_M` cover the sites, each has at least `ℓ` of them, and in the enumeration `e` consecutive
blocks share pairwise disjoint sets `C_i` of at least `ℓ` sites. The order of the indices of `A` (the temporal order
of the twirls) is unrelated to `e`. -/
structure BlockChain (A : Fin (M + 1) → Finset (Fin n)) (ℓ : ℕ) where
  /-- the spatial enumeration of the blocks -/
  e : Equiv.Perm (Fin (M + 1))
  /-- the shared sets -/
  C : Fin M → Finset (Fin n)
  cover : ∀ x, ∃ j, x ∈ A j
  card_block : ∀ j, ℓ ≤ (A j).card
  sub_left : ∀ i, C i ⊆ A (e i.castSucc)
  sub_right : ∀ i, C i ⊆ A (e i.succ)
  card_shared : ∀ i, ℓ ≤ (C i).card
  disjoint : ∀ i i', i ≠ i' → Disjoint (C i) (C i')

/-- The list of blocks with their permutations. -/
def blockList (A : Fin (M + 1) → Finset (Fin n)) (σ : Fin (M + 1) → Perm (Fin t)) :
    List (Finset (Fin n) × Perm (Fin t)) := List.ofFn fun j => (A j, σ j)

theorem mem_seqAt_blockList (A : Fin (M + 1) → Finset (Fin n)) (σ : Fin (M + 1) → Perm (Fin t))
    {x : Fin n} {j : Fin (M + 1)} (h : x ∈ A j) : σ j ∈ seqAt (blockList A σ) x := by
  refine List.mem_map.2 ⟨(A j, σ j), List.mem_filter.2 ⟨?_, by simpa using h⟩, rfl⟩
  exact List.mem_ofFn.2 ⟨j, rfl⟩

theorem seqAt_blockList_ne_nil {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (G : BlockChain A ℓ)
    (σ : Fin (M + 1) → Perm (Fin t)) (x : Fin n) : seqAt (blockList A σ) x ≠ [] := by
  obtain ⟨j, hj⟩ := G.cover x
  exact List.ne_nil_of_mem (mem_seqAt_blockList A σ hj)

theorem sum_length_seqAt (L : List (Finset (Fin n) × Perm (Fin t))) :
    ∑ x, (seqAt L x).length = (L.map fun c => c.1.card).sum := by
  induction L with
  | nil => simp [seqAt]
  | cons c L ih =>
    have h : ∀ x, (seqAt (c :: L) x).length = (if x ∈ c.1 then 1 else 0) + (seqAt L x).length := by
      intro x
      by_cases hx : x ∈ c.1
      · simp [seqAt, hx, add_comm]
      · simp [seqAt, hx]
    simp only [h, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    simp

theorem normL_mul_chainW {L : List (Finset (Fin n) × Perm (Fin t))} (hq : 1 ≤ q) (hc : ∀ x, seqAt L x ≠ []) :
    normL q L * ∏ x, (chainW q (seqAt L x) : ℝ) = (((q : ℝ) ^ t) ^ n)⁻¹ * ∏ x, chainR q t (seqAt L x) := by
  set Q : ℝ := (q : ℝ) ^ t with hQ
  have hQ0 : Q ≠ 0 := (pow_pos (by exact_mod_cast hq) _).ne'
  have h1 : ∀ x, (chainW q (seqAt L x) : ℝ) * Q = Q ^ (seqAt L x).length * chainR q t (seqAt L x) := by
    intro x
    have := chainW_eq (t := t) hq (seqAt L x)
    rwa [ite_eq_right (hc x), pow_one] at this
  have h2 := Finset.prod_congr rfl fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => h1 x
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, sum_length_seqAt] at h2
  have h3 : normL q L = (Q ^ (L.map fun c => c.1.card).sum)⁻¹ := by
    clear h1 h2 hc
    unfold normL
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, pow_add, mul_inv, ih]
  have h4 : Q ^ (L.map fun c => c.1.card).sum ≠ 0 := pow_ne_zero _ hQ0
  have h5 : Q ^ n ≠ 0 := pow_ne_zero _ hQ0
  rw [h3]
  field_simp
  linear_combination h2

/-- **The weight of a choice of permutations** is at most `q^{-tn} ∏_i ρ(σ_{e i}, σ_{e(i+1)})^ℓ`. -/
theorem weight_le {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ)
    (σ : Fin (M + 1) → Perm (Fin t)) :
    normL q (blockList A σ) * ∏ x, (chainW q (seqAt (blockList A σ) x) : ℝ) ≤
      (((q : ℝ) ^ t) ^ n)⁻¹ * ∏ i : Fin M, rho q t (σ (G.e i.castSucc)) (σ (G.e i.succ)) ^ ℓ := by
  rw [normL_mul_chainW hq (seqAt_blockList_ne_nil G σ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set f : Fin n → ℝ := fun x => chainR q t (seqAt (blockList A σ) x) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x => chainR_nonneg _
  have hf1 : ∀ x, f x ≤ 1 := fun x => chainR_le_one hq _
  have hdis : (↑(Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint G.C :=
    fun i _ i' _ h => G.disjoint i i' h
  have h1 : ∏ x, f x ≤ ∏ x ∈ Finset.univ.biUnion G.C, f x := by
    rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.biUnion G.C))]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun x _ => hf0 x)
      (Finset.prod_le_one₀ (fun x _ => hf0 x) fun x _ => hf1 x)
  refine h1.trans ?_
  rw [Finset.prod_biUnion hdis]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun x _ => hf0 x) fun i _ => ?_
  set r := rho q t (σ (G.e i.castSucc)) (σ (G.e i.succ))
  have h2 : ∏ x ∈ G.C i, f x ≤ ∏ _x ∈ G.C i, r :=
    Finset.prod_le_prod₀ (fun x _ => hf0 x) fun x hx =>
      chainR_le_rho hq _ _ _ (mem_seqAt_blockList A σ (G.sub_left i hx))
        (mem_seqAt_blockList A σ (G.sub_right i hx))
  refine h2.trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_of_le_one (rho_nonneg _ _) (rho_le_one hq _ _) (G.card_shared i)

theorem sum_path {P : Type*} [Fintype P] (g : P → P → ℝ) (S : ℝ) (hS : ∀ a, ∑ b, g a b = S) (M : ℕ) :
    ∑ τ : Fin (M + 1) → P, ∏ i : Fin M, g (τ i.castSucc) (τ i.succ) = Fintype.card P * S ^ M := by
  have key : ∀ (M : ℕ) (a : P), ∑ τ : Fin M → P, ∏ i : Fin M, g (Fin.cons (α := fun _ => P) a τ i.castSucc) (τ i) =
      S ^ M := by
    intro M
    induction M with
    | zero => intro a; simp
    | succ M ih =>
      intro a
      rw [← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type]
      have h : ∀ (b : P) (τ : Fin M → P),
          ∏ i : Fin (M + 1), g (Fin.cons (α := fun _ => P) a (Fin.cons (α := fun _ => P) b τ) i.castSucc)
            (Fin.cons (α := fun _ => P) b τ i) =
          g a b * ∏ i : Fin M, g (Fin.cons (α := fun _ => P) b τ i.castSucc) (τ i) := by
        intro b τ
        rw [Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]
      have e : ∀ (x : P) (y : Fin M → P), (Fin.consEquiv fun _ : Fin (M + 1) => P) (x, y) = Fin.cons x y :=
        fun _ _ => rfl
      simp only [e, h, ← Finset.mul_sum, ih, ← Finset.sum_mul, hS]
      rw [pow_succ']
  rw [← (Fin.consEquiv fun _ => P).sum_comp, Fintype.sum_prod_type]
  have h : ∀ (a : P) (τ : Fin M → P),
      ∏ i : Fin M, g (Fin.cons (α := fun _ => P) a τ i.castSucc) (Fin.cons (α := fun _ => P) a τ i.succ) =
      ∏ i : Fin M, g (Fin.cons (α := fun _ => P) a τ i.castSucc) (τ i) := by
    intro a τ
    simp only [Fin.cons_succ]
  simp only [Fin.consEquiv_apply, h, key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The total weight** is at most `q^{-tn} t! (1 + γ(q^ℓ, t))^M`. -/
theorem sum_weight_le {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ) :
    ∑ σ : Fin (M + 1) → Perm (Fin t),
        normL q (blockList A σ) * ∏ x, (chainW q (seqAt (blockList A σ) x) : ℝ) ≤
      (((q : ℝ) ^ t) ^ n)⁻¹ * ((Nat.factorial t : ℝ) * (1 + glueGamma (q ^ ℓ) t) ^ M) := by
  refine (Finset.sum_le_sum fun σ _ => weight_le hq G σ).trans (le_of_eq ?_)
  rw [← Finset.mul_sum]
  congr 1
  have h : ∑ σ : Fin (M + 1) → Perm (Fin t), ∏ i : Fin M, rho q t (σ (G.e i.castSucc)) (σ (G.e i.succ)) ^ ℓ =
      ∑ τ : Fin (M + 1) → Perm (Fin t), ∏ i : Fin M, rho q t (τ i.castSucc) (τ i.succ) ^ ℓ :=
    Fintype.sum_equiv (Equiv.arrowCongr G.e.symm (Equiv.refl _)) _ _ fun σ => rfl
  rw [h, sum_path (fun a b => rho q t a b ^ ℓ) _ (sum_rho_pow hq ℓ), Fintype.card_perm, Fintype.card_fin]

end Weights

/-! ## The composition of approximate block twirls -/

section Approx

variable {n q t M : ℕ} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- The composition of the approximate twirls with the permutations of `L`, on a register with spectator. -/
def blockMap (g : I ≃ Cop n q t × T) (L : List (Finset (Fin n) × Perm (Fin t))) :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ofChoi (liftChoi g (blockMat q L))

omit [Fintype T] in
theorem blockMap_nil (g : I ≃ Cop n q t × T) : blockMap g [] = LinearMap.id := by
  refine choi_injective ?_
  rw [blockMap, choi_ofChoi]
  ext ⟨I1, A1⟩ ⟨J1, B1⟩
  have hR : choi (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (I1, A1) (J1, B1) =
      if I1 = A1 ∧ J1 = B1 then 1 else 0 := by
    rw [choi_apply, LinearMap.id_apply, Matrix.single_apply]
  have hg : ∀ X Y : I, X = Y ↔ (g X).1 = (g Y).1 ∧ (g Y).2 = (g X).2 := by
    intro X Y
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; exact g.injective (Prod.ext h1 h2.symm)
  rw [hR]
  simp only [liftChoi, Matrix.of_apply, blockMat_nil, hg I1 A1, hg J1 B1]
  by_cases h1 : (g A1).2 = (g I1).2 <;> by_cases h2 : (g B1).2 = (g J1).2 <;>
    by_cases h3 : (g I1).1 = (g A1).1 <;> by_cases h4 : (g J1).1 = (g B1).1 <;> simp [h1, h2, h3, h4]

theorem blockMap_append (g : I ≃ Cop n q t × T) (L : List (Finset (Fin n) × Perm (Fin t)))
    (c : Finset (Fin n) × Perm (Fin t)) : blockMap g (L ++ [c]) = blockMap g [c] ∘ₗ blockMap g L := by
  refine choi_injective ?_
  ext ⟨I1, A1⟩ ⟨J1, B1⟩
  rw [choi_comp]
  simp only [blockMap, choi_ofChoi]
  have hsum : ∀ f : I → ℂ, ∑ C, f C = ∑ x : Cop n q t, ∑ τ : T, f (g.symm (x, τ)) := by
    intro f
    rw [← Fintype.sum_prod_type' fun x τ => f (g.symm (x, τ))]
    exact (Equiv.sum_comp g.symm f).symm
  simp only [liftChoi, Matrix.of_apply]
  rw [hsum]
  simp only [hsum fun D => _, Equiv.apply_symm_apply]
  have hcoll : ∀ (x y : Cop n q t),
      (∑ τ : T, ∑ τ' : T,
        ((if τ = (g I1).2 then (1 : ℂ) else 0) * (if τ' = (g J1).2 then 1 else 0) *
            blockMat q L ((g I1).1, x) ((g J1).1, y)) *
          ((if (g A1).2 = τ then (1 : ℂ) else 0) * (if (g B1).2 = τ' then 1 else 0) *
            blockMat q [c] (x, (g A1).1) (y, (g B1).1))) =
      (if (g A1).2 = (g I1).2 then (1 : ℂ) else 0) * (if (g B1).2 = (g J1).2 then 1 else 0) *
        (blockMat q L ((g I1).1, x) ((g J1).1, y) * blockMat q [c] (x, (g A1).1) (y, (g B1).1)) := by
    intro x y
    rw [Finset.sum_eq_single (g I1).2, Finset.sum_eq_single (g J1).2]
    · simp only [↓reduceIte, one_mul]
      ring
    · intro τ' _ h; simp [h]
    · simp
    · intro τ _ h; simp [h]
    · simp
  rw [← link_blockMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (hcoll x y).symm

/-- The sum over the permutations of one block is the approximate twirl of that block. -/
def approxBlock (g : I ≃ Cop n q t × T) (A : Finset (Fin n)) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ σ : Perm (Fin t), blockMap g [(A, σ)]

/-- **The composition of the approximate block twirls** expands over one permutation per block. -/
theorem seqComp_approxBlock (g : I ≃ Cop n q t × T) {m : ℕ} (A : Fin m → Finset (Fin n)) :
    seqComp (fun j => approxBlock g (A j)) =
      ∑ σ : Fin m → Perm (Fin t), blockMap g (List.ofFn fun j => (A j, σ j)) := by
  induction m with
  | zero => simp [blockMap_nil]
  | succ m ih =>
    rw [seqComp_succ, ih, ← (Fin.snocEquiv fun _ => Perm (Fin t)).sum_comp, Fintype.sum_prod_type]
    unfold approxBlock
    rw [LinearMap.ext_iff]
    intro X
    simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h : (List.ofFn fun j => (A j, (Fin.snocEquiv fun _ => Perm (Fin t)) (τ, σ) j)) =
        (List.ofFn fun j : Fin m => (A j.castSucc, σ j)) ++ [(A (Fin.last m), τ)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [Fin.snocEquiv]
    rw [h, blockMap_append]
    rfl

theorem choi_seqComp_approxBlock (g : I ≃ Cop n q t × T) (A : Fin (M + 1) → Finset (Fin n)) :
    choi (seqComp fun j => approxBlock g (A j)) =
      liftChoi g (∑ σ : Fin (M + 1) → Perm (Fin t), blockMat q (blockList A σ)) := by
  rw [seqComp_approxBlock]
  have h : ∀ s : Finset (Fin (M + 1) → Perm (Fin t)),
      choi (∑ σ ∈ s, blockMap g (List.ofFn fun j => (A j, σ j))) =
        liftChoi g (∑ σ ∈ s, blockMat q (blockList A σ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, choi_zero]
      ext u v
      simp [liftChoi]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, choi_add, ih, blockMap, choi_ofChoi]
      ext u v
      simp only [liftChoi, Matrix.of_apply, Matrix.add_apply, blockList, mul_add]
  exact h Finset.univ

omit [Fintype T] in
theorem isHermitian_approxBlockSum (g : I ≃ Cop n q t × T) (A : Fin (M + 1) → Finset (Fin n))
    (h : ∀ j, IsCP (approxBlock g (A j))) : (choi (seqComp fun j => approxBlock g (A j))).IsHermitian :=
  (isCP_seqComp h).posSemidef_choi.1

/-- **The composition of the approximate block twirls against the global approximate twirl**, with factor
`(1 + γ(q^ℓ, t))^M`. -/
theorem seqComp_approxBlock_cpLe {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ)
    (g : I ≃ Cop n q t × T) (hcp : ∀ j, IsCP (approxBlock g (A j))) :
    CPLe (seqComp fun j => approxBlock g (A j))
      ((((1 + glueGamma (q ^ ℓ) t) ^ M : ℝ) : ℂ) • approxMap (Fin n → Fin q) t g) := by
  refine cpLe_of_re_qform_le ?_ fun x => ?_
  · rw [choi_smul, choi_approxMap]
    exact (Weingarten.isHermitian_real_smul (isHermitian_liftChoi g isHermitian_approxChoi) _).sub
      (isHermitian_approxBlockSum g A hcp)
  rw [choi_smul, qform_smul, choi_approxMap, choi_seqComp_approxBlock, qform_liftChoi, qform_liftChoi,
    Complex.re_ofReal_mul]
  set z := reduceVec g x
  set J := ∑ σ : Fin (M + 1) → Perm (Fin t), blockMat q (blockList A σ) with hJ
  set act : Perm (Fin t) → Cop n q t × Cop n q t ≃ Cop n q t × Cop n q t := fun π => pairAct (Fin n → Fin q) π
    with hact_def
  have hact : ∀ (π ρ : Perm (Fin t)) (u : Cop n q t × Cop n q t), act π (act ρ u) = act (ρ * π) u :=
    fun π ρ u => pairAct_pairAct _ π ρ u
  have hmap : ∀ (h : Perm (Fin t) → Perm (Fin t)) (σ : Fin (M + 1) → Perm (Fin t)),
      (blockList A σ).map (fun c => (c.1, h c.2)) = blockList A (fun j => h (σ j)) := by
    intro h σ
    rw [blockList, blockList, List.map_ofFn]
    rfl
  have hL : ∀ π u v, J (act π u) v = J u v := by
    intro π u v
    simp only [hJ, Matrix.sum_apply]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.mulLeft π) _ _ fun σ => ?_
    rw [hact_def, blockMat_perm_left (seqAt_blockList_ne_nil G σ), hmap (π * ·)]
    rfl
  have hR : ∀ π u v, J u (act π v) = J u v := by
    intro π u v
    simp only [hJ, Matrix.sum_apply]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.mulRight π⁻¹) _ _ fun σ => ?_
    rw [hact_def, blockMat_perm_right (seqAt_blockList_ne_nil G σ), hmap (· * π⁻¹)]
    rfl
  set y := symmVec act z with hy
  have hyinv : ∀ π u, y (pairAct (Fin n → Fin q) π u) = y u := symmVec_act act hact z
  have hJy := qform_symmVec act J hL hR z
  have hAy := qform_symmVec act (approxChoi (Fin n → Fin q) t) (approxChoi_left (k := t))
    (approxChoi_right (k := t)) z
  rw [← hy] at hJy hAy
  rw [qform_approxChoi_of_symm y hyinv] at hAy
  have hN : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Cop n q t × Cop n q t))‖ ^ 2 =
      (∑ u, star (y u) * y u).re := (re_sum_star_mul_self y).symm
  set N := ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Cop n q t × Cop n q t))‖ ^ 2 with hNdef
  have hN0 : 0 ≤ N := by positivity
  have hJle : (qform J y).re ≤
      (((q : ℝ) ^ t) ^ n)⁻¹ * ((Nat.factorial t : ℝ) * (1 + glueGamma (q ^ ℓ) t) ^ M) * N := by
    have hsum : qform J y = ∑ σ : Fin (M + 1) → Perm (Fin t), qform (blockMat q (blockList A σ)) y := by
      simp only [hJ, qform_eq_dotProduct, Matrix.sum_mulVec, dotProduct_sum]
    rw [hsum, Complex.re_sum]
    refine (Finset.sum_le_sum fun σ _ => re_qform_blockMat_le (seqAt_blockList_ne_nil G σ) y).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_weight_le hq G) hN0
  have hD : (Fintype.card (Fin n → Fin q) : ℂ) ^ t = ((((q : ℝ) ^ t) ^ n : ℝ) : ℂ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hf : (0 : ℝ) < (Nat.factorial t : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have e1 : (qform J y).re = (Nat.factorial t : ℝ) ^ 2 * (qform J z).re := by
    rw [hJy]
    have : ((Nat.factorial t : ℕ) : ℂ) ^ 2 = (((Nat.factorial t : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  have e2 : (Nat.factorial t : ℝ) ^ 2 * (qform (approxChoi (Fin n → Fin q) t) z).re =
      (Nat.factorial t : ℝ) * (((q : ℝ) ^ t) ^ n)⁻¹ * N := by
    have h := congrArg Complex.re hAy
    have c1 : ((Nat.factorial t : ℕ) : ℂ) * ((Fintype.card (Fin n → Fin q) : ℂ) ^ t)⁻¹ *
        ∑ u, star (y u) * y u =
        (((Nat.factorial t : ℝ) * (((q : ℝ) ^ t) ^ n)⁻¹ : ℝ) : ℂ) * ∑ u, star (y u) * y u := by
      rw [hD]; push_cast; ring
    have c2 : ((Nat.factorial t : ℕ) : ℂ) ^ 2 * qform (approxChoi (Fin n → Fin q) t) z =
        (((Nat.factorial t : ℝ) ^ 2 : ℝ) : ℂ) * qform (approxChoi (Fin n → Fin q) t) z := by
      push_cast; ring
    rw [c1, c2, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hN] at h
    exact h.symm
  refine le_of_mul_le_mul_left ?_ (pow_pos hf 2)
  rw [← e1]
  refine hJle.trans (le_of_eq ?_)
  calc (((q : ℝ) ^ t) ^ n)⁻¹ * ((Nat.factorial t : ℝ) * (1 + glueGamma (q ^ ℓ) t) ^ M) * N
      = (1 + glueGamma (q ^ ℓ) t) ^ M * ((Nat.factorial t : ℝ) * (((q : ℝ) ^ t) ^ n)⁻¹ * N) := by ring
    _ = (Nat.factorial t : ℝ) ^ 2 * ((1 + glueGamma (q ^ ℓ) t) ^ M *
          (qform (approxChoi (Fin n → Fin q) t) z).re) := by rw [← e2]; ring

end Approx

/-! ## The twirls -/

section Twirls

variable {n q t M : ℕ} {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]

/-- Splitting the copies into the region `A` and the rest. -/
def regEquiv (g : I ≃ (Fin t → StrongDesign.Reg n q) × T) (A : Finset (Fin n)) :
    I ≃ (Fin t → (↥A → Fin q)) × ((Fin t → (↥Aᶜ → Fin q)) × T) :=
  g.trans (((Equiv.arrowCongr (Equiv.refl _) (regionSplit A)).trans
    (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => ↥A → Fin q) fun _ => ↥Aᶜ → Fin q)).prodCongr
      (Equiv.refl T) |>.trans (Equiv.prodAssoc _ _ _))

omit [Fintype T] in
/-- The approximate region map of the block `A` is the sum over the permutations. -/
theorem approxMap_regEquiv (_hq : 1 ≤ q) (g : I ≃ (Fin t → StrongDesign.Reg n q) × T) (A : Finset (Fin n)) :
    approxMap (↥A → Fin q) t (regEquiv g A) = approxBlock g A := by
  refine choi_injective ?_
  have h : ∀ s : Finset (Perm (Fin t)), choi (∑ σ ∈ s, blockMap g [(A, σ)]) =
      liftChoi g (∑ σ ∈ s, blockMat q [(A, σ)]) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, choi_zero]
      ext u v
      simp [liftChoi]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, choi_add, ih, blockMap, choi_ofChoi]
      ext u v
      simp only [liftChoi, Matrix.of_apply, Matrix.add_apply, mul_add]
  rw [choi_approxMap, approxBlock, h]
  -- the site kernels of one block
  have hker : ∀ (σ : Perm (Fin t)) (i a j b : Cop n q t), allKer [(A, σ)] i a j b =
      if ((∀ m, AgreeOff A (i m) (a m)) ∧ ∀ m, AgreeOff A (j m) (b m)) ∧
          ((fun m => restrictB A (j m)) = (fun m => restrictB A (i m)) ∘ ⇑σ ∧
            (fun m => restrictB A (b m)) = (fun m => restrictB A (a m)) ∘ ⇑σ) then 1 else 0 := by
    intro σ i a j b
    have hs : ∀ x, seqAt [(A, σ)] x = if x ∈ A then [σ] else [] := by
      intro x
      by_cases hx : x ∈ A <;> simp [seqAt, hx]
    have hsite : ∀ x, siteKer q (seqAt [(A, σ)] x) (fun m => i m x) (fun m => a m x) (fun m => j m x)
        (fun m => b m x) =
        if (x ∈ A → (∀ m, j m x = i (σ m) x) ∧ ∀ m, b m x = a (σ m) x) ∧
            (x ∉ A → (∀ m, i m x = a m x) ∧ ∀ m, j m x = b m x) then 1 else 0 := by
      intro x
      rw [hs]
      by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, siteKer, chainW, Nat.cast_one, List.getLast_singleton, funext_iff,
          Function.comp_apply, forall_const, not_true_eq_false, IsEmpty.forall_iff, and_true]
      · simp only [hx, ↓reduceIte, siteKer, funext_iff, IsEmpty.forall_iff, true_and, not_false_eq_true,
          forall_const]
    rw [allKer, Finset.prod_congr rfl fun x _ => hsite x, Fintype.prod_ite_zero, Finset.prod_const_one]
    congr 1
    apply propext
    constructor
    · intro h
      refine ⟨⟨fun m x hx => ((h x).2 hx).1 m, fun m x hx => ((h x).2 hx).2 m⟩,
        funext fun m => funext fun x => ((h x.1).1 x.2).1 m, funext fun m => funext fun x => ((h x.1).1 x.2).2 m⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩ x
      exact ⟨fun hx => ⟨fun m => congrFun (congrFun h3 m) ⟨x, hx⟩, fun m => congrFun (congrFun h4 m) ⟨x, hx⟩⟩,
        fun hx => ⟨fun m => h1 m x hx, fun m => h2 m x hx⟩⟩
  ext ⟨I1, A1⟩ ⟨J1, B1⟩
  have hS : ∀ X Y : I, (regEquiv g A X).2 = (regEquiv g A Y).2 ↔
      (∀ m, AgreeOff A ((g X).1 m) ((g Y).1 m)) ∧ (g X).2 = (g Y).2 := by
    intro X Y
    show ((fun m => restrictB Aᶜ ((g X).1 m)), (g X).2) = ((fun m => restrictB Aᶜ ((g Y).1 m)), (g Y).2) ↔ _
    rw [Prod.mk.injEq, funext_iff]
    exact and_congr_left' (forall_congr' fun m => agreeOff_iff_compl.symm)
  have hK : ∀ X, (regEquiv g A X).1 = fun m => restrictB A ((g X).1 m) := fun X => rfl
  have hflip : ∀ x y : Cop n q t, (∀ m, AgreeOff A (x m) (y m)) ↔ ∀ m, AgreeOff A (y m) (x m) :=
    fun x y => ⟨fun h m => (h m).symm, fun h m => (h m).symm⟩
  have hcard : ((Fintype.card (↥A → Fin q) : ℂ) ^ t)⁻¹ = (normL (t := t) q [(A, 1)] : ℂ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simp only [normL, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hnorm : ∀ σ : Perm (Fin t), normL q [(A, σ)] = normL (t := t) q [(A, 1)] := fun σ => by
    simp [normL]
  simp only [liftChoi, Matrix.of_apply, Matrix.sum_apply, approxChoi, blockMat, hker, hS, hK, hcard, hnorm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp : ((fun m => restrictB A ((g J1).1 m)), (fun m => restrictB A ((g B1).1 m))) =
        pairAct (↥A → Fin q) σ ((fun m => restrictB A ((g I1).1 m)), (fun m => restrictB A ((g A1).1 m))) ↔
      ((fun m => restrictB A ((g J1).1 m)) = (fun m => restrictB A ((g I1).1 m)) ∘ ⇑σ ∧
        (fun m => restrictB A ((g B1).1 m)) = (fun m => restrictB A ((g A1).1 m)) ∘ ⇑σ) := by
    rw [pairAct_apply, Prod.mk.injEq]
  have eA : (∀ m, AgreeOff A ((g A1).1 m) ((g I1).1 m)) ↔ ∀ m, AgreeOff A ((g I1).1 m) ((g A1).1 m) := hflip _ _
  have eB : (∀ m, AgreeOff A ((g B1).1 m) ((g J1).1 m)) ↔ ∀ m, AgreeOff A ((g J1).1 m) ((g B1).1 m) := hflip _ _
  have eτ1 : ((g A1).2 = (g I1).2) = ((g I1).2 = (g A1).2) := propext eq_comm
  have eτ2 : ((g B1).2 = (g J1).2) = ((g J1).2 = (g B1).2) := propext eq_comm
  simp only [hp, eA, eB, eτ1, eτ2]
  by_cases t1 : (g I1).2 = (g A1).2 <;> by_cases t2 : (g J1).2 = (g B1).2 <;>
    by_cases a1 : ∀ m, AgreeOff A ((g I1).1 m) ((g A1).1 m) <;>
    by_cases a2 : ∀ m, AgreeOff A ((g J1).1 m) ((g B1).1 m) <;> simp [t1, t2, a1, a2]

/-- The numerical factor: `(1 - γ(D,t))⁻¹ ≤ exp(t²/q^ℓ)` for `D ≥ q^ℓ ≥ 2 t²`. -/
theorem gamma_bounds {D ℓ : ℕ} (hq : 1 ≤ q) (h2t : 2 * t ^ 2 ≤ q ^ ℓ) (hD : q ^ ℓ ≤ D) :
    glueGamma D t < 1 ∧ (1 - glueGamma D t)⁻¹ ≤ Real.exp ((t : ℝ) ^ 2 / (q : ℝ) ^ ℓ) ∧
      1 + glueGamma D t ≤ Real.exp ((t : ℝ) ^ 2 / (q : ℝ) ^ ℓ / 2) := by
  have hQ : 0 < q ^ ℓ := pow_pos (by omega) _
  have hQr : (0 : ℝ) < (q : ℝ) ^ ℓ := by exact_mod_cast hQ
  have h1 : 1 + glueGamma D t ≤ Real.exp ((t : ℝ) ^ 2 / (q : ℝ) ^ ℓ / 2) := by
    have := one_add_glueGamma_le_exp_of_le (k := t) hQ hD
    rw [Nat.cast_pow] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [div_div, mul_comm]
  set y := Real.exp ((t : ℝ) ^ 2 / (q : ℝ) ^ ℓ / 2) with hy
  have hx : (t : ℝ) ^ 2 / (q : ℝ) ^ ℓ / 2 ≤ 1 / 4 := by
    have : (2 * (t : ℝ) ^ 2) ≤ (q : ℝ) ^ ℓ := by exact_mod_cast h2t
    have : (t : ℝ) ^ 2 / (q : ℝ) ^ ℓ ≤ 1 / 2 := by
      rw [div_le_iff₀ hQr]; linarith
    linarith
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  have hy2 : y ≤ 4 / 3 := (Real.exp_le_exp.mpr hx).trans exp_quarter_le
  have hpos : 0 < 1 - glueGamma D t := by linarith
  refine ⟨by linarith, ?_, h1⟩
  have h2 : y ^ 2 = Real.exp ((t : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
    rw [hy, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [← h2, inv_eq_one_div, div_le_iff₀ hpos]
  refine (one_le_sq_mul_two_sub hy1 hy2).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Gluing of overlapping blocks in an arbitrary temporal order**, register form. For representations `π j` with the
copy ranges of the blocks `A j` and `πU` with that of all sites, and `2 t² ≤ q^ℓ`:
`T_{A_M} ∘ ⋯ ∘ T_{A_0} ≤_CP exp(2 (M+1) t² / q^ℓ) · T_V`. -/
theorem groupTwirl_blocks_cpLe {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ)
    (h2t : 2 * t ^ 2 ≤ q ^ ℓ) (g : I ≃ (Fin t → StrongDesign.Reg n q) × T)
    (π : ∀ j, StrongDesign.UG (↥(A j) → Fin q) →ₜ* Matrix.unitaryGroup I ℂ)
    (hπ : ∀ j, GlueCopyRange g (A j) (π j))
    (πU : StrongDesign.UG (↥(Finset.univ : Finset (Fin n)) → Fin q) →ₜ* Matrix.unitaryGroup I ℂ)
    (hπU : GlueCopyRange g Finset.univ πU) :
    CPLe (seqComp fun j => groupTwirl (StrongDesign.haar _) (π j))
      (((Real.exp (2 * ((M : ℝ) + 1) * (t : ℝ) ^ 2 / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
        groupTwirl (StrongDesign.haar _) πU) := by
  -- the block twirls as region twirls
  have hreg : ∀ j, groupTwirl (StrongDesign.haar (↥(A j) → Fin q)) (π j) =
      regionTwirl (↥(A j) → Fin q) t (regEquiv g (A j)) := fun j =>
    groupTwirl_eq_regionTwirl_of_copyRange g (A j) (π j) (hπ j) (Equiv.refl _) (regEquiv g (A j))
      (fun _ _ => rfl) (fun X Y => by
        show ((fun m => restrictB (A j)ᶜ ((g X).1 m)), (g X).2) =
          ((fun m => restrictB (A j)ᶜ ((g Y).1 m)), (g Y).2) ↔ _
        rw [Prod.mk.injEq, funext_iff]
        exact and_congr_left' (forall_congr' fun m => agreeOff_iff_compl.symm))
  set φ : (↥(Finset.univ : Finset (Fin n)) → Fin q) ≃ StrongDesign.Reg n q :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ) (Equiv.refl _) with hφ
  have hU : groupTwirl (StrongDesign.haar _) πU = regionTwirl (Fin n → Fin q) t g :=
    groupTwirl_eq_regionTwirl_of_copyRange g Finset.univ πU hπU φ g (fun X m => by
        funext x
        rfl) (fun X Y => by
        have : ∀ m, AgreeOff (Finset.univ : Finset (Fin n)) ((g X).1 m) ((g Y).1 m) :=
          fun m k hk => absurd (Finset.mem_univ k) hk
        exact ⟨fun h => ⟨this, h⟩, fun h => h.2⟩)
  -- dimensions
  have hcard : ∀ B : Finset (Fin n), Fintype.card (↥B → Fin q) = q ^ B.card := fun B => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hblock : ∀ j, q ^ ℓ ≤ Fintype.card (↥(A j) → Fin q) := fun j => by
    rw [hcard]; exact Nat.pow_le_pow_right (by omega) (G.card_block j)
  have hℓn : ℓ ≤ n := (G.card_block 0).trans (by simpa using Finset.card_le_univ (A 0))
  have hall : q ^ ℓ ≤ Fintype.card (Fin n → Fin q) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) hℓn
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have htD : ∀ {D : ℕ}, q ^ ℓ ≤ D → t ≤ D := fun {D} h =>
    ((Nat.le_self_pow two_ne_zero t).trans (by omega : t ^ 2 ≤ 2 * t ^ 2)).trans (h2t.trans h)
  set x : ℝ := (t : ℝ) ^ 2 / (q : ℝ) ^ ℓ with hx
  have happrox : ∀ j, IsCP (approxBlock g (A j)) := fun j => by
    rw [← approxMap_regEquiv hq]
    exact isCP_approxMap (htD (hblock j)) _
  have hcpA : ∀ j, IsCP (groupTwirl (StrongDesign.haar (↥(A j) → Fin q)) (π j)) := fun j => isCP_groupTwirl _ _
  set c : Fin (M + 1) → ℝ := fun j => (1 - glueGamma (Fintype.card (↥(A j) → Fin q)) t)⁻¹ with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    have := (gamma_bounds hq h2t (hblock j)).1
    exact inv_nonneg.2 (by linarith)
  have step1 : CPLe (seqComp fun j => groupTwirl (StrongDesign.haar _) (π j))
      (((∏ j, c j : ℝ) : ℂ) • seqComp fun j => approxBlock g (A j)) := by
    refine cpLe_seqComp hc0 hcpA happrox fun j => ?_
    rw [hreg, ← approxMap_regEquiv hq]
    exact regionTwirl_cpLe_approxMap (htD (hblock j)) (gamma_bounds hq h2t (hblock j)).1 _
  have hprod : (∏ j, c j) ≤ Real.exp x ^ (M + 1) := by
    refine (Finset.prod_le_prod₀ (fun j _ => hc0 j) fun j _ => (gamma_bounds hq h2t (hblock j)).2.1).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hg0 : ∀ D, 0 ≤ glueGamma D t := fun D => glueGamma_nonneg D t
  set d : ℝ := (1 + glueGamma (q ^ ℓ) t) ^ M with hd
  have hd0 : 0 ≤ d := pow_nonneg (by have := hg0 (q ^ ℓ); linarith) _
  have step2 := seqComp_approxBlock_cpLe hq G g happrox
  have step3 := approxMap_cpLe_regionTwirl (htD hall) (gamma_bounds hq h2t hall).1.le g
  set e : ℝ := 1 + glueGamma (Fintype.card (Fin n → Fin q)) t with he
  have he0 : 0 ≤ e := by have := hg0 (Fintype.card (Fin n → Fin q)); rw [he]; linarith
  have hp0 : 0 ≤ ∏ j, c j := Finset.prod_nonneg fun j _ => hc0 j
  have chain : CPLe (seqComp fun j => groupTwirl (StrongDesign.haar _) (π j))
      ((((∏ j, c j) * d * e : ℝ) : ℂ) • regionTwirl (Fin n → Fin q) t g) := by
    refine step1.trans ?_
    have h2 := CPLe.smul step2 (c := ((∏ j, c j : ℝ) : ℂ)) (by exact_mod_cast hp0)
    have h3 := CPLe.smul step3 (c := (((∏ j, c j) * d : ℝ) : ℂ)) (by exact_mod_cast mul_nonneg hp0 hd0)
    rw [smul_smul, ← Complex.ofReal_mul] at h2
    rw [smul_smul, ← Complex.ofReal_mul] at h3
    exact h2.trans h3
  have hfac : (∏ j, c j) * d * e ≤ Real.exp (2 * ((M : ℝ) + 1) * (t : ℝ) ^ 2 / (q : ℝ) ^ ℓ) := by
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have h1 : d ≤ Real.exp (x / 2) ^ M :=
      pow_le_pow_left₀ (by have := hg0 (q ^ ℓ); linarith) (gamma_bounds hq h2t le_rfl).2.2 _
    have h2 : e ≤ Real.exp (x / 2) := (gamma_bounds hq h2t hall).2.2
    refine (mul_le_mul (mul_le_mul hprod h1 hd0 (by positivity)) h2 he0 (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have e : 2 * ((M : ℝ) + 1) * (t : ℝ) ^ 2 / (q : ℝ) ^ ℓ = 2 * ((M : ℝ) + 1) * x := by rw [hx]; ring
    rw [e]
    push_cast
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith only [hx0, mul_nonneg this hx0]
  rw [hU]
  refine chain.trans ?_
  have h0 := (isCP_regionTwirl (κ := Fin n → Fin q) (k := t) g).smul (c := ((Real.exp (2 * ((M : ℝ) + 1) * (t : ℝ) ^ 2 /
    (q : ℝ) ^ ℓ) - (∏ j, c j) * d * e : ℝ) : ℂ)) (by exact_mod_cast sub_nonneg.2 hfac)
  unfold CPLe
  convert h0 using 1
  ext X i j
  simp [sub_mul]

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- **Gluing of overlapping blocks in an arbitrary temporal order** (ordinary sectors). Blocks `A 0, …, A M` as in
`BlockChain A ℓ`, `p = 0 ∨ p' = 0`, `2 (p + p')² ≤ q^ℓ`:
`E_{A_M} ∘ ⋯ ∘ E_{A_0} ≤_CP exp(2 (M+1) (p+p')² / q^ℓ) · E`. -/
theorem regionCE_blocks_cpLe {A : Fin (M + 1) → Finset (Fin n)} {ℓ : ℕ} (hq : 1 ≤ q) (G : BlockChain A ℓ)
    (p p' : ℕ) (hs : p = 0 ∨ p' = 0) (h2t : 2 * (p + p') ^ 2 ≤ q ^ ℓ) :
    CPLe (seqComp fun j => regionCE (q := q) p p' α (A j))
      (((Real.exp (2 * ((M : ℝ) + 1) * ((p + p' : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ ℓ) : ℝ) : ℂ) •
        haarCE p p' α) := by
  rw [haarCE_eq_regionCE_univ]
  rcases hs with rfl | rfl
  · simp only [zero_add] at h2t ⊢
    exact groupTwirl_blocks_cpLe hq G h2t (glueGP' α p') _ (fun j => glueCopyRange_zero_left p' _) _
      (glueCopyRange_zero_left p' _)
  · simp only [add_zero] at h2t ⊢
    exact groupTwirl_blocks_cpLe hq G h2t (glueGP α p) _ (fun j => glueCopyRange_zero_right p _) _
      (glueCopyRange_zero_right p _)

end Twirls

end StrongKDesign.Chosen
