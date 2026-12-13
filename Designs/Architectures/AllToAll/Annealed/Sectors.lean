import StrongKDesign.RandomEdge.Annealed.Base
import Architectures.AllToAll.Annealed.Step1

/-!
# The induction on `min(p, p')` for i.i.d. random gates and the middle assembly

Brief `Notes/plans/ANNEALED_BRIEF.md`, track T6. The i.i.d. version of `StrongKDesign/Middle/ArbSectors.lean`.
Notation: `ℓ = arbEll n q k θ`, `a0 = annA0`, `Φ = avgGateCE`, `x(σ) = D(σ‖E σ)`, `g = gAvg`.

For a mixed sector `(r + 1, r' + 1)` and a trajectory state `σ = Φ^{a + N₁ + s} ρ₀`, the order `v` given by `hreg`
at `σ` and the region twirl `F` of the first `2ℓ` sites of `v`,
`x(σ) ≤ D(σ‖Fσ) + D(Fσ‖Z Fσ) + D(Zσ‖E Zσ) ≤ a0 · g(σ) + t/4 + t/4`
(`Rqc.Drel_le_add_pinch`, the coherence bound `CohLeRI` and Step 1 `Drel_pinch_annChan_le`, all at the time of `σ`).
The per-gate engine `AnnEngine` with `c = A = a0`, `β = t/2` and `annNq ≥ (1 + a0) Λ` further gates then gives
`x ≤ tmin/2 + t/2 ≤ t`.

## Main results

* **`entropyLeI_mixed_ann`**: every mixed sector satisfies `EntropyLeI … θ` after `Nann` further gates;
* **`middleAnn_of_parts`**: the middle theorem `AFwdLe (iidLaw n q (a + b)) k θ` for `b ≥ Nann`, from the sector
  bounds and the reduction to `AFwdLe`;
* `entropyLeI_mixed_ann_of`, `middleAnn_of_parts_of`: the same with the number of gates `annNord` for the ordinary
  and `Q` sectors replaced by any `N₀` (the two results above are the case `N₀ = annNord`, where
  `Nann = annNord + midJ k * annNq`).
-/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace StrongKDesign

open StrongDesign

variable {n q k : ℕ} {Δ θ : ℝ}

/-- **One level of Eisert's induction for i.i.d. random gates.** Sector `(r + 1, r' + 1)`, target `t ≥ midTmin`.
If from time `a + N₁` on the lower sector and the `Q` sector are within `t/4` and the coherence after the twirl of
any region of `2ℓ` sites is at most `t/4`, the sector is within `t` from time `a + N₁ + annNq` on. -/
private theorem s6_secLeI_step_ann (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hn : 2 * arbEll n q k θ ≤ n) (heng : AnnEngine n q k θ) {r r' : ℕ} (hpk : r + r' + 2 ≤ k)
    (hreg : ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q (r + 1) (r' + 1) × α) (PReg n q (r + 1) (r' + 1) × α) ℂ), ρ.PosDef →
      ρ.trace.re = 1 → ∃ v : Fin n ≃ Fin n,
        Rqc.Drel ρ (regionCE (r + 1) (r' + 1) α (pathSitesV v 0 (2 * arbEll n q k θ)) ρ) ≤
          annA0 n q k Δ θ * gAvg (r + 1) (r' + 1) α ρ)
    {a : ℕ} {t : ℝ} (ht : midTmin k θ ≤ t) {N₁ : ℕ}
    (hlow : ∀ s, N₁ ≤ s → SecLeI n q r r' (a + s) (t / 4))
    (hQ : ∀ s, N₁ ≤ s → QSecLeI n q r r' (a + s) (t / 4))
    (hcoh : ∀ s, N₁ ≤ s → ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ →
      CohLeRI n q r r' B (a + s) (t / 4))
    {N : ℕ} (hN : N₁ + annNq n q k Δ θ ≤ N) :
    SecLeI n q (r + 1) (r' + 1) (a + N) t := by
  intro α _ _ ρ0 hρ0 hpd0
  have htm := midTmin_pos (k := k) hθ
  have ht0 : 0 < t := lt_of_lt_of_le htm ht
  set ℓ := arbEll n q k θ with hℓ
  set a0 := annA0 n q k Δ θ with ha0
  have ha00 : 0 ≤ a0 := annA0_nonneg hq hk hn2 hθ hθ2 hΔ
  set ρ := annChan (r + 1) (r' + 1) α (a + N₁) ρ0 with hρdef
  have hρpd : ρ.PosDef := posDef_annChan _ _ α hn2 _ hpd0
  have hρtr : ρ.trace.re = 1 := by rw [hρdef, trace_annChan _ _ α hn2]; exact hρ0.2
  have hE := isCondExp_haarCE (n := n) (q := q) (r + 1) (r' + 1) α
  have hPh := conjTranspose_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hPP := pairProj_mul_self (n := n) (q := q) (r := r) (r' := r') α
  have hPc := inRepCommutant_pairProj (n := n) (q := q) (r := r) (r' := r') α
  have hZ := Rqc.isCondExp_pinch hPh hPP
  have hEZ : ∀ X, haarCE (r + 1) (r' + 1) α (Rqc.pinch (pairProj r r' α) X) = haarCE (r + 1) (r' + 1) α X :=
    fun X => haarCE_pinch hPP hPc (pairCentral n q r r' α) X
  have hstat : ∀ s < N - N₁, Rqc.Drel (annChan (r + 1) (r' + 1) α s ρ)
      (haarCE (r + 1) (r' + 1) α (annChan (r + 1) (r' + 1) α s ρ)) ≤
        a0 * gAvg (r + 1) (r' + 1) α (annChan (r + 1) (r' + 1) α s ρ) + t / 2 := by
    intro s _
    have hσ0 : annChan (r + 1) (r' + 1) α s ρ = annChan (r + 1) (r' + 1) α (a + (N₁ + s)) ρ0 := by
      rw [hρdef, ← annChan_add, Nat.add_assoc]
    set σ := annChan (r + 1) (r' + 1) α s ρ with hσdef
    have hσpd : σ.PosDef := posDef_annChan _ _ α hn2 _ hρpd
    have hσtr : σ.trace.re = 1 := by rw [hσdef, trace_annChan _ _ α hn2]; exact hρtr
    obtain ⟨v, hv⟩ := hreg α σ hσpd hσtr
    set F := regionCE (q := q) (r + 1) (r' + 1) α (pathSitesV v 0 (2 * ℓ)) with hFdef
    have hF : Rqc.IsCondExp F := isCondExp_regionCE (r + 1) (r' + 1) α _
    have hFP : F (pairProj r r' α) = pairProj r r' α := regionCE_pairProj α _
    have hFZ : ∀ X, Rqc.pinch (pairProj r r' α) (F X) = F (Rqc.pinch (pairProj r r' α) X) := fun X =>
      Rqc.pinch_map_of_fixed hF hFP X
    have hdec := Rqc.Drel_le_add_pinch hE hF hZ hFZ hEZ hσpd hσtr
    have hcard : (pathSitesV v 0 (2 * ℓ)).card = 2 * ℓ := by rw [card_pathSitesV v hn]; omega
    have hc := hcoh (N₁ + s) (by omega) _ hcard α ρ0 hρ0 hpd0
    rw [← hσ0] at hc
    have hz := Drel_pinch_annChan_le hn2 (by linarith) (hlow (N₁ + s) (by omega)) (hQ (N₁ + s) (by omega)) α hρ0
    rw [← hσ0] at hz
    linarith
  have hNq : (1 + a0) * arbLam n q k θ ≤ (N - N₁ : ℕ) :=
    le_trans le_annNq (by exact_mod_cast (by omega : annNq n q k Δ θ ≤ N - N₁))
  have h := heng (r + 1) (r' + 1) (by omega) a0 a0 (t / 2) ha00 le_rfl (by linarith) α ρ hρpd hρtr (N - N₁) hNq
    hstat
  have hNN : annChan (r + 1) (r' + 1) α (N - N₁) ρ = annChan (r + 1) (r' + 1) α (a + N) ρ0 := by
    rw [hρdef, ← annChan_add, show a + N₁ + (N - N₁) = a + N by omega]
  rw [hNN] at h
  linarith

/-- **Eisert's induction on `min(p, p')` for i.i.d. random gates**, large system (`2ℓ ≤ n`): if the ordinary and
the `Q` sectors are within `midTmin k θ` from `a + N₀` gates on, every sector with `min(p, p') = m`, `p + p' ≤ k`
is within `4^m · midTmin k θ` after `a + N₀ + m · annNq` gates. -/
private theorem s6_secLeI_level_ann (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hn : 2 * arbEll n q k θ ≤ n) (heng : AnnEngine n q k θ) {a N₀ : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s → SecLeI n q p p' (a + s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLeI n q r r' (a + s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ →
      CohLeRI n q r r' B (a + s) (midTmin k θ))
    (hreg : ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      ∃ v : Fin n ≃ Fin n, Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 (2 * arbEll n q k θ)) ρ) ≤
        annA0 n q k Δ θ * gAvg p p' α ρ) :
    ∀ m p p', min p p' = m → p + p' ≤ k → ∀ s, N₀ + m * annNq n q k Δ θ ≤ s →
      SecLeI n q p p' (a + s) (4 ^ m * midTmin k θ) := by
  intro m
  induction m with
  | zero =>
    intro p p' hm hpk s hs
    rw [pow_zero, one_mul]
    exact hord p p' (by omega) hpk s (by simpa using hs)
  | succ m ih =>
    intro p p' hm hpk s hs
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', p' = r' + 1 := ⟨p' - 1, by omega⟩
    have hmin : min r r' = m := by omega
    have htm := midTmin_pos (k := k) hθ
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have ht4 : 4 ^ (m + 1) * midTmin k θ / 4 = 4 ^ m * midTmin k θ := by rw [pow_succ]; ring
    have hle : midTmin k θ ≤ 4 ^ m * midTmin k θ := le_mul_of_one_le_left htm.le h4
    have hle' : midTmin k θ ≤ 4 ^ (m + 1) * midTmin k θ :=
      le_mul_of_one_le_left htm.le (one_le_pow₀ (by norm_num))
    have hs' : N₀ + m * annNq n q k Δ θ + annNq n q k Δ θ ≤ s := by
      rw [add_mul, one_mul] at hs
      omega
    refine s6_secLeI_step_ann hq hk hn2 hθ hθ2 hΔ hn heng (by omega) (hreg _ _ hpk) hle'
      (N₁ := N₀ + m * annNq n q k Δ θ) ?_ ?_ ?_ hs'
    · intro s' hs'
      rw [ht4]
      exact ih r r' hmin (by omega) s' hs'
    · intro s' hs'
      rw [ht4]
      exact (hQ r r' (by omega) s' (by omega)).mono hle
    · intro s' _ B hB
      rw [ht4]
      exact (hcoh r r' (by omega) s' B hB).mono hle

/-- **The mixed sectors for i.i.d. random gates, general start `N₀`** (`p, p' ≥ 1`, `p + p' ≤ k`) on a large
system (`2 arbEll ≤ n`): after `a + s` gates with `s ≥ N₀ + midJ k * annNq`, `EntropyLeI n q p p' (a + s) θ`.
Inputs: the per-gate engine (`heng`), the ordinary sectors (`hord`) and the `Q` sectors (`hQ`) from `N₀` further
gates on, the coherence after any region twirl of `2ℓ` sites (`hcoh`), and the averaged region bound (`hreg`, rate
`annA0`). -/
theorem entropyLeI_mixed_ann_of (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hn : 2 * arbEll n q k θ ≤ n) (heng : AnnEngine n q k θ)
    {a N₀ : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s → SecLeI n q p p' (a + s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, N₀ ≤ s → QSecLeI n q r r' (a + s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ →
      CohLeRI n q r r' B (a + s) (midTmin k θ))
    (hreg : ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      ∃ v : Fin n ≃ Fin n, Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 (2 * arbEll n q k θ)) ρ) ≤
        annA0 n q k Δ θ * gAvg p p' α ρ)
    {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) {s : ℕ}
    (hs : N₀ + midJ k * annNq n q k Δ θ ≤ s) :
    EntropyLeI n q p p' (a + s) θ := by
  have hmJ : min p p' ≤ midJ k := by unfold midJ; omega
  have _hpp : 1 ≤ min p p' := le_min hp hp'
  have hNs : N₀ + min p p' * annNq n q k Δ θ ≤ s := by
    have := Nat.mul_le_mul_right (annNq n q k Δ θ) hmJ
    omega
  have h := s6_secLeI_level_ann hq hk hn2 hθ hθ2 hΔ hn heng hord hQ hcoh hreg (min p p') p p' rfl hpk s hNs
  refine h.mono ?_
  have h4 : (4 : ℝ) ^ min p p' ≤ 4 ^ midJ k := pow_le_pow_right₀ (by norm_num) hmJ
  have htm := midTmin_pos (k := k) hθ
  have e : (4 : ℝ) ^ midJ k * midTmin k θ = 2 * θ ^ 2 := by
    unfold midTmin midT
    field_simp
  calc (4 : ℝ) ^ min p p' * midTmin k θ ≤ 4 ^ midJ k * midTmin k θ := mul_le_mul_of_nonneg_right h4 htm.le
    _ = 2 * θ ^ 2 := e

/-- **The mixed sectors for i.i.d. random gates** (`p, p' ≥ 1`, `p + p' ≤ k`) on a large system (`2 arbEll ≤ n`):
after `a + s` gates with `s ≥ Nann`, `EntropyLeI n q p p' (a + s) θ`. Inputs: the per-gate engine (`heng`), the
ordinary sectors (`hord`), the `Q` sectors (`hQ`) and the coherence after any region twirl of `2ℓ` sites (`hcoh`)
from `annNord` further gates on, and the averaged region bound (`hreg`, rate `annA0`). The case `N₀ = annNord` of
`entropyLeI_mixed_ann_of`. -/
theorem entropyLeI_mixed_ann (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) (hn : 2 * arbEll n q k θ ≤ n) (heng : AnnEngine n q k θ)
    {a : ℕ}
    (hord : ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, annNord n q k Δ θ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ))
    (hQ : ∀ r r', r + r' + 2 ≤ k → ∀ s, annNord n q k Δ θ ≤ s → QSecLeI n q r r' (a + s) (midTmin k θ))
    (hcoh : ∀ r r', r + r' + 2 ≤ k → ∀ s, ∀ B : Finset (Fin n), B.card = 2 * arbEll n q k θ →
      CohLeRI n q r r' B (a + s) (midTmin k θ))
    (hreg : ∀ p p', p + p' ≤ k → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (ρ : Matrix (PReg n q p p' × α) (PReg n q p p' × α) ℂ), ρ.PosDef → ρ.trace.re = 1 →
      ∃ v : Fin n ≃ Fin n, Rqc.Drel ρ (regionCE p p' α (pathSitesV v 0 (2 * arbEll n q k θ)) ρ) ≤
        annA0 n q k Δ θ * gAvg p p' α ρ)
    {p p' : ℕ} (hp : 1 ≤ p) (hp' : 1 ≤ p') (hpk : p + p' ≤ k) {s : ℕ} (hs : Nann n q k Δ θ ≤ s) :
    EntropyLeI n q p p' (a + s) θ :=
  entropyLeI_mixed_ann_of (N₀ := annNord n q k Δ θ) hq hk hn2 hθ hθ2 hΔ hn heng hord hQ hcoh hreg hp hp' hpk hs

/-- **The annealed middle theorem from its parts, general start `N₀`.** After a prefix of `a` gates and
`b ≥ N₀ + midJ k * annNq` further gates, the i.i.d. law is `θ`-close to Haar in the forward `k`-th moment, given:
the small-system bound (`hsmall`) and the ordinary sectors on a large system (`hord`) from `N₀` further gates on,
the mixed sectors on a large system (`hmixed`), and the reduction of `AFwdLe` to the entropy bounds of all sectors
(`hred`). -/
theorem middleAnn_of_parts_of (hθ : 0 < θ) {a N₀ : ℕ}
    (hsmall : n < 2 * arbEll n q k θ → ∀ p p', p + p' ≤ k → ∀ s, N₀ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ / 2))
    (hord : 2 * arbEll n q k θ ≤ n → ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, N₀ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ))
    (hmixed : 2 * arbEll n q k θ ≤ n → ∀ p p', 1 ≤ p → 1 ≤ p' → p + p' ≤ k → ∀ s,
      N₀ + midJ k * annNq n q k Δ θ ≤ s → EntropyLeI n q p p' (a + s) θ)
    (hred : ∀ T : ℕ, (∀ p p', p + p' ≤ k → EntropyLeI n q p p' T θ) → AFwdLe (iidLaw n q T) k θ)
    {b : ℕ} (hb : N₀ + midJ k * annNq n q k Δ θ ≤ b) :
    AFwdLe (iidLaw n q (a + b)) k θ := by
  have htm := midTmin_pos (k := k) hθ
  have hT : midTmin k θ ≤ 2 * θ ^ 2 := midTmin_le_midT hθ
  have hbN : N₀ ≤ b := le_trans (Nat.le_add_right _ _) hb
  refine hred (a + b) fun p p' hpk => ?_
  rcases lt_or_ge n (2 * arbEll n q k θ) with hsm | hlg
  · exact (hsmall hsm p p' hpk b hbN).mono (by linarith)
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · exact (hord hlg p p' (Or.inl hp) hpk b hbN).mono hT
    rcases Nat.eq_zero_or_pos p' with hp' | hp'
    · exact (hord hlg p p' (Or.inr hp') hpk b hbN).mono hT
    exact hmixed hlg p p' hp hp' hpk b hb

/-- **The annealed middle theorem from its parts.** After a prefix of `a` gates and `b ≥ Nann` further gates, the
i.i.d. law is `θ`-close to Haar in the forward `k`-th moment, given: the small-system bound (`hsmall`), the
ordinary sectors (`hord`) and the mixed sectors (`hmixed`) on a large system, and the reduction of `AFwdLe` to the
entropy bounds of all sectors (`hred`). The case `N₀ = annNord` of `middleAnn_of_parts_of`. -/
theorem middleAnn_of_parts (hq : 2 ≤ q) (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hΔ : 0 < Δ) {a : ℕ}
    (hsmall : n < 2 * arbEll n q k θ → ∀ p p', p + p' ≤ k → ∀ s, annNord n q k Δ θ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ / 2))
    (hord : 2 * arbEll n q k θ ≤ n → ∀ p p', (p = 0 ∨ p' = 0) → p + p' ≤ k → ∀ s, annNord n q k Δ θ ≤ s →
      SecLeI n q p p' (a + s) (midTmin k θ))
    (hmixed : 2 * arbEll n q k θ ≤ n → ∀ p p', 1 ≤ p → 1 ≤ p' → p + p' ≤ k → ∀ s, Nann n q k Δ θ ≤ s →
      EntropyLeI n q p p' (a + s) θ)
    (hred : ∀ T : ℕ, (∀ p p', p + p' ≤ k → EntropyLeI n q p p' T θ) → AFwdLe (iidLaw n q T) k θ)
    {b : ℕ} (hb : Nann n q k Δ θ ≤ b) :
    AFwdLe (iidLaw n q (a + b)) k θ := by
  have _ := hq
  have _ := hk
  have _ := hn2
  have _ := hθ2
  have _ := hΔ
  exact middleAnn_of_parts_of (Δ := Δ) (N₀ := annNord n q k Δ θ) hθ hsmall hord hmixed hred hb

end StrongKDesign
