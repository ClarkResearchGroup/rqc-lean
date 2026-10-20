import ExactEntropy.NoisyA.HierODE
import ExactEntropy.NoisyA.Product

/-!
# NoisyA/Bridge: Euler scheme versus exact solution of the hierarchy, uniformly in time

(`moment_theorem.tex`, Lemma 9(4), Lemma 10, proof of Proposition 11 "Euler error of the exact flow";
plan `writeups/noisy/thmA_formal_plan.md`, §0 Decision 2, §4 row `Bridge`.)

For product moments `π_κ`, `κ ∈ PW W`, we compare `q^E(t) = π(eul v γ t)` (Euler scheme, `t ∈ ℕ`) with
`q(t) = π(hierSol v γ · t)` (exact solution sampled at integer times).

* `hasDerivAt_prodMom`: product rule for `π_κ` along a differentiable family;
* `hasDerivAt_Q`: **Lemma 9(4)**, the product ODE `dq/ds = 𝓛 q` (from `alg_id`);
* `hasDerivAt_LQ`: `d/ds (𝓛 q) = 𝓛 (𝓛 q)` (linearity of `𝓛`);
* `abs_odeErr_le`: Euler defect of the exact flow, `|q(t+1) − (I+𝓛) q(t)| ≤ (v+γ)² (N W²)² M^W` when
  `m_W ≤ M` on `[t, t+1]` (mean value theorem twice; `N = #PW W`);
* `prod_gronwall_a_fin`: Lemma 10(a) for the product system with the error bound only up to the horizon;
* **`bridge_b`** (case (b), `θ₀ v ≤ 2γ`): `sup_t |π_κ(eul v γ t) − π_κ(hierSol v γ · t)| ≤ bridgeCb W θ₀ · (v+γ)`;
* **`bridge_a`** (case (a), `(v+γ) t ≤ T`): `|π_κ(eul v γ t) − π_κ(hierSol v γ · t)| ≤ bridgeCa W T · (v+γ)`;
* single moments `bridge_b_moment`, `bridge_a_moment`, and the forms `bridge_b_family`, `bridge_a_family`
  (products), `bridge_b_family_moment`, `bridge_a_family_moment` with an arbitrary family `m τ l` of solutions
  (`m_k(v t, γ t) = m (v t) (γ t) k 1` as in `TheoremA_b`).

Constants: `bridgeCb W θ₀ = K c (1 + W² N' c)^{(W+1)W}`, `c = (1 + 2/θ₀)/2`, `K = bridgeK W (statSup (1+1/θ₀) W)`;
`bridgeCa W T = K T e^{W² N' T}`, `K = bridgeK W (4^{W-1} e^{W T})`; `N' = #PWp W`.
-/

open Finset Set

noncomputable section

namespace NoisyA

/-! ## The product rule and the product ODE -/

/-- product rule for `π_κ(m(x)) = ∏_{k ∈ κ} m_k(x)` -/
theorem hasDerivAt_prodMom {m : ℕ → ℝ → ℝ} {m' : ℕ → ℝ} {s : ℝ} (h : ∀ j, HasDerivAt (m j) (m' j) s)
    (κ : Multiset ℕ) :
    HasDerivAt (fun x => prodMom (fun j => m j x) κ) (dprod (fun j => m j s) m' κ) s := by
  induction κ using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℝ)
  | cons k κ ih =>
    have e : (fun x => prodMom (fun j => m j x) (k ::ₘ κ)) = fun x => m k x * prodMom (fun j => m j x) κ :=
      funext fun x => prodMom_cons _ k κ
    rw [e, dprod_cons]
    exact (h k).mul ih

/-- the exact product moments `q_κ(s) = π_κ(hierSol v γ · s)` -/
def qE (v γ : ℝ) (s : ℝ) : Multiset ℕ → ℝ := prodMom (fun j => hierSol v γ j s)

/-- **Lemma 9(4)**: the product moments of the exact solution solve `dq/ds = 𝓛 q` -/
theorem hasDerivAt_Q (v γ : ℝ) {κ : Multiset ℕ} (hκ : ∀ x ∈ κ, 2 ≤ x) (s : ℝ) :
    HasDerivAt (fun x => qE v γ x κ) (Lop v γ (qE v γ s) κ) s := by
  have h := hasDerivAt_prodMom (m := hierSol v γ) (fun j => hasDerivAt_hierSol v γ j s) κ
  unfold qE
  rw [alg_id v γ (m := fun j => hierSol v γ j s) (hierSol_one v γ s) hκ]
  exact h

/-- `d/ds (𝓛 q(s))_κ = (𝓛 (𝓛 q(s)))_κ` for `κ ∈ PW W` -/
theorem hasDerivAt_LQ (v γ : ℝ) {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W) (s : ℝ) :
    HasDerivAt (fun x => Lop v γ (qE v γ x) κ) (Lop v γ (fun l => Lop v γ (qE v γ s) l) κ) s := by
  have e : (fun x => Lop v γ (qE v γ x) κ) = fun x => ∑ l ∈ PW W, Lmat v γ κ l * qE v γ x l :=
    funext fun x => Lop_eq_sum v γ _ (PW W) (terms_mem_PW v γ hκ)
  rw [e, Lop_eq_sum v γ _ (PW W) (terms_mem_PW v γ hκ)]
  exact HasDerivAt.fun_sum fun l hl => (hasDerivAt_Q v γ (mem_PW.mp hl).1 s).const_mul _

/-! ## Elementary bounds -/

/-- `|(𝓛π)_κ| ≤ N W² (v+γ) B` when `|π| ≤ B` on `PW W` (`N = #PW W`) -/
theorem abs_Lop_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W)
    {π : Multiset ℕ → ℝ} {B : ℝ} (hπ : ∀ l ∈ PW W, |π l| ≤ B) :
    |Lop v γ π κ| ≤ (PW W).card * (W ^ 2 * (v + γ)) * B := by
  rw [Lop_eq_sum v γ π (PW W) (terms_mem_PW v γ hκ)]
  calc |∑ l ∈ PW W, Lmat v γ κ l * π l| ≤ ∑ l ∈ PW W, |Lmat v γ κ l * π l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ PW W, W ^ 2 * (v + γ) * B := sum_le_sum fun l hl => by
        rw [abs_mul]
        exact mul_le_mul (abs_Lmat_le hv hγ hκ l) (hπ l hl) (abs_nonneg _) (by positivity)
    _ = (PW W).card * (W ^ 2 * (v + γ)) * B := by rw [sum_const, nsmul_eq_mul]; ring

/-- `0 ≤ π_κ(m) ≤ M^{ℓ(κ)}` when `0 ≤ m_k ≤ M` on `κ` -/
theorem prodMom_le_pow {m : ℕ → ℝ} {M : ℝ} {κ : Multiset ℕ} (h : ∀ k ∈ κ, 0 ≤ m k ∧ m k ≤ M) :
    0 ≤ prodMom m κ ∧ prodMom m κ ≤ M ^ Multiset.card κ := by
  induction κ using Multiset.induction_on with
  | empty => simp
  | cons k κ ih =>
    obtain ⟨h0, h1⟩ := ih fun j hj => h j (Multiset.mem_cons_of_mem hj)
    have hk := h k (Multiset.mem_cons_self k κ)
    rw [prodMom_cons, Multiset.card_cons, pow_succ]
    exact ⟨mul_nonneg hk.1 h0, by rw [mul_comm (M ^ _)]; exact mul_le_mul hk.2 h1 h0 (hk.1.trans hk.2)⟩

/-- `|π_κ(m)| ≤ M^W` on `PW W` when `1 ≤ m_j ≤ M` for `1 ≤ j ≤ W` -/
theorem abs_prodMom_le {m : ℕ → ℝ} {W : ℕ} {M : ℝ} (hm : ∀ j, 1 ≤ j → j ≤ W → 1 ≤ m j ∧ m j ≤ M)
    (hM : 1 ≤ M) {κ : Multiset ℕ} (hκ : κ ∈ PW W) : |prodMom m κ| ≤ M ^ W := by
  obtain ⟨hκ2, hκW⟩ := mem_PW.mp hκ
  have hkW : ∀ k ∈ κ, k ≤ W := fun k hk => (Multiset.le_sum_of_mem hk).trans hκW
  obtain ⟨h0, h1⟩ := prodMom_le_pow (m := m) (M := M) (κ := κ) fun k hk => by
    have := hm k (by have := hκ2 k hk; omega) (hkW k hk); exact ⟨by linarith [this.1], this.2⟩
  have hc : Multiset.card κ ≤ W := by have := two_mul_card_le_sum hκ2; omega
  rw [abs_of_nonneg h0]
  exact h1.trans (pow_le_pow_right₀ hM hc)

/-- monotonicity in `n` of the exact solution, iterated -/
theorem hierSol_mono {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {s : ℝ} (hs : 0 ≤ s) {n n' : ℕ} (h : n ≤ n') :
    hierSol v γ n s ≤ hierSol v γ n' s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans ((isHier_hierSol v γ).le_succ hv hγ (n + d) s hs)

/-! ## Euler defect of the exact flow -/

/-- the Euler defect `e″(t) = q(t+1) − (I + 𝓛) q(t)` of the exact product moments -/
def odeErr (v γ t : ℝ) (κ : Multiset ℕ) : ℝ :=
  qE v γ (t + 1) κ - qE v γ t κ - Lop v γ (qE v γ t) κ

/-- the constant of the Euler defect of the exact flow -/
def odeErrC (W : ℕ) (M : ℝ) : ℝ := (((PW W).card : ℝ) * W ^ 2) ^ 2 * M ^ W

/-- bounds on the exact solution transfer to the product moments -/
theorem abs_qE_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} {s M : ℝ} (hs : 0 ≤ s) (hM1 : 1 ≤ M)
    (hM : hierSol v γ W s ≤ M) {l : Multiset ℕ} (hl : l ∈ PW W) : |qE v γ s l| ≤ M ^ W :=
  abs_prodMom_le (fun j _ hj => ⟨(isHier_hierSol v γ).one_le hv hγ j s hs,
    (hierSol_mono hv hγ hs hj).trans hM⟩) hM1 hl

/-- **Euler defect of the exact flow** (proof of Prop. 11): if `m_W ≤ M` on `[t, t+1]` (`t ≥ 0`, `M ≥ 1`), then
`|q(t+1) − (I + 𝓛) q(t)|_κ ≤ (v+γ)² (N W²)² M^W` on `PW W`. -/
theorem abs_odeErr_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} {t M : ℝ} (ht : 0 ≤ t) (hM1 : 1 ≤ M)
    (hM : ∀ s ∈ Icc t (t + 1), hierSol v γ W s ≤ M) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |odeErr v γ t κ| ≤ (v + γ) ^ 2 * odeErrC W M := by
  set N : ℝ := ((PW W).card : ℝ) with hN
  set c : ℝ := N * (W ^ 2 * (v + γ))
  have hc : 0 ≤ c := by positivity
  set B2 : ℝ := c * (c * M ^ W)
  have hL1 : ∀ s ∈ Icc t (t + 1), ∀ l ∈ PW W, |Lop v γ (qE v γ s) l| ≤ c * M ^ W := fun s hs l hl =>
    abs_Lop_le hv hγ hl fun l' hl' => abs_qE_le hv hγ (ht.trans hs.1) hM1 (hM s hs) hl'
  have hL2 : ∀ s ∈ Icc t (t + 1), |Lop v γ (fun l => Lop v γ (qE v γ s) l) κ| ≤ B2 := fun s hs =>
    abs_Lop_le hv hγ hκ (hL1 s hs)
  set D : ℝ → ℝ := fun x => Lop v γ (qE v γ x) κ with hD
  -- the derivative `D = 𝓛 q` is `B2`-Lipschitz on `[t, t+1]`
  have hDlip : ∀ x ∈ Icc t (t + 1), ‖D x - D t‖ ≤ B2 * (x - t) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (f := D)
      (fun x _ => (hasDerivAt_LQ v γ hκ x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hL2 x (Ico_subset_Icc_self hx))
  -- `g(x) = q_κ(x) − x D(t)` has derivative `D(x) − D(t)`
  have hg := norm_image_sub_le_of_norm_deriv_le_segment' (a := t) (b := t + 1)
    (f := fun x => qE v γ x κ - x * D t) (f' := fun x => D x - D t) (C := B2)
    (fun x _ => by
      have h1 : HasDerivAt (fun y => qE v γ y κ - y * D t) (D x - 1 * D t) x :=
        (hasDerivAt_Q v γ (mem_PW.mp hκ).1 x).sub ((hasDerivAt_id x).mul_const (D t))
      rw [one_mul] at h1
      exact h1.hasDerivWithinAt)
    (fun x hx => by
      have := hDlip x (Ico_subset_Icc_self hx)
      have hx1 : x - t ≤ 1 := by linarith [hx.2]
      have hB2 : 0 ≤ B2 := by positivity
      nlinarith)
    (t + 1) ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs] at hg
  have e : odeErr v γ t κ = qE v γ (t + 1) κ - (t + 1) * D t - (qE v γ t κ - t * D t) := by
    unfold odeErr; simp only [hD]; ring
  rw [e]
  calc _ ≤ B2 * (t + 1 - t) := hg
    _ = (v + γ) ^ 2 * odeErrC W M := by unfold odeErrC; simp only [B2, c, N]; ring

/-! ## The difference `X = π(eul) − q` and its recursion -/

/-- the difference of the Euler and exact product moments at integer times -/
def Xd (v γ : ℝ) (t : ℕ) : Multiset ℕ → ℝ := prodMom (eul v γ t) - qE v γ t

theorem Xd_empty (v γ : ℝ) (t : ℕ) : Xd v γ t 0 = 0 := by simp [Xd, qE]

theorem Xd_init (v γ : ℝ) (κ : Multiset ℕ) : Xd v γ 0 κ = 0 := by
  have h : (fun j => hierSol v γ j ((0 : ℕ) : ℝ)) = fun _ => 1 :=
    funext fun j => by simpa using (isHier_hierSol v γ).1 j
  simp only [Xd, qE, Pi.sub_apply, h]
  simp [eul, prodMom]

theorem Xd_step (v γ : ℝ) (t : ℕ) (κ : Multiset ℕ) :
    Xd v γ (t + 1) κ = Xd v γ t κ + Lop v γ (Xd v γ t) κ + (eulErr v γ t κ - odeErr v γ t κ) := by
  simp only [Xd, Pi.sub_apply]
  rw [Lop_sub, eul_prod_step v γ t κ]
  unfold odeErr
  push_cast
  ring

/-! ## Lemma 10(a) with a finite horizon -/

/-- the sequence `X` up to time `t₀`, continued by the homogeneous recursion afterwards -/
def truncSeq (v γ : ℝ) (X : ℕ → Multiset ℕ → ℝ) (t₀ : ℕ) : ℕ → Multiset ℕ → ℝ
  | 0 => X 0
  | t + 1 => if t < t₀ then X (t + 1) else
      fun κ => if κ = 0 then 0 else truncSeq v γ X t₀ t κ + Lop v γ (truncSeq v γ X t₀ t) κ

theorem truncSeq_eq (v γ : ℝ) (X : ℕ → Multiset ℕ → ℝ) (t₀ : ℕ) :
    ∀ t ≤ t₀, truncSeq v γ X t₀ t = X t := by
  intro t ht
  cases t with
  | zero => rfl
  | succ t => simp only [truncSeq, show t < t₀ by omega, ↓reduceIte]

/-- **Lemma 10(a) for the product system, finite horizon**: the error bound is only needed for `t < t₀`. -/
theorem prod_gronwall_a_fin {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ}
    (X r : ℕ → Multiset ℕ → ℝ) {rbar : ℝ} (hr0 : 0 ≤ rbar) (hX0 : ∀ t, X t 0 = 0)
    (hX : ∀ t, ∀ κ ∈ PWp W, X (t + 1) κ = X t κ + Lop v γ (X t) κ + r t κ) {t₀ : ℕ}
    (hr : ∀ t < t₀, ∀ κ ∈ PWp W, |r t κ| ≤ rbar) (hinit : ∀ κ ∈ PWp W, X 0 κ = 0) :
    ∀ κ ∈ PWp W, |X t₀ κ| ≤ t₀ * rbar * Real.exp (W ^ 2 * (v + γ) * (PWp W).card * t₀) := by
  set Y := truncSeq v γ X t₀
  have key := prod_gronwall_a hv hγ (W := W) Y (fun t κ => if t < t₀ then r t κ else 0) hr0
    (fun t => by
      cases t with
      | zero => exact hX0 0
      | succ t =>
        by_cases ht : t < t₀
        · simp only [Y, truncSeq, ht, ↓reduceIte]; exact hX0 _
        · simp only [Y, truncSeq, ht, ↓reduceIte])
    (fun t κ hκ => by
      have hκ0 : κ ≠ 0 := (mem_PWp.mp hκ).1
      by_cases ht : t < t₀
      · have hYt : Y t = X t := truncSeq_eq v γ X t₀ t ht.le
        simp only [Y, truncSeq, ht, ↓reduceIte]
        rw [show truncSeq v γ X t₀ t = X t from hYt]
        exact hX t κ hκ
      · simp only [Y, truncSeq, ht, hκ0, ↓reduceIte, add_zero])
    (fun t κ hκ => by
      by_cases ht : t < t₀
      · simp only [ht, ↓reduceIte]; exact hr t ht κ hκ
      · simp only [ht, ↓reduceIte, abs_zero]; exact hr0)
    (fun κ hκ => hinit κ hκ) t₀
  intro κ hκ
  have := key κ hκ
  rwa [show Y t₀ = X t₀ from truncSeq_eq v γ X t₀ t₀ le_rfl] at this

/-! ## The bridge, case (b): uniform in time for `θ ≥ θ₀` -/

/-- the combined Euler-defect constant -/
def bridgeK (W : ℕ) (M : ℝ) : ℝ := eulErrC W M + odeErrC W M

theorem bridgeK_nonneg (W : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ bridgeK W M := by
  unfold bridgeK eulErrC odeErrC; positivity

/-- the defect of the difference recursion is `≤ (v+γ)² bridgeK W M` when `M` bounds both `eul v γ t W` and
`m_W` on `[t, t+1]` -/
theorem abs_defect_le {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (hvγ : v + γ ≤ 1)
    {t : ℕ} {M : ℝ} (hM1 : 1 ≤ M) (hMe : eul v γ t W ≤ M)
    (hMo : ∀ s ∈ Icc (t : ℝ) (t + 1), hierSol v γ W s ≤ M) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |eulErr v γ t κ - odeErr v γ t κ| ≤ (v + γ) ^ 2 * bridgeK W M := by
  have h1 := abs_eulErr_le hv hγ hW hvγ hMe hκ
  have h2 := abs_odeErr_le hv hγ (Nat.cast_nonneg t) hM1 hMo hκ
  unfold bridgeK
  calc _ ≤ |eulErr v γ t κ| + |odeErr v γ t κ| := abs_sub _ _
    _ ≤ _ := by linarith

/-- the constant of case (b) -/
def bridgeCb (W : ℕ) (θ₀ : ℝ) : ℝ :=
  bridgeK W (statSup (1 + 1 / θ₀) W) * ((1 + 2 / θ₀) / 2) *
    (1 + W ^ 2 * (PWp W).card * ((1 + 2 / θ₀) / 2)) ^ ((W + 1) * W)

theorem rk_le {W : ℕ} {κ : Multiset ℕ} (hκ : κ ∈ PW W) : rk W κ ≤ (W + 1) * W := by
  unfold rk
  have := (mem_PW.mp hκ).2
  have : (W + 1) * κ.sum ≤ (W + 1) * W := Nat.mul_le_mul_left _ this
  omega

/-- **Bridge, case (b)** (`θ₀ v ≤ 2γ`, `γ > 0`, `γW ≤ 1`, `v + γ ≤ 1`): uniformly in `t ∈ ℕ`,
`|π_κ(eul v γ t) − π_κ(m(t))| ≤ C(W, θ₀) (v+γ)` for every `κ ∈ PW W`. -/
theorem bridge_b {v γ θ₀ : ℝ} (hv : 0 ≤ v) (hγ : 0 < γ) (hθ : 0 < θ₀) (hvθ : θ₀ * v ≤ 2 * γ) {W : ℕ}
    (hW : γ * W ≤ 1) (hvγ : v + γ ≤ 1) (t : ℕ) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |prodMom (eul v γ t) κ - prodMom (fun j => hierSol v γ j t) κ| ≤ bridgeCb W θ₀ * (v + γ) := by
  set M := statSup (1 + 1 / θ₀) W with hMdef
  have hρ1 : 1 ≤ 1 + 1 / θ₀ := by have : 0 < 1 / θ₀ := by positivity
                                  linarith
  have hM1 : 1 ≤ M := one_le_statSup hρ1 W
  set K := bridgeK W M with hKdef
  have hK : 0 ≤ K := bridgeK_nonneg W (by linarith)
  set c : ℝ := (1 + 2 / θ₀) / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set N' : ℝ := ((PWp W).card : ℝ) with hN'
  have hC : bridgeCb W θ₀ = K * c * (1 + W ^ 2 * N' * c) ^ ((W + 1) * W) := rfl
  have hvγ0 : 0 ≤ v + γ := by linarith
  by_cases h0 : κ = 0
  · subst h0
    simp only [prodMom_zero, sub_self, abs_zero, hC]
    positivity
  have hκ' : κ ∈ PWp W := mem_PWp.mpr ⟨h0, hκ⟩
  have hr := fun t κ (hκ : κ ∈ PWp W) => abs_defect_le hv hγ.le hW hvγ (t := t) hM1
    (eul_le_stat hv hγ.le hθ hvθ hW t W le_rfl)
    (fun s hs => (isHier_hierSol v γ).le_stat hv hγ.le hθ hvθ W s ((Nat.cast_nonneg t).trans hs.1))
    (PWp_subset W hκ)
  have key := prod_gronwall_b hv hγ hW (Xd v γ) (fun t κ => eulErr v γ t κ - odeErr v γ t κ)
    (by positivity) (Xd_empty v γ) (fun t κ _ => Xd_step v γ t κ) hr (fun κ _ => Xd_init v γ κ) t κ hκ'
  change |Xd v γ t κ| ≤ _
  refine key.trans ?_
  -- arithmetic: `(v+γ)/(2γ) ≤ c`
  set q : ℝ := (v + γ) / (2 * γ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqc : q ≤ c := by
    rw [hq, hc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : v ≤ 2 * γ / θ₀ := by rw [le_div_iff₀ hθ]; linarith
    have e : (1 + 2 / θ₀) * (2 * γ) = 2 * (γ + 2 * γ / θ₀) := by ring
    rw [e]; linarith
  have e1 : (v + γ) ^ 2 * K / (2 * γ) = (v + γ) * K * q := by rw [hq]; field_simp
  have e2 : 1 + W ^ 2 * (v + γ) * N' / (2 * γ) = 1 + W ^ 2 * N' * q := by rw [hq]; ring
  rw [← hN', e1, e2, hC]
  have hb1 : 1 ≤ 1 + (W : ℝ) ^ 2 * N' * c := by
    have : 0 ≤ (W : ℝ) ^ 2 * N' * c := by positivity
    linarith
  have hpow : (1 + W ^ 2 * N' * q) ^ rk W κ ≤ (1 + W ^ 2 * N' * c) ^ ((W + 1) * W) :=
    (pow_le_pow_left₀ (by positivity) (by gcongr) _).trans (pow_le_pow_right₀ hb1 (rk_le hκ))
  calc (v + γ) * K * q * (1 + W ^ 2 * N' * q) ^ rk W κ
      ≤ (v + γ) * K * c * (1 + W ^ 2 * N' * c) ^ ((W + 1) * W) := by gcongr
    _ = K * c * (1 + W ^ 2 * N' * c) ^ ((W + 1) * W) * (v + γ) := by ring

/-! ## The bridge, case (a): bounded `(v+γ) t` -/

/-- the constant of case (a) -/
def bridgeCa (W : ℕ) (T : ℝ) : ℝ :=
  bridgeK W (4 ^ (W - 1) * Real.exp (W * T)) * T * Real.exp (W ^ 2 * (PWp W).card * T)

/-- **Bridge, case (a)** (`v, γ ≥ 0`, `γW ≤ 1`, `v + γ ≤ 1`): if `(v+γ) t ≤ T`, then
`|π_κ(eul v γ t) − π_κ(m(t))| ≤ C(W, T) (v+γ)` for every `κ ∈ PW W`. -/
theorem bridge_a {v γ T : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (hvγ : v + γ ≤ 1)
    {t : ℕ} (hT : (v + γ) * t ≤ T) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |prodMom (eul v γ t) κ - prodMom (fun j => hierSol v γ j t) κ| ≤ bridgeCa W T * (v + γ) := by
  have hvγ0 : 0 ≤ v + γ := by linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hT0 : 0 ≤ T := (mul_nonneg hvγ0 ht0).trans hT
  set M : ℝ := 4 ^ (W - 1) * Real.exp (W * T) with hMdef
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_exp (by positivity))
  set K := bridgeK W M with hKdef
  have hK : 0 ≤ K := bridgeK_nonneg W (by linarith)
  set N' : ℝ := ((PWp W).card : ℝ) with hN'
  have hC : bridgeCa W T = K * T * Real.exp (W ^ 2 * N' * T) := rfl
  by_cases h0 : κ = 0
  · subst h0
    simp only [prodMom_zero, sub_self, abs_zero, hC]
    positivity
  have hκ' : κ ∈ PWp W := mem_PWp.mpr ⟨h0, hκ⟩
  have hvt : v * t ≤ T := by nlinarith
  have hr : ∀ t' < t, ∀ κ ∈ PWp W, |eulErr v γ t' κ - odeErr v γ t' κ| ≤ (v + γ) ^ 2 * K := by
    intro t' ht' κ hκ
    have ht'R : (t' : ℝ) + 1 ≤ t := by exact_mod_cast ht'
    refine abs_defect_le hv hγ hW hvγ hM1 ?_ (fun s hs => ?_) (PWp_subset W hκ)
    · refine eul_le_noiseless_exp hv hγ hW ?_ le_rfl
      have : v * t' ≤ v * t := mul_le_mul_of_nonneg_left (by linarith) hv
      linarith
    · have hs0 : 0 ≤ s := (Nat.cast_nonneg t').trans hs.1
      refine (isHier_hierSol v γ).le_four_exp hv hγ hs0 ?_ W
      have : v * s ≤ v * t := mul_le_mul_of_nonneg_left (by linarith [hs.2]) hv
      linarith
  have key := prod_gronwall_a_fin hv hγ (W := W) (Xd v γ) (fun t κ => eulErr v γ t κ - odeErr v γ t κ)
    (by positivity) (Xd_empty v γ) (fun t κ _ => Xd_step v γ t κ) hr (fun κ _ => Xd_init v γ κ) κ hκ'
  change |Xd v γ t κ| ≤ _
  refine key.trans ?_
  rw [← hN', hC]
  have he : Real.exp (W ^ 2 * (v + γ) * N' * t) ≤ Real.exp (W ^ 2 * N' * T) := by
    refine Real.exp_le_exp.mpr ?_
    have e : (W : ℝ) ^ 2 * (v + γ) * N' * t = W ^ 2 * N' * ((v + γ) * t) := by ring
    rw [e]; gcongr
  calc t * ((v + γ) ^ 2 * K) * Real.exp (W ^ 2 * (v + γ) * N' * t)
      = (v + γ) * K * ((v + γ) * t) * Real.exp (W ^ 2 * (v + γ) * N' * t) := by ring
    _ ≤ (v + γ) * K * T * Real.exp (W ^ 2 * N' * T) := by gcongr
    _ = K * T * Real.exp (W ^ 2 * N' * T) * (v + γ) := by ring

/-! ## Single moments and arbitrary families of solutions -/

theorem singleton_mem_PW {k : ℕ} (hk : 2 ≤ k) : ({k} : Multiset ℕ) ∈ PW k :=
  mem_PW.mpr ⟨fun x hx => by rw [Multiset.mem_singleton.mp hx]; exact hk, by simp⟩

theorem prodMom_singleton (m : ℕ → ℝ) (k : ℕ) : prodMom m {k} = m k := by simp [prodMom]

/-- for a family `m τ l` of solutions (as in `TheoremA_b`), `π_κ(m(v t, γ t)) = π_κ(hierSol v γ · t)` -/
theorem prodMom_family_eq {m : ℝ → ℝ → ℕ → ℝ → ℝ} (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l))
    {v γ : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) (t : ℕ) (κ : Multiset ℕ) :
    prodMom (fun j => m (v * t) (γ * t) j 1) κ = prodMom (fun j => hierSol v γ j t) κ := by
  congr 1
  exact funext fun j => hier_family_eq hmf hv hγ (Nat.cast_nonneg t) j

/-- **Bridge (b), single moments**: `sup_t |eul v γ t k − m_k(t)| ≤ C(k, θ₀)(v+γ)` -/
theorem bridge_b_moment {v γ θ₀ : ℝ} (hv : 0 ≤ v) (hγ : 0 < γ) (hθ : 0 < θ₀) (hvθ : θ₀ * v ≤ 2 * γ) {k : ℕ}
    (hk : 2 ≤ k) (hW : γ * k ≤ 1) (hvγ : v + γ ≤ 1) (t : ℕ) :
    |eul v γ t k - hierSol v γ k t| ≤ bridgeCb k θ₀ * (v + γ) := by
  have := bridge_b hv hγ hθ hvθ hW hvγ t (singleton_mem_PW hk)
  rwa [prodMom_singleton, prodMom_singleton] at this

/-- **Bridge (a), single moments**: `|eul v γ t k − m_k(t)| ≤ C(k, T)(v+γ)` when `(v+γ) t ≤ T` -/
theorem bridge_a_moment {v γ T : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {k : ℕ} (hk : 2 ≤ k) (hW : γ * k ≤ 1)
    (hvγ : v + γ ≤ 1) {t : ℕ} (hT : (v + γ) * t ≤ T) :
    |eul v γ t k - hierSol v γ k t| ≤ bridgeCa k T * (v + γ) := by
  have := bridge_a hv hγ hW hvγ hT (singleton_mem_PW hk)
  rwa [prodMom_singleton, prodMom_singleton] at this

/-- **Bridge (b)** for an arbitrary family of solutions, product moments:
`sup_t |π_κ(eul v γ t) − π_κ(m(v t, γ t))| ≤ C(W, θ₀)(v+γ)` (`m(τ, λ) = m τ λ · 1`) -/
theorem bridge_b_family {m : ℝ → ℝ → ℕ → ℝ → ℝ} (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l))
    {v γ θ₀ : ℝ} (hv : 0 ≤ v) (hγ : 0 < γ) (hθ : 0 < θ₀) (hvθ : θ₀ * v ≤ 2 * γ) {W : ℕ}
    (hW : γ * W ≤ 1) (hvγ : v + γ ≤ 1) (t : ℕ) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |prodMom (eul v γ t) κ - prodMom (fun j => m (v * t) (γ * t) j 1) κ| ≤ bridgeCb W θ₀ * (v + γ) := by
  rw [prodMom_family_eq hmf hv hγ.le]; exact bridge_b hv hγ hθ hvθ hW hvγ t hκ

/-- **Bridge (a)** for an arbitrary family of solutions, product moments -/
theorem bridge_a_family {m : ℝ → ℝ → ℕ → ℝ → ℝ} (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l))
    {v γ T : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {W : ℕ} (hW : γ * W ≤ 1) (hvγ : v + γ ≤ 1)
    {t : ℕ} (hT : (v + γ) * t ≤ T) {κ : Multiset ℕ} (hκ : κ ∈ PW W) :
    |prodMom (eul v γ t) κ - prodMom (fun j => m (v * t) (γ * t) j 1) κ| ≤ bridgeCa W T * (v + γ) := by
  rw [prodMom_family_eq hmf hv hγ]; exact bridge_a hv hγ hW hvγ hT hκ

/-- **Bridge (b)**, single moments of an arbitrary family: `sup_t |eul v γ t k − m_k(v t, γ t)| ≤ C(k, θ₀)(v+γ)` -/
theorem bridge_b_family_moment {m : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) {v γ θ₀ : ℝ} (hv : 0 ≤ v) (hγ : 0 < γ) (hθ : 0 < θ₀)
    (hvθ : θ₀ * v ≤ 2 * γ) {k : ℕ} (hk : 2 ≤ k) (hW : γ * k ≤ 1) (hvγ : v + γ ≤ 1) (t : ℕ) :
    |eul v γ t k - m (v * t) (γ * t) k 1| ≤ bridgeCb k θ₀ * (v + γ) := by
  rw [hier_family_eq hmf hv hγ.le (Nat.cast_nonneg t)]; exact bridge_b_moment hv hγ hθ hvθ hk hW hvγ t

/-- **Bridge (a)**, single moments of an arbitrary family -/
theorem bridge_a_family_moment {m : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hmf : ∀ τ l, 0 ≤ τ → 0 ≤ l → IsHier τ l (m τ l)) {v γ T : ℝ} (hv : 0 ≤ v) (hγ : 0 ≤ γ) {k : ℕ}
    (hk : 2 ≤ k) (hW : γ * k ≤ 1) (hvγ : v + γ ≤ 1) {t : ℕ} (hT : (v + γ) * t ≤ T) :
    |eul v γ t k - m (v * t) (γ * t) k 1| ≤ bridgeCa k T * (v + γ) := by
  rw [hier_family_eq hmf hv hγ (Nat.cast_nonneg t)]; exact bridge_a_moment hv hγ hk hW hvγ hT

end NoisyA

#print axioms NoisyA.hasDerivAt_Q
#print axioms NoisyA.abs_odeErr_le
#print axioms NoisyA.prod_gronwall_a_fin
#print axioms NoisyA.bridge_b
#print axioms NoisyA.bridge_a
#print axioms NoisyA.bridge_b_family
#print axioms NoisyA.bridge_a_family
#print axioms NoisyA.bridge_b_family_moment
#print axioms NoisyA.bridge_a_family_moment
