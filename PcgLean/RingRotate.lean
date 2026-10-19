import PcgLean.CondKL
import PcgLean.RingSetup
open Real
noncomputable section
namespace PCG

/-- `(s+1) mod n` on `Fin n`. -/
def succMod (n : ℕ) (s : Fin n) : Fin n := ⟨(s.val + 1) % n, Nat.mod_lt _ (by have := s.isLt; omega)⟩

lemma succMod_val (n : ℕ) (s : Fin n) :
    (succMod n s).val = if s.val + 1 < n then s.val + 1 else 0 := by
  unfold succMod
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : s.val + 1 = n := by have := s.isLt; omega
    simp only [this, Nat.mod_self]

lemma succMod_inj (n : ℕ) : Function.Injective (succMod n) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [succMod_val, succMod_val] at h'
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  split_ifs at h' <;> omega

/-- Cyclic shift of indices as an equivalence. -/
def succModEquiv (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (succMod n) (Finite.injective_iff_bijective.1 (succMod_inj n))

/-- Rotation of the ring: `(rot x) s = x (s+1 mod 2k)`. -/
def rot (k : ℕ) : Cfg k ≃ Cfg k :=
  Equiv.arrowCongr (succModEquiv (2 * k)).symm (Equiv.refl Bool)

/-- Cyclic shift of wall configurations: `(cyc w) i = w (i+1 mod k)`. -/
def cyc (k : ℕ) : (Fin k → Bool) ≃ (Fin k → Bool) :=
  Equiv.arrowCongr (succModEquiv k).symm (Equiv.refl Bool)

lemma rot_apply {k : ℕ} (x : Cfg k) (s : Fin (2 * k)) : rot k x s = x (succMod (2 * k) s) := rfl

lemma cyc_apply {k : ℕ} (w : Fin k → Bool) (i : Fin k) : cyc k w i = w (succMod k i) := rfl

lemma piRing_rot (q : ℝ) (k : ℕ) : piRing q k ∘ (rot k) = piRing q k := by
  funext x
  unfold piRing Function.comp
  exact Equiv.prod_comp (succModEquiv (2 * k)) (fun j => bern (xs q) (x j))

lemma rhoW_cyc (q : ℝ) (k : ℕ) : rhoW q k ∘ (cyc k) = rhoW q k := by
  funext w
  unfold rhoW Function.comp
  exact Equiv.prod_comp (succModEquiv k) (fun j => bern (beta q) (w j))

lemma wallW_rot {k : ℕ} (x : Cfg k) : wallW (rot k x) = wallW' x := by
  funext i
  have hi := i.isLt
  unfold wallW wallW'
  rw [rot_apply, rot_apply]
  have e1 : succMod (2 * k) ⟨2 * i.val, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ := by
    apply Fin.ext
    rw [succMod_val]
    dsimp only
    split_ifs <;> omega
  have e2 : succMod (2 * k) ⟨2 * i.val + 1, by omega⟩
      = ⟨(2 * i.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    rw [succMod_val]
    simp only
    rw [mod_two_succ hi]
    split_ifs <;> omega
  rw [e1, e2]

lemma wallW'_rot {k : ℕ} (x : Cfg k) : wallW' (rot k x) = cyc k (wallW x) := by
  funext i
  have hi := i.isLt
  unfold wallW' wallW
  rw [rot_apply, rot_apply, cyc_apply]
  have e1 : succMod (2 * k) ⟨2 * i.val + 1, by omega⟩
      = ⟨(2 * i.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
    apply Fin.ext
    rw [succMod_val]
    simp only
    rw [mod_two_succ hi]
    split_ifs <;> omega
  have e2 : succMod (2 * k) ⟨(2 * i.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩
      = ⟨2 * (succMod k i).val + 1, by have := (succMod k i).isLt; omega⟩ := by
    apply Fin.ext
    have hv := succMod_val k i
    rw [succMod_val]
    simp only
    rw [mod_two_succ hi]
    split_ifs at hv ⊢ <;> omega
  have e3 : (⟨(2 * i.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k))
      = ⟨2 * (succMod k i).val, by have := (succMod k i).isLt; omega⟩ := by
    apply Fin.ext
    have hv := succMod_val k i
    simp only
    rw [mod_two_succ hi]
    split_ifs at hv ⊢ <;> omega
  rw [e1, e2, e3]

theorem jsdpi_W_of_W' {q a b c : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ μ : Cfg k → ℝ, IsLaw μ →
      KL (push wallW' μ) (rhoW q k)
        ≤ a + b * KL (push wallW μ) (rhoW q k) + c * (KL μ (piRing q k) - KL (push wallW μ) (rhoW q k)))
    (μ : Cfg k → ℝ) (hμ : IsLaw μ) :
    KL (push wallW μ) (rhoW q k)
      ≤ a + b * KL (push wallW' μ) (rhoW q k) + c * (KL μ (piRing q k) - KL (push wallW' μ) (rhoW q k)) := by
  have hl : IsLaw (push (rot k) μ) := isLaw_push _ hμ
  have h0 := h _ hl
  have e1 : KL (push (rot k) μ) (piRing q k) = KL μ (piRing q k) := by
    rw [KL_push_equiv, piRing_rot]
  have e2 : push wallW (push (rot k) μ) = push wallW' μ := by
    rw [push_push]
    have : (wallW (k := k)) ∘ (rot k) = wallW' := funext fun x => wallW_rot x
    rw [this]
  have e3 : push wallW' (push (rot k) μ) = push (cyc k) (push wallW μ) := by
    rw [push_push, push_push]
    have : (wallW' (k := k)) ∘ (rot k) = (cyc k) ∘ wallW := funext fun x => wallW'_rot x
    rw [this]
  have e4 : KL (push (cyc k) (push wallW μ)) (rhoW q k) = KL (push wallW μ) (rhoW q k) := by
    rw [KL_push_equiv, rhoW_cyc]
  rw [e1, e2, e3, e4] at h0
  exact h0

end PCG
