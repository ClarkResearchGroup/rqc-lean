import Mathlib
import BrauerLevels.Config.Statement
import BrauerLevels.Config.Operator
import BrauerLevels.Levels.Basic

/-!
# The configuration tower: Corollary adj and Lemma Padm (note §2)

Proofs for `BrauerLevels/Config/Statement.lean`; line numbers refer to `BrauerLevels/note/main.tex`.
The facts come from `Config/Operator.lean`; this file transports them to `configTower q hq`, whose
maps agree with `Lc`, `Rc`, `iotac`, `Trc`, `Pc` of `Operator.lean` by `rfl` (up to proof
irrelevance).

Main results:

* `configObligationsHold : ConfigObligationsHold`; `configObligations q`.
* Corollary adj (L159–169): `configA2 : ConfigA2`, `configTrEq : ConfigTrEq` (`Tr = ι†` is the
  restriction of `Tr`), `configTrPtrace : ConfigTrPtrace` (explicit partial trace), `configInnerIota : ConfigInnerIota`,
  `configIotaInjective : ConfigIotaInjective`.
* Lemma Padm (L181–191): `configPadm : ConfigPadm`.
* Bridges: `coe_configTower_L`, `_R`, `_ι`, `_Tr`, `_iotaPow`, `coe_configP`.
-/

open Equiv BrickworkGap

noncomputable section

namespace BrauerLevels

variable {N : ℕ}

/-- The obligations of `configTower` hold (from `Config/Operator.lean`). -/
theorem configObligations (q : Fin N → ℕ) : ConfigObligations q where
  L_mem _ g _ hv := L_mem_permSpan g hv
  R_mem _ h _ hv := R_mem_permSpan h hv
  iota_mem _ _ hv := iota_mem_permSpan hv
  inner_L _ g := inner_L g
  inner_R _ h := inner_R h
  iota_L _ := iota_L
  iota_R _ := iota_R

theorem configObligationsHold : ConfigObligationsHold := fun _ q => configObligations q

variable {q : Fin N → ℕ} (hq : ConfigObligations q)

@[simp] theorem coe_configTower_L (t : ℕ) (g : Perm (Fin t)) (v : permSpan q t) :
    (permSpan q t).subtype ((configTower q hq).L t g v) = L g (v : Hilb q t) := rfl

@[simp] theorem coe_configTower_R (t : ℕ) (h : Perm (Fin t)) (v : permSpan q t) :
    (permSpan q t).subtype ((configTower q hq).R t h v) = R h (v : Hilb q t) := rfl

@[simp] theorem coe_configTower_ι (t : ℕ) (v : permSpan q t) :
    (permSpan q (t + 1)).subtype ((configTower q hq).ι t v) = iota (v : Hilb q t) := rfl

theorem configTower_L_eq (t : ℕ) (g : Perm (Fin t)) : (configTower q hq).L t g = Lc g := rfl

theorem configTower_R_eq (t : ℕ) (h : Perm (Fin t)) : (configTower q hq).R t h = Rc h := rfl

theorem configTower_ι_eq (t : ℕ) : (configTower q hq).ι t = iotac := rfl

theorem configTower_Tr_eq (t : ℕ) : (configTower q hq).Tr t = Trc :=
  adjoint_iotac

@[simp] theorem coe_configTower_Tr (t : ℕ) (w : permSpan q (t + 1)) :
    (permSpan q t).subtype ((configTower q hq).Tr t w) = Tr (w : Hilb q (t + 1)) := by
  rw [configTower_Tr_eq]; rfl

@[simp] theorem coe_configP (t : ℕ) (π : Setoid (Fin N)) (v : permSpan q t) :
    ((configP q t π v : permSpan q t) : Hilb q t) = P q t π v := rfl

theorem configP_eq (t : ℕ) (π : Setoid (Fin N)) : configP q t π = Pc π := rfl

theorem configTower_iotaPow_eq (s k : ℕ) : (configTower q hq).iotaPow s k = iotaPowc k := by
  induction k with
  | zero => rfl
  | succ k ih => show (configTower q hq).ι (s + k) ∘ₗ _ = iotac ∘ₗ _; rw [ih]; rfl

@[simp] theorem coe_configTower_iotaPow (s k : ℕ) (v : permSpan q s) :
    (permSpan q (s + k)).subtype ((configTower q hq).iotaPow s k v) = iotaPow k (v : Hilb q s) := by
  rw [configTower_iotaPow_eq]; exact coe_iotaPowc k v

/-! ### Corollary adj -/

/-- **Corollary adj**, (A2) (L166). -/
theorem configA2 : ConfigA2 (N := N) := fun q hq s k π hπ => by
  rw [configTower_iotaPow_eq]
  exact Lc_Rc_iotaPowc π hπ

/-- **Corollary adj** (L164): `Tr = ι†` is the restriction of the partial trace. -/
theorem configTrEq : ConfigTrEq (N := N) := fun _ hq t w => coe_configTower_Tr hq t w

/-- **Corollary adj** (L164, L168): `Tr` is the partial trace over the last replica. -/
theorem configTrPtrace : ConfigTrPtrace (N := N) := fun _ hq t w y => by
  rw [coe_configTower_Tr, Tr_eq_ptrace, ptrace_apply]
  rfl

/-- **Corollary adj** (L165): `⟨ι u, ι u'⟩ = (∏ₓ qₓ) ⟨u, u'⟩`. -/
theorem configInnerIota : ConfigInnerIota (N := N) := fun q hq t u u' => by
  change inner ℂ (iotac (q := q) u) (iotac u') = _
  rw [Submodule.coe_inner, Submodule.coe_inner]
  exact inner_iota_iota (u : Hilb q t) u'

/-- **Corollary adj** (L165): `ι` is injective when every `qₓ ≥ 1`. -/
theorem configIotaInjective : ConfigIotaInjective (N := N) := fun q _ hpos t _ _ h =>
  Subtype.ext (iota_injective hpos (congrArg (permSpan q (t + 1)).subtype h))

/-! ### Lemma Padm -/

/-- **Lemma Padm** (L181–191): each `t ↦ P_π` is admissible for the configuration tower. -/
theorem configPadm : ConfigPadm (N := N) := fun q hq π =>
  { comm_L := fun _ g => Pc_comp_Lc g
    comm_R := fun _ h => Pc_comp_Rc h
    comm_ι := fun _ => Pc_comp_iotac
    comm_Tr := fun t => by
      rw [configTower_Tr_eq]
      exact Trc_comp_Pc }

end BrauerLevels
