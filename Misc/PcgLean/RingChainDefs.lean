import Misc.PcgLean.CondKL

/-!
# Chain-rule quantities along the ring (`pcg_conjA_proof` §4), natural-number indexed

For a law `μ` on `Cfg k` (ring opened at site 0):
* `cc q μ j = E_μ D(μ(d_j | x_{<j}) ‖ β)`, `d_j = x_j ⊕ x_{j+1}` (used for `j ≤ 2k-2`)
* `ee q μ j = E_μ D(μ(x_j | x_{<j}) ‖ x_*)`
* `bb q μ i = E_μ D(μ(x_{2i} | x_{<2i}, d_{2i}) ‖ K(d_{2i}))`
* `aa q μ i = E_μ D(μ(W_i | W_{<i}) ‖ β)` (computed on the law of `W`)
These are internal to the proof of Prop 4.2; they do not appear in its statement.
-/

open Real

noncomputable section

namespace PCG

variable {k : ℕ}

/-- Site value `x_j` (`false` outside the ring, never used there). -/
def xAt (x : Cfg k) (j : ℕ) : Bool := if h : j < 2 * k then x ⟨j, h⟩ else false

/-- `d_j = x_j ⊕ x_{j+1}` (used only for `j + 1 < 2k`). -/
def dAt (x : Cfg k) (j : ℕ) : Bool := xor (xAt x j) (xAt x (j + 1))

/-- Prefix `x_{<j}`. -/
def preN (x : Cfg k) (j : ℕ) : Fin j → Bool := fun i => xAt x i.val

/-- Wall value `w_i` of a wall configuration. -/
def wAt (w : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then w ⟨i, h⟩ else false

/-- Wall prefix `w_{<i}`. -/
def preW (w : Fin k → Bool) (i : ℕ) : Fin i → Bool := fun m => wAt w m.val

def cc (q : ℝ) (μ : Cfg k → ℝ) (j : ℕ) : ℝ :=
  condKL μ (fun x => dAt x j) (fun x => preN x j) (fun _ => beta q)

def ee (q : ℝ) (μ : Cfg k → ℝ) (j : ℕ) : ℝ :=
  condKL μ (fun x => xAt x j) (fun x => preN x j) (fun _ => xs q)

def bb (q : ℝ) (μ : Cfg k → ℝ) (i : ℕ) : ℝ :=
  condKL μ (fun x => xAt x (2 * i)) (fun x => (preN x (2 * i), dAt x (2 * i)))
    (fun pd => Kp q pd.2)

def aa (q : ℝ) (μ : Cfg k → ℝ) (i : ℕ) : ℝ :=
  condKL (push wallW μ) (fun w => wAt w i) (fun w => preW w i) (fun _ => beta q)

end PCG
