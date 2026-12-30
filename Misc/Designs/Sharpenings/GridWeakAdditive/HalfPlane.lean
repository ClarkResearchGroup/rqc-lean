import Misc.Designs.Sharpenings.TorusWeakRel.Values

/-!
# The set process on a half plane: definitions

* `lineStep`, `halfStep`: the layers on a line and on a half line. `cutBlock p` is the pair of layers across the side of the
  half plane `x ≥ 0`, `freeBlock p` the pair of layers along the side.
* `row`, `col`: the lines of a set in the plane. `rowPairs p`: the number of pairs of rows that meet it.
* `tot`, `emp`, `edg`: the weight of all sets, of the empty set and of the subsets of `{0}`, for a set on a line.
-/

open Finset

noncomputable section

namespace StrongDesign.GridAdditive.Side

open TorusWeak (run hop run_nonneg run_mono run_one_le)

/-! ## The half plane -/

/-- The partner of `x` in the layer of parity `p` on the line. -/
def lineStep (p : Fin 2) (x : ℤ) : ℤ := if x % 2 = (p.1 : ℤ) then x + 1 else x - 1

/-- The same on the half line `x ≥ 0`: in the layer of parity `1` the site `0` has no partner. The sites `x < 0` form a second
half line. -/
def halfStep (p : Fin 2) (x : ℤ) : ℤ := if p = 1 ∧ (x = 0 ∨ x = -1) then x else lineStep p x

/-- The two layers across the side, on one line. -/
def cutL (p : Fin 2) : List (ℤ → ℤ) := [halfStep p, halfStep (p + 1)]

/-- The two layers along the side, on one line. -/
def freeL (p : Fin 2) : List (ℤ → ℤ) := [lineStep p, lineStep (p + 1)]

/-- A layer across the side of the half plane `x ≥ 0`, sites `(x, y)`. -/
def cutP (p : Fin 2) (z : ℤ × ℤ) : ℤ × ℤ := (halfStep p z.1, z.2)

/-- A layer along the side. -/
def freeP (p : Fin 2) (z : ℤ × ℤ) : ℤ × ℤ := (z.1, lineStep p z.2)

/-- The block of the direction across the side. -/
def cutBlock (p : Fin 2) : List (ℤ × ℤ → ℤ × ℤ) := [cutP p, cutP (p + 1)]

/-- The block of the direction along the side. -/
def freeBlock (p : Fin 2) : List (ℤ × ℤ → ℤ × ℤ) := [freeP p, freeP (p + 1)]

/-- The sites of `A` on the line `y`. -/
def row (A : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℤ := (A.filter fun z => z.2 = y).image Prod.fst

/-- The sites of `A` on the line `x`. -/
def col (A : Finset (ℤ × ℤ)) (x : ℤ) : Finset ℤ := (A.filter fun z => z.1 = x).image Prod.snd

/-- The number of pairs of rows, paired by the second layer of `freeBlock p`, that meet `A`. -/
def rowPairs (p : Fin 2) (A : Finset (ℤ × ℤ)) : ℕ := (A.image fun z => min z.2 (lineStep (p + 1) z.2)).card

/-- The total weight of a set on a line. -/
def tot (c : ℝ) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : ℝ := run c ps (fun _ => 1) s

/-- The weight of the empty set. -/
def emp (c : ℝ) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : ℝ := run c ps (fun B => if B = ∅ then 1 else 0) s

/-- The weight of the subsets of `{0}`. -/
def edg (c : ℝ) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : ℝ := run c ps (fun B => if B ⊆ {0} then 1 else 0) s


/-! ## First properties -/

theorem lineStep_lineStep (p : Fin 2) (x : ℤ) : lineStep p (lineStep p x) = x := by
  have h := p.2
  unfold lineStep
  split_ifs <;> omega

theorem lineStep_ne (p : Fin 2) (x : ℤ) : lineStep p x ≠ x := by
  unfold lineStep
  split_ifs <;> omega

theorem halfStep_halfStep (p : Fin 2) (x : ℤ) : halfStep p (halfStep p x) = x := by
  fin_cases p <;> simp only [halfStep, lineStep] <;> split_ifs <;> simp_all <;> omega

theorem halfStep_nonneg (p : Fin 2) {x : ℤ} (hx : 0 ≤ x) : 0 ≤ halfStep p x := by
  fin_cases p <;> simp only [halfStep, lineStep] <;> split_ifs <;> simp_all <;> omega

theorem emp_nonneg {c : ℝ} (hc : 0 ≤ c) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : 0 ≤ emp c ps s :=
  run_nonneg hc ps (fun B => by split_ifs <;> norm_num) s

theorem edg_nonneg {c : ℝ} (hc : 0 ≤ c) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : 0 ≤ edg c ps s :=
  run_nonneg hc ps (fun B => by split_ifs <;> norm_num) s

theorem emp_le_tot {c : ℝ} (hc : 0 ≤ c) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : emp c ps s ≤ tot c ps s :=
  run_mono hc ps (fun B => by split_ifs <;> norm_num) s

theorem tot_le_one {c : ℝ} (hc : 0 ≤ c) (h2 : 2 * c ≤ 1) (ps : List (ℤ → ℤ)) (s : Finset ℤ) : tot c ps s ≤ 1 :=
  run_one_le hc h2 ps s

theorem mem_row {A : Finset (ℤ × ℤ)} {x y : ℤ} : x ∈ row A y ↔ (x, y) ∈ A := by
  simp [row]

theorem mem_col {A : Finset (ℤ × ℤ)} {x y : ℤ} : y ∈ col A x ↔ (x, y) ∈ A := by
  simp [col]

theorem hop_two : hop 2 = 2 / 5 := by
  unfold hop
  norm_num

end StrongDesign.GridAdditive.Side

end
