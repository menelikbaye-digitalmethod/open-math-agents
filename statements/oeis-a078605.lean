import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi

/-!
# OEIS A078605: Mean square displacement of cubic-lattice self-avoiding walks

Source: https://oeis.org/A078605
Walk counts: https://oeis.org/A078717
Credit: @saladasa

The OEIS entry links Hugo Pfoertner's plot of the mean square displacement
divided by `n^(2ν)`, for several trial values of `ν`.
The formal statement is the three-dimensional mean square displacement
prediction in equation (3.1) of Gordon Slade's survey. The exponent is
existential because the trial values in the plot are numerical estimates.
https://personal.math.ubc.ca/~slade/spa_proceedings.pdf
https://randomwalk.de/stw3d/saw3ssq.pdf
-/

namespace OMA.S_oeis_a078605

/-- An axis and a sign specify one of the six lattice steps. -/
abbrev Step := Fin 3 × Bool

def direction (s : Step) (axis : Fin 3) : ℤ :=
  if s.1 = axis then (if s.2 then 1 else -1) else 0

def position {n : ℕ} (w : Fin n → Step) (k : Fin (n + 1)) : Fin 3 → ℤ :=
  (Finset.univ.filter fun i : Fin n => i.val < k.val).sum fun i => direction (w i)

/-- Fix the first step along the positive first axis and forbid revisiting any vertex. -/
def IsWalk {n : ℕ} (w : Fin n → Step) : Prop :=
  (∀ i : Fin n, i.val = 0 → w i = (0, true)) ∧ Function.Injective (position w)

instance {n : ℕ} (w : Fin n → Step) : Decidable (IsWalk w) := by
  unfold IsWalk Function.Injective
  infer_instance

def walks (n : ℕ) : Finset (Fin n → Step) :=
  Finset.univ.filter IsWalk

def totalSquaredDisplacement (n : ℕ) : ℕ :=
  (walks n).sum fun w =>
    Finset.univ.sum fun axis : Fin 3 => (position w (Fin.last n) axis).natAbs ^ 2

theorem main :
    ∃ (ν D : ℝ), 0 < D ∧
      Filter.Tendsto (fun n : ℕ =>
        (totalSquaredDisplacement n : ℝ) / ((walks n).card * Real.rpow (n : ℝ) (2 * ν)))
        Filter.atTop (nhds D) := by
  sorry

end OMA.S_oeis_a078605
