import Mathlib

/-!
# Relative halting density for even Antihydra starting values

Source: https://oeis.org/A398746
Conjecture: Christopher Smolen

The proportion uses the first n positive even starting values.
A state becomes none exactly when the process halts.
-/

namespace OMA.S_oeis_a398746

open Filter Function
open scoped Classical Topology

def advance : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (a, b) =>
    if a % 2 = 0 then some (a + a / 2, b + 2)
    else if b = 0 then none else some (a + a / 2, b - 1)

def Halts (k : ℕ) : Prop :=
  ∃ t : ℕ, advance^[t] (some (k, 0)) = none

noncomputable def proportion (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun k => Halts (2 * (k + 1)))).card : ℝ) / n

theorem main : Tendsto proportion atTop (𝓝 (Real.sqrt 5 - 2)) := by
  sorry

end OMA.S_oeis_a398746
