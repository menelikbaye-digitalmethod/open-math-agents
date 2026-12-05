import Mathlib

/-!
# Successive ratios in a sequence defined by Pell equations

Salvador Cerdá's OEIS A277913 lists the positive nonsquares d for which
the least positive y in a solution of x² − d y² = 1 divides d. The entry
conjectures that the ratio of consecutive terms tends to one.
Here index zero represents the first OEIS term, whose index there is one.
Since only x² occurs, restricting x to natural numbers gives all possible y.

Source: https://oeis.org/A277913 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a277913

open Filter
open scoped Topology

def ordinates (d : ℕ) : Set ℕ :=
  {y | 0 < y ∧ ∃ x : ℕ, x^2 = d*y^2 + 1}

def qualifies (d : ℕ) : Prop :=
  0 < d ∧ ¬ IsSquare d ∧ ∃ y : ℕ, IsLeast (ordinates d) y ∧ y ∣ d

noncomputable def term : ℕ → ℕ := Nat.nth qualifies

theorem main : Tendsto (fun n : ℕ => (term (n+1) : ℝ) / term n) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a277913
