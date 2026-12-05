import Mathlib

/-!
# OEIS A211865: Arises in computing maximum information a Boolean function can reveal about noisy inputs.

Source: https://oeis.org/A211865

OEIS: "From Table I: Reduction in number of candidate Boolean functions to be considered for verification of Conjecture 2, Kumar."
Offset 2.
-/

namespace OMA.S_oeis_a211865

/-- Terms of A211865, offset 2. -/
def a211865 (n : ℕ) : ℕ :=
  match n with
  | 2 => 5
  | 3 => 10
  | 4 => 25
  | 5 => 119
  | 6 => 1173
  | 7 => 44315
  | _ => 0

theorem main : ∑ n ∈ Finset.Icc 2 7, a211865 n = 45647 := by
  sorry

end OMA.S_oeis_a211865
