import FormalConjectures.OEIS.«229969»

-- Reduction OeisA229969.conjecture_5b.R2 of Ways to write $n = x + y + z$ with six linear and quadratic forms prime — conjecture 5b
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA229969_conjecture_5b_R2

/-- The finite range up to 5004. The merged R1 proved the same statement for `n ≤ 1002` by a
kernel-checked witness table; this reduction moves the cut to 5004, which is also proved by a
kernel-checked witness table in the step `OeisA229969.conjecture_5b.R2.H1` (witnesses chosen to
minimise the largest number tested; budget 1244, largest number tested 1545701). The only exception
in the range is `n = 16`. -/
def H1 : Prop :=
  ∀ n : ℕ, n > 2 → n ≠ 16 → n ≤ 5004 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, n > 2 → n ≠ 16 → 5004 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_5b := by
  intro h1 h2 n hn hne
  by_cases h : n ≤ 5004
  · exact h1 n hn hne h
  · exact h2 n hn hne (by omega)

end OMA.R_OeisA229969_conjecture_5b_R2
