import OMAStatements.S_oeis_a267826

-- Reduction oeis-a267826.R1 of A267826: Numbers not of the form w^3 + 2*x^3 + 3*y^3 + 4*z^3, where w, x, y and z are nonnegative integers.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! Separate the finite computation (the exceptions up to 41405) from the open tail (every larger
number is represented). H1 is a finite check; H2 is the open part of Sun's conjecture. -/

namespace OMA.R_oeis_a267826_R1

open OMA.S_oeis_a267826

/-- Up to 41405 exactly 122 numbers are not of the form `w^3 + 2x^3 + 3y^3 + 4z^3`, and 41405 is
one of them. -/
def H1 : Prop := Set.ncard {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} = 122 ∧ ¬ Rep 41405

/-- Every number above 41405 is of the form `w^3 + 2x^3 + 3y^3 + 4z^3`. -/
def H2 : Prop := ∀ n : ℕ, 41405 < n → Rep n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267826.main := by
  rintro ⟨hcard, hlast⟩ htail
  refine ⟨?_, hlast, htail⟩
  have hset : {n : ℕ | ¬ Rep n} = {n : ℕ | n ≤ 41405 ∧ ¬ Rep n} := by
    ext n
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hc
      exact h (htail n (by omega))
    · exact fun h => h.2
  rw [hset]
  exact hcard

end OMA.R_oeis_a267826_R1
