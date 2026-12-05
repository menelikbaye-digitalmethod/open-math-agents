import OMAStatements.S_oeis_a111151

-- Reduction oeis-a111151.R1 of A111151: Numbers not of the form a^2 + b^3 + c^4 + d^5 for a,b,c,d >= 0.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Separate the finite verification from the open tail. H1 says that up to 300000 the numbers that are
not of the form `a^2 + b^3 + c^4 + d^5` are exactly the 22 listed values; it is a finite computation.
H2 says that every number above 300000 is of this form. That is the open part: the reciprocal sum
1/2 + 1/3 + 1/4 + 1/5 is too small for the circle method to handle all large numbers. All 22 listed
values are below 26472, so the two parts give the full equality of sets.
-/

namespace OMA.R_oeis_a111151_R1

/-- Finite part: up to 300000 the non-represented numbers are exactly the 22 listed values. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300000 →
    ((¬ ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n) ↔
      n ∈ ({15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287, 2127, 5135,
        6811, 7499, 9191, 26471} : Set ℕ))

/-- Tail: every number above 300000 is of the form `a^2 + b^3 + c^4 + d^5`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300000 < n → ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111151.main := by
  intro h1 h2
  ext n
  by_cases hn : n ≤ 300000
  · exact h1 n hn
  · have hr := h2 n (by omega)
    constructor
    · intro h
      exact (h hr).elim
    · intro h
      exfalso
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega

end OMA.R_oeis_a111151_R1
