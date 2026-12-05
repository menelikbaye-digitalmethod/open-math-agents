import OMAStatements.S_oeis_a228574

-- Reduction oeis-a228574.R1 of A228574: Determinant of the 2n X 2n prime-sum (1 mod 4) matrix
-- Credit: @prathameshnium
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a228574: the odd-index zeros, and the nonvanishing of the even-index terms

`main` is the conjunction of Sun's two claims. They are independent, so each is its own step.

* `H1`: a(2n-1) = 0 for every n > 0. Write m = 2(2n-1) for the matrix size. An entry is nonzero
  only when i + j is odd and i + j = 1 (mod 4), so the n rows with i = 1 (mod 4) are supported
  on the n - 1 columns with j = 0 (mod 4). Those rows are linearly dependent and the
  determinant vanishes.
* `H2`: a(2n) is nonzero for every n > 9. This is the open part.
-/

namespace OMA.R_oeis_a228574_R1

/-- The odd-index terms vanish. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → OMA.S_oeis_a228574.a (2 * n - 1) = 0

/-- The even-index terms are nonzero beyond n = 9. -/
def H2 : Prop := ∀ n : ℕ, 9 < n → OMA.S_oeis_a228574.a (2 * n) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228574.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a228574_R1
