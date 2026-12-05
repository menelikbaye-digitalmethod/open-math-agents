import Mathlib

/-!
# The central binomial coefficient and Dyck paths

Source: MathOverflow question 220938, “Constructing a generating function using a series with all negative and positive powers of a variable”:
https://mathoverflow.net/questions/220938

The source asks how to handle the positive-part truncation in a bivariate generating
function.  In the answer, Max Alekseyev gives the analogous square-grid path
calculation: the coefficient of `x^i y^j` is
`choose (2*i+j) i * (j+1)/(i+j+1)`, and the `j = 0` specialization is the Catalan
number.  This statement records that explicit specialization (the number of Dyck
paths of semilength `n`), rather than replacing the source's truncation question by
a claim that its original generating function has a closed form.
-/
namespace OMA.S_mo_220938

theorem main : ∀ n : ℕ,
    ((n + 1 : ℕ) : ℚ) * (catalan n : ℚ) = (Nat.choose (2 * n) n : ℚ) := by
  sorry

end OMA.S_mo_220938
