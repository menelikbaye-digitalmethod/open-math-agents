import Mathlib

/-!
# An exact product formula for multinomial coefficients

Source: https://mathoverflow.net/questions/386525

The product over all ordered weak compositions is a quotient of factorial
products with binomial exponents. This gives the exact value for any n and
any number of parts. With at most one part the product is one.
-/

namespace OMA.S_mo_386525

open Finset

def weakCompositions (n k : ℕ) : Finset (Fin k → ℕ) :=
  (univ : Finset (Fin k)).piAntidiag n

def multinomialProduct (n k : ℕ) : ℕ :=
  ∏ f ∈ weakCompositions n k, Nat.multinomial univ f

theorem main : ∀ n : ℕ,
    multinomialProduct n 0 = 1 ∧ multinomialProduct n 1 = 1 ∧
    ∀ k : ℕ, multinomialProduct n (k + 2) =
      n.factorial ^ ((n + k + 1).choose n) /
        ((∏ a ∈ range (n + 1), a.factorial ^ ((n - a + k).choose (n - a))) ^ (k + 2)) := by
  sorry

end OMA.S_mo_386525
