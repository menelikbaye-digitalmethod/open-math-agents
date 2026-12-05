import Mathlib

/-!
# Any non-conforming numbers?

Source: https://mathoverflow.net/questions/117005
Credit: @JeremyDevs

Question (MathOverflow 117005, 2012). Consider the function `x^m ± y^n ± z^p`, where
`x, y, z, m, n, p` are integers such that `m, n, p ≥ 2`. Are all numbers expressible using this
function? Are there any exceptions?

`main` states that every integer is expressible: for every integer `a` there are integers
`x, y, z`, exponents `m, n, p ≥ 2` and signs `ε, δ ∈ {1, -1}` with `a = x^m + ε y^n + δ z^p`.

Conventions:
* "Numbers" are read as integers (this includes all natural numbers).
* The exponents are natural numbers `≥ 2`; the two signs `±` are chosen independently and
  are rendered as factors `ε, δ ∈ {1, -1}`.
* The non-mathematical part of the question (whether the formulation is new) is not formalized.
-/

namespace OMA.S_mo_117005

/-- Every integer has the form `x^m ± y^n ± z^p` with integers `x, y, z` and exponents
`m, n, p ≥ 2`. -/
theorem main : ∀ a : ℤ, ∃ x y z : ℤ, ∃ m n p : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ 2 ≤ p ∧
    ∃ ε δ : ℤ, (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
      a = x ^ m + ε * y ^ n + δ * z ^ p := by
  sorry

end OMA.S_mo_117005
