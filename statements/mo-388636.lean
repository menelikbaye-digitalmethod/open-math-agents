import Mathlib

/-!
# Fermat's Last Theorem for exponent 3

The question asks for computable families `p(n)^s(n) + q(n)^s(n) ≠ r(n)^s(n)` with unbounded exponent
that are non-trivial yet easier than the full Fermat's Last Theorem. Formalized here: the bounded case
`s(n) = 3`: for all positive `a`, `b`, `c`, `a³ + b³ ≠ c³`.

Source: https://mathoverflow.net/questions/388636
-/

namespace OMA.S_mo_388636

theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ 3 + b ^ 3 ≠ c ^ 3 := by
  sorry

end OMA.S_mo_388636
