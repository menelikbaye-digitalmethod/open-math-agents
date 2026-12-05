import Mathlib

/-!
# Explicit primitive roots equal to two

Source: https://mathoverflow.net/questions/47974
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The listed primes realize the property in the question. For each
listed p, the multiplicative order of 2 modulo p is p - 1.
-/

namespace OMA.S_mo_47974

theorem main :
    ∀ p ∈ ([3,5,11,13,19,29,37,53,59,61,67] : List ℕ),
      p.Prime ∧ orderOf (2 : ZMod p) = p-1 := by
  sorry

end OMA.S_mo_47974