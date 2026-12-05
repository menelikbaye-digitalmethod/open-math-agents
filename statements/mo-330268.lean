import Mathlib

/-!
The question asks how to choose a prime p so that the n-th cyclotomic polynomial splits into as
many irreducible factors mod p as possible. This file states what happens over ℚ, where it does
not split at all: for n ≥ 1 the cyclotomic polynomial Φₙ is irreducible over ℚ, of degree φ(n).

Source: https://mathoverflow.net/questions/330268
-/

namespace OMA.S_mo_330268

/-- Φₙ is irreducible over ℚ and has degree φ(n). -/
theorem main : ∀ n : ℕ, 0 < n → Irreducible (Polynomial.cyclotomic n ℚ) ∧
    (Polynomial.cyclotomic n ℚ).natDegree = n.totient := by
  sorry

end OMA.S_mo_330268
