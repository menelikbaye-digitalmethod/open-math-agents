import Mathlib

/-!
The question asks about random square submatrices of a Hadamard matrix. This file states the basic
divisibility constraint on the Hadamard matrices involved: an n × n Hadamard matrix with entries
±1 and n > 2 has 4 ∣ n.

Source: https://mathoverflow.net/questions/161824
-/

namespace OMA.S_mo_161824

/-- An integer Hadamard matrix of order n > 2 has order divisible by 4. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), A.IsHadamard → 2 < n → 4 ∣ n := by
  sorry

end OMA.S_mo_161824
