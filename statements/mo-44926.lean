import Mathlib

/-!
The question asks how hard it is to generate a complex Hadamard matrix (entries of modulus 1,
rows orthogonal). This file states the determinant identity every such matrix satisfies: an n × n
complex Hadamard matrix H has det H · conj(det H) = nⁿ, so |det H| = n^(n/2).

Source: https://mathoverflow.net/questions/44926
-/

namespace OMA.S_mo_44926

/-- A complex Hadamard matrix of order n has det H · star (det H) = nⁿ. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHadamard →
    A.det * star A.det = (n : ℂ) ^ n := by
  sorry

end OMA.S_mo_44926
