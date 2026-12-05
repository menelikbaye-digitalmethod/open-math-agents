import Mathlib

/-!
# Hadamard's lemma for one-variable polynomials
The question discusses the implication from k-flatness at zero to divisibility
by a product of k+1 germs vanishing at zero. For rational polynomials in one
variable, vanishing of derivatives through order k implies divisibility by
X^(k+1), hence the corresponding polynomial factorization.

Source: https://mathoverflow.net/questions/349112
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_349112

theorem main : ∀ (p : Polynomial ℚ) (k : ℕ),
    (∀ j ≤ k, (Polynomial.derivative^[j] p).eval 0 = 0) →
      ∃ q : Polynomial ℚ, p = Polynomial.X^(k+1)*q := by sorry

end OMA.S_mo_349112