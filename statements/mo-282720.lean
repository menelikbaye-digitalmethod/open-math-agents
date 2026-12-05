import Mathlib

/-!
# Jaffard's theorem for finite matrices

Source: https://mathoverflow.net/questions/282720
-- Credit: @max-otc

For infinite matrices, Jaffard's theorem says that if `(A(k,l))_{k,l ∈ ℤ}` is invertible and
`|A(k,l)| ≤ C (1 + |k - l|)^(-r)`, then `|A⁻¹(k,l)| ≤ C' (1 + |k - l|)^(-r)`.
The question asks for a version for finite matrices. It cites the claim that `C'` depends only
on `r`, `C` and a parameter `b` with `1 > b ≥ ‖I - A‖₂`.

Claim formalised: for all `r`, `C > 0` and `b < 1` there is a constant `C' > 0`, independent of
the size `n` and of the matrix, such that every `n × n` matrix `A` with
`|A(k,l)| ≤ C (1 + |k - l|)^(-r)` and `‖I - A‖₂ ≤ b` satisfies
`|A⁻¹(k,l)| ≤ C' (1 + |k - l|)^(-r)` for all `k, l`.

Conventions:
* The decay exponent satisfies `r > 1`. This is the hypothesis of Jaffard's theorem, although
  the text of the question omits it.
* The question writes `A(k,l) ≤ ...`. The decay bounds are read as bounds on the absolute
  values of the entries, both for `A` and for `A⁻¹`.
* Matrices have complex entries (this includes real matrices). They are indexed by `Fin n`,
  and `|k - l|` is the distance between the indices.
* `‖·‖₂` is the `ℓ²` operator norm (`Matrix.Norms.L2Operator`).
* Since `‖I - A‖₂ ≤ b < 1`, the matrix `A` is invertible, so `A⁻¹` is its true inverse.
-/

namespace OMA.S_mo_282720

open scoped Matrix.Norms.L2Operator

theorem main :
    ∀ r C b : ℝ, 1 < r → 0 < C → b < 1 →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
          (∀ k l : Fin n,
            ‖A k l‖ ≤ C * (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r)) →
          ‖(1 : Matrix (Fin n) (Fin n) ℂ) - A‖ ≤ b →
          ∀ k l : Fin n,
            ‖A⁻¹ k l‖ ≤ C' * (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) := by
  sorry

end OMA.S_mo_282720
