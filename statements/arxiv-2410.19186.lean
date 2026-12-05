import Mathlib

namespace OMA.S_arxiv_2410_19186

private def listedTriple (a b c : ℤ) : Prop :=
  (a, b, c) ∈ ([(0, -2, 1), (1, 0, 0), (-2, 0, 0), (0, 1, -2),
    (1, -4, 0), (0, 2, 1), (-4, 1, 2), (2, 0, -4),
    (0, -5, 1), (1, 3, 0), (-5, 0, 3), (3, 1, -5)] : List (ℤ × ℤ × ℤ)) ∨
  ∃ m : ℕ,
    let t := (m : ℤ)
    (a, b, c) = (0, -2 * t - 2, 2 * t + 1) ∨
    (a, b, c) = (2 * t + 1, 0, 0) ∨
    (a, b, c) = (-2 * t - 2, 0, 0) ∨
    (a, b, c) = (0, 2 * t + 1, -2 * t - 2)

private noncomputable def integrand (a b c : ℤ) : RatFunc ℂ :=
  let k : RatFunc ℂ := RatFunc.X
  (1 - k ^ (2 : ℕ)) ^ a * (1 + k - k ^ (2 : ℕ)) ^ b *
    (1 - 4 * k - k ^ (2 : ℕ)) ^ c / k ^ (a + b + c + 1)

/-- A rational primitive `P/Q` exists when its quotient-rule
derivative agrees as a rational function with the integrand. -/
private def hasRationalPrimitive (f : RatFunc ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (P.derivative * Q - P * Q.derivative) =
      f * algebraMap (Polynomial ℂ) (RatFunc ℂ) (Q ^ 2)

/-- Cooper, Huber and Opoku, arXiv:2410.19186, Conjecture 5.1
(https://arxiv.org/html/2410.19186).
The integrand in (5.1) has a rational primitive precisely for the
twelve triples in Table 4 or one of the four families in Table 5. -/
theorem main : ∀ a b c : ℤ, hasRationalPrimitive (integrand a b c) ↔ listedTriple a b c := by
  sorry

end OMA.S_arxiv_2410_19186
