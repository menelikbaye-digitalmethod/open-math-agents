import Mathlib

/-!
# Analytic functions of a sum of anticommuting operators

Source: https://mathoverflow.net/questions/415262

The question (MathOverflow 415262) asks for an analogue of `exp (A + B) = exp A * exp B` when
`A` and `B` anticommute (`A B + B A = 0`), and proposes the following formula, asking whether it
is known. Write `f(z) = g(z^2) + z h(z^2)` where
`g(z) = (f(√z) + f(-√z)) / 2` and `h(z) = (f(√z) - f(-√z)) / (2 √z)`. Then
  f(A+B) = g(A^2 + B^2) + (A+B) h(A^2 + B^2).

What is stated: the formula. The question whether it appears in the literature is not a
mathematical claim and is not stated.

Reading choices:
* Operators are elements of an arbitrary complete normed algebra `𝔸` over `ℂ` (for instance the
  bounded operators on a complex Banach space, or complex square matrices).
* An analytic `f` is given by its power series `f(z) = ∑ a k z^k`, and `f(T)` means
  `∑ a k T^k`. The only assumption is that this series converges absolutely at `T = A + B`,
  that is `∑ ‖a k‖ ‖A + B‖^k < ∞`; this holds whenever `‖A + B‖` is below the radius of
  convergence of `f`, in particular for every entire `f` such as `exp`.
* With `f = ∑ a k z^k`, the functions `g` and `h` of the question are the power series
  `g(z) = ∑ a (2k) z^k` and `h(z) = ∑ a (2k+1) z^k`, and `g(T)`, `h(T)` are evaluated the same
  way. Their convergence at `A^2 + B^2` is part of what is proved.

Where it is settled: the asker says it is not hard to prove; answer 415272 (score 1) gives a
related computation. The proof here is our own: anticommutation gives `(A+B)^2 = A^2 + B^2`,
and the power series splits into its even and odd parts. The April 2024 Stack Exchange data
dump was used, so later answers were not seen.
-/

namespace OMA.S_mo_415262

/-- The formula `f(A+B) = g(A^2+B^2) + (A+B) h(A^2+B^2)` for anticommuting `A` and `B`. -/
theorem main : ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A B : 𝔸)
    (a : ℕ → ℂ), A * B + B * A = 0 → Summable (fun k => ‖a k‖ * ‖A + B‖ ^ k) →
      ∑' k, a k • (A + B) ^ k =
        ∑' k, a (2 * k) • (A ^ 2 + B ^ 2) ^ k +
          (A + B) * ∑' k, a (2 * k + 1) • (A ^ 2 + B ^ 2) ^ k := by
  sorry

end OMA.S_mo_415262
