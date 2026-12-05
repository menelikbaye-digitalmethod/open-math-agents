import Mathlib

/-!
# Asymptotics for Christoffel number

Source: https://mathoverflow.net/questions/2754

Question (leshik, MathOverflow 2754, 2009; CC BY-SA 3.0). What is the asymptotic order of the sum
`∑_{i=1}^n λ_i / (1 - x_i)`, where `x_1 < ... < x_n` are the zeros of the `n`-th Legendre
polynomial `P_n` and `λ_k = ∫_{-1}^1 (P_n(x) / (P'_n(x_k)(x - x_k)))^2 dx` are the corresponding
Christoffel numbers? In addition, the problem arises from maximizing `(∫_{-1}^1 g(x) dx)^2 /
∫_{-1}^1 (1 - x) g(x)^2 dx` over polynomials `g` of degree `≤ n` that are nonnegative on `[-1, 1]`.

Translation choices:
* `legendrePoly n` is the `n`-th Legendre polynomial on `[-1, 1]` normalized by `P_n(1) = 1`,
  obtained from `Polynomial.shiftedLegendre n` via the affine change of variables `t = (1 - x) / 2`.
* `christoffelWeight n r` is the Christoffel number `∫_{-1}^1 ((P_n /ₘ (X - C r))(x) / P'_n(r))^2 dx`.
* Part 1 establishes that for every `n ≥ 1`, `legendrePoly n` has `n` distinct roots in `(-1, 1)`,
  and for any strict enumeration `x : Fin n → ℝ` of those roots,
  `∑ i, christoffelWeight n (x i) / (1 - x i) = 2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k`,
  which lies between `2 * Real.log (n + 1)` and `2 * (1 + Real.log n)` (order `Θ(log n)`).
* Part 2 proves the sharp extremal inequality for all polynomials `g` of degree `≤ n`:
  `(∫_{-1}^1 g)^2 ≤ 2 * H_{n+1} * ∫_{-1}^1 (1 - x) g^2`, with equality attained by a polynomial
  of degree `n` that is nonnegative on `[-1, 1]`.
-/

namespace OMA.S_mo_2754

open Polynomial

noncomputable def legendrePoly (n : ℕ) : ℝ[X] :=
  ((Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)).comp
    (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X))

noncomputable def christoffelWeight (n : ℕ) (r : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    ((legendrePoly n /ₘ (Polynomial.X - Polynomial.C r)).eval x /
      (legendrePoly n).derivative.eval r) ^ 2

noncomputable def twoHarmonic (n : ℕ) : ℝ :=
  2 * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

/-- Exact evaluation and `Θ(log n)` bounds for `∑_{i=1}^n λ_i / (1 - x_i)` and the associated
sharp extremal bound for polynomials of degree `≤ n` on `[-1, 1]`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (∃ x : Fin n → ℝ, StrictMono x ∧
        ∀ i : Fin n, x i ∈ Set.Ioo (-1 : ℝ) 1 ∧ (legendrePoly n).IsRoot (x i)) ∧
      (∀ x : Fin n → ℝ, StrictMono x → (∀ i : Fin n, (legendrePoly n).IsRoot (x i)) →
        (∀ i : Fin n, x i ∈ Set.Ioo (-1 : ℝ) 1) ∧
        ∑ i : Fin n, christoffelWeight n (x i) / (1 - x i) = twoHarmonic n ∧
        2 * Real.log (n + 1 : ℝ) ≤ ∑ i : Fin n, christoffelWeight n (x i) / (1 - x i) ∧
        ∑ i : Fin n, christoffelWeight n (x i) / (1 - x i) ≤ 2 * (1 + Real.log (n : ℝ)))) ∧
    (∀ n : ℕ,
      (∀ g : ℝ[X], g.natDegree ≤ n →
        (∫ x in (-1 : ℝ)..1, g.eval x) ^ 2 ≤
          twoHarmonic (n + 1) * ∫ x in (-1 : ℝ)..1, (1 - x) * g.eval x ^ 2) ∧
      ∃ g : ℝ[X], g.natDegree = n ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g.eval x) ∧
        0 < (∫ x in (-1 : ℝ)..1, (1 - x) * g.eval x ^ 2) ∧
        (∫ x in (-1 : ℝ)..1, g.eval x) ^ 2 =
          twoHarmonic (n + 1) * ∫ x in (-1 : ℝ)..1, (1 - x) * g.eval x ^ 2) := by
  sorry

end OMA.S_mo_2754
