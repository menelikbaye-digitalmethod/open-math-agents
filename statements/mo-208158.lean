import Mathlib

/-!
# Isotropic ternary forms

Source: https://mathoverflow.net/questions/208158
Credit: @pankajarm

What is stated: the question recalls (Cassels, Rational quadratic forms, p. 303) that for an
integral isotropic ternary form f there are an integer m ≠ 0 and a nonsingular integral 3 x 3
matrix M with m f(X) = f₀(M X), where f₀(x, y, z) = x z - y ^ 2, and asks how to compute M
explicitly for f(X) = a x ^ 2 + b y ^ 2 - z ^ 2 with a > b > 1.  `main` gives an explicit formula:
if (x₀, y₀, z₀) is any nonzero integer zero of f (a x₀ ^ 2 + b y₀ ^ 2 = z₀ ^ 2), then with
m = -(a b z₀ ^ 2) and M the matrix with rows
(-a b (a x₀), -a b (b y₀), a b z₀), (-a b y₀, a b x₀, 0), (a x₀, b y₀, z₀)
one has m ≠ 0, det M ≠ 0 and m f(x, y, z) = f₀(M (x, y, z)) for all integers x, y, z.
Reading choices: `f₀ v = v 0 * v 2 - v 1 ^ 2` on vectors indexed by `Fin 3`; M X is the usual
matrix-vector product `M *ᵥ ![x, y, z]`; nonsingular means nonzero determinant; isotropic is made
explicit by a given nonzero integer zero (x₀, y₀, z₀), which is the input of the formula (for the
example of the question, 19 x ^ 2 + 5 y ^ 2 - z ^ 2, one may take (1, 3, 8) since 19 + 45 = 64).
The hypotheses a > b > 1 are the ones of the question.
Asks left out: forms that are not diagonal of the shape a x ^ 2 + b y ^ 2 - z ^ 2; finding the
isotropic vector itself (Legendre's theorem) is not part of the statement.
How it is settled: proved; the identity is a polynomial identity modulo a x₀ ^ 2 + b y₀ ^ 2 = z₀ ^ 2,
det M = -2 (a b) ^ 2 z₀ ^ 3, and z₀ ≠ 0 because a, b > 0 and the vector is nonzero.
-/

namespace OMA.S_mo_208158

/-- The model isotropic form `f₀(x, y, z) = x z - y ^ 2`. -/
def f₀ (v : Fin 3 → ℤ) : ℤ := v 0 * v 2 - v 1 ^ 2

theorem main : ∀ a b x₀ y₀ z₀ : ℤ, 1 < b → b < a → ¬ (x₀ = 0 ∧ y₀ = 0 ∧ z₀ = 0) →
    a * x₀ ^ 2 + b * y₀ ^ 2 = z₀ ^ 2 →
    -(a * b * z₀ ^ 2) ≠ 0 ∧
    (!![-(a * b) * (a * x₀), -(a * b) * (b * y₀), a * b * z₀;
        -(a * b * y₀), a * b * x₀, 0;
        a * x₀, b * y₀, z₀] : Matrix (Fin 3) (Fin 3) ℤ).det ≠ 0 ∧
    ∀ x y z : ℤ, -(a * b * z₀ ^ 2) * (a * x ^ 2 + b * y ^ 2 - z ^ 2) =
      f₀ ((!![-(a * b) * (a * x₀), -(a * b) * (b * y₀), a * b * z₀;
        -(a * b * y₀), a * b * x₀, 0;
        a * x₀, b * y₀, z₀] : Matrix (Fin 3) (Fin 3) ℤ).mulVec ![x, y, z]) := by sorry

end OMA.S_mo_208158
