import Mathlib

/-!
# Coefficients of n-Hartley polynomials are n-th powers, and a 2-Hartley example

Source: https://arxiv.org/abs/2310.01705, Lemma 2.3 and Example 2.7 (Keegan Boyle, Nicholas
Rouse and Ben Williams, "Obstructions to free periodicity and symmetric L-space knots")

Definition 2.1 of the paper: for an integer n ≥ 2, a polynomial Δ(t) with integer coefficients
is n-Hartley if there is an integer polynomial g(t) with
Δ(t^n) = ± ∏_{i=0}^{n-1} g(ζ^i t), where ζ is a primitive n-th root of unity.

Lemma 2.3: if Δ is n-Hartley and a, b are its leading and constant coefficients, then |a| and
|b| are n-th powers in ℤ.

Example 2.7: the polynomial Δ = 4t^6 - 17t^5 + 38t^4 - 51t^3 + 38t^2 - 17t + 4 (the Alexander
polynomial of the knot K14n26330) is 2-Hartley, since Δ(t^2) = g(t) g(-t) for
g = h₁ h₂ = 2t^6 - 3t^5 - 2t^4 + 7t^3 - 2t^2 - 3t + 2 with h₁ = t^3 - t^2 - t + 2 and
h₂ = 2t^3 - t^2 - t + 1. It factors as Δ = f₁ f₂ with f₁ = t^3 - 3t^2 + 5t - 4 and
f₂ = 4t^3 - 5t^2 + 3t - 1, where f₁(t^2) = -h₁(t) h₁(-t) and f₂(t^2) = -h₂(t) h₂(-t), and
neither factor satisfies the condition with the positive sign: there is no integer polynomial
g with fᵢ(t^2) = g(t) g(-t).

Modelling notes. The product is taken in ℂ[X] after mapping the integer polynomials along
ℤ → ℂ; the substitution t ↦ ζ^i t is `Polynomial.comp` with `C (ζ ^ i) * X`. The predicate asks
for some primitive n-th root of unity ζ in ℂ; the product does not depend on that choice. The
paper also says that f₁ and f₂ are irreducible; that part of the example is not stated here.
The conjecture on symmetric L-space knots discussed in the paper is not what is stated.
-/

namespace OMA.S_arxiv_2310_01705

open Polynomial

/-- Definition 2.1: `Δ` is `n`-Hartley if `Δ(X^n) = ± ∏_{i<n} g(ζ^i X)` for some integer
polynomial `g`, where `ζ` is a primitive `n`-th root of unity in `ℂ`. -/
def IsHartley (n : ℕ) (Δ : ℤ[X]) : Prop :=
  ∃ g : ℤ[X], ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧
    ((Δ.comp (X ^ n)).map (Int.castRingHom ℂ) =
        ∏ i ∈ Finset.range n, (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X) ∨
      (Δ.comp (X ^ n)).map (Int.castRingHom ℂ) =
        -∏ i ∈ Finset.range n, (g.map (Int.castRingHom ℂ)).comp (C (ζ ^ i) * X))

/-- The polynomial `Δ` of Example 2.7. -/
noncomputable def Δ₀ : ℤ[X] :=
  4 * X ^ 6 - 17 * X ^ 5 + 38 * X ^ 4 - 51 * X ^ 3 + 38 * X ^ 2 - 17 * X + 4

/-- The factor `f₁ = t^3 - 3t^2 + 5t - 4` of Example 2.7. -/
noncomputable def f₁ : ℤ[X] := X ^ 3 - 3 * X ^ 2 + 5 * X - 4

/-- The factor `f₂ = 4t^3 - 5t^2 + 3t - 1` of Example 2.7. -/
noncomputable def f₂ : ℤ[X] := 4 * X ^ 3 - 5 * X ^ 2 + 3 * X - 1

/-- The polynomial `h₁ = t^3 - t^2 - t + 2` of Example 2.7. -/
noncomputable def h₁ : ℤ[X] := X ^ 3 - X ^ 2 - X + 2

/-- The polynomial `h₂ = 2t^3 - t^2 - t + 1` of Example 2.7. -/
noncomputable def h₂ : ℤ[X] := 2 * X ^ 3 - X ^ 2 - X + 1

theorem main :
    (∀ (n : ℕ) (Δ : ℤ[X]), 2 ≤ n → IsHartley n Δ →
      (∃ c : ℤ, |Δ.leadingCoeff| = c ^ n) ∧ (∃ d : ℤ, |Δ.coeff 0| = d ^ n)) ∧
    (IsHartley 2 Δ₀ ∧
      Δ₀ = f₁ * f₂ ∧
      Δ₀.comp (X ^ 2) = (h₁ * h₂) * (h₁ * h₂).comp (-X) ∧
      h₁ * h₂ = 2 * X ^ 6 - 3 * X ^ 5 - 2 * X ^ 4 + 7 * X ^ 3 - 2 * X ^ 2 - 3 * X + 2 ∧
      f₁.comp (X ^ 2) = -(h₁ * h₁.comp (-X)) ∧
      f₂.comp (X ^ 2) = -(h₂ * h₂.comp (-X)) ∧
      (¬ ∃ g : ℤ[X], f₁.comp (X ^ 2) = g * g.comp (-X)) ∧
      (¬ ∃ g : ℤ[X], f₂.comp (X ^ 2) = g * g.comp (-X))) := by
  sorry

end OMA.S_arxiv_2310_01705
