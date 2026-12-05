import Mathlib

/-!
# An algebraic implicit function theorem over the integers

Source: https://mathoverflow.net/questions/460312
Credit: @petepp2

Let `p₁, …, p_l ∈ ℤ[x₁, …, x_k, y]` be such that:
- (i) `gcd(p₁, …, p_l) = 1` in `ℤ[x, y]`;
- (ii) for every `a ∈ ℤ^k`, the gcd in `ℤ[y]` of `p₁(a, y), …, p_l(a, y)` is `c y + d` with
  `gcd(c, d) = 1`.

Let `D = {a ∈ ℤ^k : ∃ b ∈ ℤ, p_i(a, b) = 0 ∀ i}` and `V = {(a, b) ∈ ℤ^{k+1} : p_i(a, b) = 0 ∀ i}`.

The poser conjectures that there are `r, s ∈ ℤ[x₁, …, x_k]` with `s(a) ≠ 0` on `D` and
`V = {(a, r(a)/s(a)) : a ∈ D}`.

The variable `y` is the last variable. "The gcd is `c y + d`" means `c y + d` is a common divisor
that every common divisor divides. We state the conjecture.
-/

namespace OMA.S_mo_460312

open MvPolynomial

/-- Specialize the first `k` variables to `a`, keeping the last one as the polynomial variable. -/
noncomputable def spec {k : ℕ} (a : Fin k → ℤ) : MvPolynomial (Fin (k + 1)) ℤ →ₐ[ℤ] Polynomial ℤ :=
  aeval (Fin.lastCases Polynomial.X fun j => Polynomial.C (a j))

/-- MathOverflow 460312: under (i) and (ii), the integer zero set is the graph of `r/s` over `D`. -/
theorem main : ∀ (k l : ℕ) (p : Fin l → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ q : MvPolynomial (Fin (k + 1)) ℤ, (∀ i, q ∣ p i) → IsUnit q) →
    (∀ a : Fin k → ℤ, ∃ c d : ℤ, Int.gcd c d = 1 ∧
      (∀ i, Polynomial.C c * Polynomial.X + Polynomial.C d ∣ spec a (p i)) ∧
      ∀ g : Polynomial ℤ, (∀ i, g ∣ spec a (p i)) → g ∣ Polynomial.C c * Polynomial.X + Polynomial.C d) →
    ∃ r s : MvPolynomial (Fin k) ℤ,
      (∀ a : Fin k → ℤ, (∃ b : ℤ, ∀ i, eval (Fin.snoc a b : Fin (k + 1) → ℤ) (p i) = 0) →
        eval a s ≠ 0) ∧
      ∀ (a : Fin k → ℤ) (b : ℤ), (∀ i, eval (Fin.snoc a b : Fin (k + 1) → ℤ) (p i) = 0) ↔
        ((∃ b' : ℤ, ∀ i, eval (Fin.snoc a b' : Fin (k + 1) → ℤ) (p i) = 0) ∧
          eval a s * b = eval a r) := by
  sorry

end OMA.S_mo_460312
