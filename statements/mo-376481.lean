import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Non-negative bivariate polynomials in a rectangle

Source: https://mathoverflow.net/questions/376481
Credit: @yhay81

The question asks for conditions for a bivariate polynomial `g(x, y)` to be non-negative on a
rectangle `[a, b] × [c, d]`. The only comment on the question suggests: the polynomial is
positive on `[a, b] × [c, d]` if and only if it can be written as a polynomial with positive
coefficients in `x - a`, `b - x`, `y - c` and `d - y`.

That suggestion is stated here as a characterization of real polynomials `g` in two variables,
for every rectangle with `a < b`, `c < d`, in both of its readings, and both are claimed false:

* non-negative reading (what the question asks): `g ≥ 0` on the rectangle if and only if
  `g(x, y) = ∑_{e ∈ S} c_e (x - a)^i (b - x)^j (y - c)^k (d - y)^l` for all real `x, y`, for some
  finite set `S` of exponent tuples `e = (i, j, k, l)` and coefficients `c_e ≥ 0`;
* strictly positive reading: `g > 0` on the rectangle if and only if such a representation
  exists with `c_e > 0` for every `e ∈ S`.

Not stated here: the variant that is a theorem (Handelman's theorem: a polynomial positive on
the rectangle has such a representation with non-negative coefficients), and the question's
request for semidefinite-programming conditions.
-/

namespace OMA.S_mo_376481

/-- `g` is a sum, with coefficients `c e` satisfying `P`, of products
`(x - a)^i (b - x)^j (y - c)^k (d - y)^l` with `e = (i, j, k, l) ∈ S`. -/
def Rep (P : ℝ → Prop) (a b c d : ℝ) (g : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∃ (S : Finset (ℕ × ℕ × ℕ × ℕ)) (co : ℕ × ℕ × ℕ × ℕ → ℝ), (∀ e ∈ S, P (co e)) ∧
    ∀ x y : ℝ, MvPolynomial.eval ![x, y] g =
      ∑ e ∈ S, co e * (x - a) ^ e.1 * (b - x) ^ e.2.1 * (y - c) ^ e.2.2.1 * (d - y) ^ e.2.2.2

/-- Both readings of the comment's characterization fail. -/
theorem main :
    (¬ ∀ (a b c d : ℝ), a < b → c < d → ∀ g : MvPolynomial (Fin 2) ℝ,
        ((∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → 0 ≤ MvPolynomial.eval ![x, y] g) ↔
          Rep (fun t => 0 ≤ t) a b c d g)) ∧
    (¬ ∀ (a b c d : ℝ), a < b → c < d → ∀ g : MvPolynomial (Fin 2) ℝ,
        ((∀ x y : ℝ, a ≤ x → x ≤ b → c ≤ y → y ≤ d → 0 < MvPolynomial.eval ![x, y] g) ↔
          Rep (fun t => 0 < t) a b c d g)) := by
  sorry

end OMA.S_mo_376481
