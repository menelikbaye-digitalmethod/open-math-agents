import Mathlib

/-!
# Some continued fractions for transcendental numbers

Source: https://mathoverflow.net/questions/206528 (David S. Newman, 13 May 2015)
Credit: @sobrien032

Question (MathOverflow 206528). The asker runs the following recursion, taken from Theorem 3 of
Bombieri and van der Poorten's chapter "Continued fractions of algebraic numbers", in Mathematica:

    k = 1;
    f[x_] := Cos[ k  x];
    p[0] = 1; p[-1] = 1;
    q[0] = 1; q[-1] = 0;
    p[h_] := p[h] = c[h] p[h - 1] + p[h - 2];
    q[h_] := q[h] = c[h] q[h - 1] + q[h - 2];
    r[h_] := r[h] = p[h]/q[h];

and, as typeset in the question (and checked there by the asker),

    c(h+1) = ⌊ (-1)^(h+1) f'(r(h)) / (q(h)^2 f(r(h))) - q(h-1)/q(h)
               + (-1)^h / q(h)^2 * ∑_{j=1}^∞ ( 1/(r(h) - (j+1/2) π/k) + 1/(r(h) - (-j+1/2) π/k) ) ⌋.

The claim to be proved: "Letting the function f be cos(x) gives rise to the partial quotients for
2/(π-2). It is this that I'd like to prove."

`main` states the affirmative answer.

Reading and conventions:
* `k = 1` and `f x = cos (k * x)` are the program's `k` and `f`; `f'` is Mathlib's `deriv f`.
* The sequences are indexed by integers, so that `p (-1)`, `q (-1)` are the program's values.
  `main` is stated for every `p q c : ℤ → ℤ` and `r : ℤ → ℝ` that satisfy the program's equations:
  the initial values, `p h = c h * p (h - 1) + p (h - 2)` and the same for `q` for `h ≥ 1`,
  `r h = p h / q h` (a real number), and the displayed floor formula for `c (h + 1)`, `h ≥ 0`.
  These equations determine `p h, q h` for `h ≥ -1` and `c h` for `h ≥ 1` uniquely (each one uses
  only earlier values), so such sequences exist and are the asker's; values at other indices
  are not constrained and not used.
* The series `∑_{j=1}^∞` is the sum `∑' j : ℕ+` over the positive integers of `term (r h) j`,
  where both fractions form one summand, as in the question (each of the two series alone
  diverges).
* So that Lean's conventions `x / 0 = 0` and `∑' = 0` for a non-summable family play no role,
  `main` also asserts that the formula is well defined at every step: `q h ≠ 0`, `f (r h) ≠ 0`
  (which also excludes a pole of a summand, since these poles are zeros of `cos`) and the family
  of summands is summable (unconditionally, i.e. absolutely, over `ℝ`), so `∑'` is the series' sum.
* "The partial quotients for 2/(π-2)" are those of its regular continued fraction, Mathlib's
  `GenContFract.of (2 / (π - 2))`: the head `a₀ = ⌊2/(π-2)⌋` is its field `h` and `a₁, a₂, ...` are
  its partial denominators `partDens` (its partial numerators are all `1`). The values computed by
  the recursion are `c(1), c(2), c(3), ...` and the claim is read as: these are, in order, all the
  partial quotients `a₀, a₁, a₂, ...`, i.e. `2/(π-2) = [c(1); c(2), c(3), ...]` (and the expansion
  does not terminate). Numerically both are `1, 1, 3, 31, 1, 145, 1, 4, 2, 8, ...`; the shifted
  reading `c(n) = aₙ` already fails at `n = 2` (`c(2) = 1`, `a₂ = 3`).
* Not stated: the asker's general belief that "these same formulas can be used to calculate the
  continued fraction representations of at least some transcendental numbers", which names no
  definite function or number; the question singles out the case `f = cos` as the claim to prove.
-/

namespace OMA.S_mo_206528

open Real

/-- The constant `k = 1` of the question's program. -/
noncomputable def k : ℝ := 1

/-- The question's function `f(x) = cos(k x)` (so `f = cos`, as `k = 1`). -/
noncomputable def f (x : ℝ) : ℝ := Real.cos (k * x)

/-- The summand number `j` (`j = 1, 2, ...`) of the question's series at the point `x`:
`1 / (x - (j + 1/2) π / k) + 1 / (x - (-j + 1/2) π / k)`. -/
noncomputable def term (x : ℝ) (j : ℕ+) : ℝ :=
  1 / (x - (((j : ℕ) : ℝ) + 1 / 2) * π / k) + 1 / (x - (-((j : ℕ) : ℝ) + 1 / 2) * π / k)

/-- The recursion of the question, with `f = cos`, yields the partial quotients of `2/(π-2)`:
`c(1)` is the head and `c(n + 2)` the partial denominator number `n` of its continued fraction;
along the way, every quantity in the formula is well defined. -/
theorem main : ∀ (p q c : ℤ → ℤ) (r : ℤ → ℝ),
    p 0 = 1 → p (-1) = 1 → q 0 = 1 → q (-1) = 0 →
    (∀ h : ℤ, 1 ≤ h → p h = c h * p (h - 1) + p (h - 2)) →
    (∀ h : ℤ, 1 ≤ h → q h = c h * q (h - 1) + q (h - 2)) →
    (∀ h : ℤ, r h = (p h : ℝ) / (q h : ℝ)) →
    (∀ h : ℕ, c ((h : ℤ) + 1) =
      ⌊(-1 : ℝ) ^ (h + 1) * deriv f (r h) / ((q h : ℝ) ^ 2 * f (r h))
        - (q ((h : ℤ) - 1) : ℝ) / (q h : ℝ)
        + (-1 : ℝ) ^ h / (q h : ℝ) ^ 2 * ∑' j : ℕ+, term (r h) j⌋) →
    (∀ h : ℕ, (q h : ℝ) ≠ 0 ∧ f (r h) ≠ 0 ∧ Summable (term (r h))) ∧
    (GenContFract.of (2 / (π - 2) : ℝ)).h = (c 1 : ℝ) ∧
    ∀ n : ℕ, (GenContFract.of (2 / (π - 2) : ℝ)).partDens.get? n = some (c ((n : ℤ) + 2) : ℝ) := by
  sorry

end OMA.S_mo_206528
