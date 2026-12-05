import Mathlib

/-!
# Square summable sequences associated to Pisot numbers

Source: https://mathoverflow.net/questions/254258 (Gabe Conant, 8 November 2016)
Credit: @sobrien032

Question (MathOverflow 254258, Gabe Conant, 2016). "Given a real number `x`, let `‖x‖ = [x] - x`,
where `[x]` is the nearest integer to `x`. Suppose `λ > 1` is a Pisot number. Let
`f(x) = x^k + a_{k-1} x^{k-1} + ... + a_0` be the irreducible polynomial of `λ` over `ℚ`. Let
`z_1, ..., z_{k-1}` be the distinct roots of `f(x)` other than `λ` (so `|z_i| < 1` for all `i`)."
The question gives two examples of real `α` for which `(‖α λ^n‖)_{n=0}^∞` is square summable
(`α = 1`, and the leading coefficient `α` of an integer sequence `c_n` obeying the recurrence of
`f`), and in both of them, with constants `β_1, ..., β_{k-1} ∈ ℂ` (all equal to `1` in the first),
"for sufficiently large `n`, `‖α λ^n‖ = β_1 z_1^n + ... + β_{k-1} z_{k-1}^n`". It then asks:

"Specifically, consider some `α` such that `(‖α λ^n‖)_{n=0}^∞` is square summable. Is the sequence
always expressible using powers of `z_1, ..., z_{k-1}` as in the two examples above (or perhaps
powers of some other fixed "eigenvalues")? If this isn't always the case, are there conditions on
`α` which will ensure this?"

`main` states the affirmative answer: for every Pisot number `λ` and every real `α` such that
`(‖α λ^n‖)_{n ≥ 0}` is square summable, there are complex constants `β_1, ..., β_{k-1}` with
`‖α λ^n‖ = β_1 z_1^n + ... + β_{k-1} z_{k-1}^n` for all sufficiently large `n`.

Definitions, conventions and readings:
* `IsPisot lam`: `lam` is a Pisot (Pisot-Vijayaraghavan) number in the sense of the Wikipedia page
  the question links: a real algebraic integer `lam > 1` all of whose conjugates other than `lam`
  itself (the complex roots of its minimal polynomial over `ℚ`) have absolute value `< 1`. Mathlib
  has no such definition. All Pisot numbers are covered, of every degree `k ≥ 1`; for `k = 1`
  (`lam` an integer `≥ 2`) there are no `z_i`, the sum is empty and the claim reads `‖α λ^n‖ = 0`
  for all large `n`.
* `f` is `minpoly ℚ lam`, and `otherRoots lam` is the finite set `{z_1, ..., z_{k-1}}` of its
  distinct complex roots other than `lam`.
* `nearestErr x = (round x : ℝ) - x` is the question's signed `‖x‖ = [x] - x` (it is not the
  absolute distance to the nearest integer). Mathlib's `round` rounds half-integers up; the
  question does not say how to break ties, and the choice does not matter: `‖x‖ ^ 2 = 1 / 4` at a
  tie under either rule, so the hypothesis is the same, and under the hypothesis `‖α λ^n‖ → 0`, so
  ties occur for finitely many `n` only, while the conclusion is about large `n`.
* Square summable: `Summable (fun n : ℕ => ‖α λ^n‖ ^ 2)`, the sequence starting at `n = 0`.
* `α` is any real number, as in the question (`α = 0` and negative `α` included).
* "Expressible using powers of `z_1, ..., z_{k-1}` as in the two examples above" is read as in the
  displays of both examples: equality for all sufficiently large `n` (`∃ N, ∀ n ≥ N`) with
  coefficients in `ℂ` that do not depend on `n`. The coefficients are written as a function
  `β : ℂ → ℂ`, of which only the values at the `z_i` matter; the real number `‖α λ^n‖` is cast
  to `ℂ`.

Not stated, and why:
* The alternative in parentheses ("or perhaps powers of some other fixed eigenvalues") is a weaker
  fallback; the affirmative answer with `z_1, ..., z_{k-1}` themselves contains it.
* "If this isn't always the case, are there conditions on `α` which will ensure this?" is asked
  only for the case of a negative answer; with the affirmative answer no condition is needed.
* "I am wondering what is known explicitly about the sequence itself" is a request for
  literature, not a claim.
-/

namespace OMA.S_mo_254258

open Polynomial

/-- `lam` is a Pisot (Pisot-Vijayaraghavan) number: a real algebraic integer `lam > 1` such that
every complex root of its minimal polynomial over `ℚ` other than `lam` itself has absolute
value `< 1`. -/
def IsPisot (lam : ℝ) : Prop :=
  1 < lam ∧ IsIntegral ℤ lam ∧ ∀ z ∈ (minpoly ℚ lam).aroots ℂ, z ≠ (lam : ℂ) → ‖z‖ < 1

/-- The question's signed `‖x‖ = [x] - x`, where `[x]` is the nearest integer to `x`. -/
noncomputable def nearestErr (x : ℝ) : ℝ := (round x : ℝ) - x

/-- The set `{z_1, ..., z_{k-1}}` of the distinct complex roots, other than `lam`, of the
irreducible polynomial of `lam` over `ℚ`. -/
noncomputable def otherRoots (lam : ℝ) : Finset ℂ :=
  ((minpoly ℚ lam).aroots ℂ).toFinset.erase (lam : ℂ)

/-- For a Pisot number `lam` and a real `α` with `(‖α lam^n‖)_{n ≥ 0}` square summable, the
sequence `‖α lam^n‖` is, for all sufficiently large `n`, a fixed complex linear combination of
the `n`-th powers of the other conjugates `z_1, ..., z_{k-1}` of `lam`. -/
theorem main : ∀ lam : ℝ, IsPisot lam → ∀ α : ℝ,
    Summable (fun n : ℕ => nearestErr (α * lam ^ n) ^ 2) →
    ∃ β : ℂ → ℂ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((nearestErr (α * lam ^ n) : ℝ) : ℂ) = ∑ z ∈ otherRoots lam, β z * z ^ n := by
  sorry

end OMA.S_mo_254258
