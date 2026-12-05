import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Associated
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic

/-!
# Power free values of reducible polynomials

Source: https://mathoverflow.net/questions/120589
Credit: @yhay81

The question asks for an asymptotic count of the `n ≤ X` with `f(n)` `k`-free when
`f ∈ ℤ[x]` is reducible. The answer writes `f = f₁ ⋯ f_s` with each `fᵢ` irreducible over `ℤ`.
A comment on the answer (Greg Martin) adds: "only finitely many primes (those dividing the
discriminant of `f`) can simultaneously divide two of the `f_j(n)`."

Stated here: the finiteness in that remark. For two irreducible polynomials `f, g ∈ ℤ[x]` that
are not associated (that is, `g ≠ ±f`, so that they are two different factors `f_i, f_j` of a
factorization), the set of primes `p` such that `p ∣ f(n)` and `p ∣ g(n)` for some integer `n`
is finite. (If `g = ±f`, every prime dividing a value of `f` would qualify.)

Not stated here: that these primes divide the discriminant of `f`, the remark about
arithmetic progressions, and the asymptotics that the question asks about.
-/

namespace OMA.S_mo_120589

open Polynomial

/-- Two non-associated irreducible integer polynomials have, at a common integer argument, a
common prime divisor of their values for only finitely many primes. -/
theorem main :
    ∀ f g : ℤ[X], Irreducible f → Irreducible g → ¬ Associated f g →
      {p : ℕ | p.Prime ∧ ∃ n : ℤ, (p : ℤ) ∣ f.eval n ∧ (p : ℤ) ∣ g.eval n}.Finite := by
  sorry

end OMA.S_mo_120589
