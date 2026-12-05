import Mathlib

/-!
# Euler summation and its transformation

Source: https://mathoverflow.net/questions/74679
Credit: @lucataco

The question (asked by Rob) writes out two results and asks where one can read about things like
these. The first result is:

  For any function `f ∈ C^1[a,b]` and any `q ∈ ℕ`,
  `∑_{a < k ≤ b, (k,q)=1} f(k) = φ(q)/q ∫_a^b f(x) dx + O(τ(q) (sup_{x ∈ [a,b]} |f(x)| + ∫_a^b |f'(x)| dx))`.

The second result is:

  For any function `f ∈ C^1[a,b]`,
  `∑_{a < k ≤ b} φ(k)/k f(k) = 1/ζ(2) ∫_a^b f(x) dx + O(log b (sup_{x ∈ [a,b]} |f(x)| + ∫_a^b |f'(x)| dx))`.

Status on the page: the question is a request for a reference, and it is answered by Daniel Loughran
(answer 74683, the only answer, not accepted). He indicates how both results are proved (for the
first one: Möbius inversion to handle the coprimality condition, then Euler-Maclaurin summation; for
the second one: partial summation) and points to the books of Apostol and of Iwaniec and Kowalski.
Both results are standard; nothing here is new.

What `main` states: the first of the two displayed results, exactly as displayed, with the `O`
made explicit: there is an absolute constant `C` such that for all real `a < b`, all `f` in
`C^1[a,b]` and all positive integers `q`, the difference between the sum and
`φ(q)/q ∫_a^b f(x) dx` is at most `C τ(q) (sup_{[a,b]} |f| + ∫_a^b |f'|)` in absolute value. The
constant does not depend on `a`, `b`, `f` or `q`, which is the usual meaning of the `O` in such a
statement.

Encoding.
* `a < b` are arbitrary real numbers and `f : ℝ → ℝ` is real valued. `f ∈ C^1[a,b]` is
  `ContDiffOn ℝ 1 f (Set.Icc a b)`: `f` is continuously differentiable on the closed interval, with
  one-sided derivatives at the end points. Only the values of `f` on `[a,b]` enter the statement.
* `k` runs over the integers with `a < k ≤ b`. These are the elements of `Finset.Ioc ⌊a⌋ ⌊b⌋` (an
  interval of `ℤ`), since for an integer `k` one has `⌊a⌋ < k ↔ a < k` and `k ≤ ⌊b⌋ ↔ k ≤ b`. If
  `a ≥ 0` this is the usual sum over positive integers; for `a < 0` the integers `k ≤ 0` in the
  range are included as well.
* `(k,q) = 1` is `Int.gcd k q = 1`.
* `q ∈ ℕ` is read as: `q` is a positive integer (`0 < q`); for `q = 0` the factor `φ(q)/q` has no
  meaning.
* `φ(q)` is `Nat.totient q` and `τ(q)`, the number of positive divisors of `q`, is
  `(Nat.divisors q).card`.
* `∫_a^b` is the interval integral, `sup_{x ∈ [a,b]} |f(x)|` is the supremum of the set of values
  `|f x|` for `x` in `Set.Icc a b`, and `f'` is `derivWithin f (Set.Icc a b)`, the derivative of
  `f` as a function on `[a,b]`.

Not stated here: the second displayed result. As written it needs side conditions that the
question does not give (the sum must run over positive `k`, and for `b ≤ 1` the factor `log b` is
`≤ 0`), so it is left out rather than guessed at. The actual request of the question, a pointer to
the literature, cannot be stated in Lean.
-/

namespace OMA.S_mo_74679

theorem main : ∃ C : ℝ, ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc a b) →
    ∀ q : ℕ, 0 < q →
      |(∑ k ∈ (Finset.Ioc ⌊a⌋ ⌊b⌋).filter (fun k : ℤ => Int.gcd k q = 1), f (k : ℝ)) -
          (Nat.totient q : ℝ) / q * ∫ x in a..b, f x| ≤
        C * ((Nat.divisors q).card : ℝ) *
          (sSup ((fun x => |f x|) '' Set.Icc a b) +
            ∫ x in a..b, |derivWithin f (Set.Icc a b) x|) := by
  sorry

end OMA.S_mo_74679
