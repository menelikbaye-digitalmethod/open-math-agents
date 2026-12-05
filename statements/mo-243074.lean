import Mathlib

/-!
# Approximate unit in C*-algebra with additional properties

Source: https://mathoverflow.net/questions/243074
Credit: @xor2k

The question (MathOverflow 243074) reads, in full:
  In the book K-Theory and C*-Algebras: A Friendly Approach by Niels Wegge-Olsen I came across the
  following notion: in Lemma 16.4 authors assume that the C*-algebra A possess '(commuting)
  approximate unit (a_n)_n so that a_{n+1} a_n = a_n'. In the next lemma the only assumption about
  A is that A is sigma-unital, which means that there is some countable approximate unit. However
  the authors claim that in this case we may assume that this approximate unit is as above.
  Why we can assume that this approximate unit have this additional property (having assumed that
  A is just sigma-unital?

What is stated: the claim of the book that the asker cannot justify. Every sigma-unital C*-algebra
A has an approximate unit (a_n), indexed by the natural numbers, whose members commute with each
other and satisfy a_{n+1} a_n = a_n for all n. The question asks why this holds; the claim is
true, and `main` is the claim.

Reading choices.
* C*-algebra: a complex C*-algebra, not assumed unital (`NonUnitalCStarAlgebra A`; a unital one
  is an instance), in any universe. The order on A is the usual order of a C*-algebra: the
  hypothesis `StarOrderedRing A` forces `a ≤ b` to mean that `b - a` is a positive element.
* sigma-unital: the post defines it, 'there is some countable approximate unit'. The hypothesis of
  `main` is the weakest form of this: there is a sequence `e : ℕ → A` such that `e n * x` and
  `x * e n` tend to `x` for every `x`, which is Mathlib's `Filter.IsApproximateUnit` for the
  filter `Filter.map e Filter.atTop` of tails of the sequence. Nothing else is required of `e`
  (not positive, not bounded, not increasing), so the hypothesis is implied by every reading of
  'countable approximate unit': an approximate unit in the sense of the C*-literature (an
  increasing net of positive elements of norm at most 1) with a countable directed index set has
  a cofinal increasing sequence of indices, and along it one gets such a sequence `e`.
* The approximate unit of the conclusion is taken in the strong sense of the C*-literature, so
  that it is an approximate unit under every reading: a sequence `a : ℕ → A` with
  `a n * x → x` and `x * a n → x` for every `x` (`Filter.IsApproximateUnit`), with every `a n`
  positive (`0 ≤ a n`) and of norm at most 1, and increasing (`Monotone a`). In particular
  `Filter.map a Filter.atTop` is a `Filter.IsIncreasingApproximateUnit` in the sense of Mathlib.
  The post does not restate the definition of the book; positivity, the norm bound and
  monotonicity are the usual parts of the definition of an approximate unit of a C*-algebra and
  are not extra claims.
* commuting: `a m * a n = a n * a m` for all `m`, `n`.
* The additional property is stated literally: `a (n + 1) * a n = a n` for all `n`.

Where it is settled: the page has no answer in the public data dump of April 2024 (later answers
and edits were not seen). The proof is the standard one: with a strictly positive element
h = sum of u_n u_n^* for suitable positive multiples u_n of e_n, put a_k = f_k(h) by the
continuous functional calculus, f_k continuous on the reals, 0 up to (1/2)^(k+1) and 1 from
(1/2)^k on.
-/

namespace OMA.S_mo_243074

universe u

/-- Every sigma-unital C*-algebra has a sequential approximate unit of positive contractions
that is increasing, commuting, and satisfies `a (n + 1) * a n = a n`. -/
theorem main : ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A],
    (∃ e : ℕ → A, (Filter.map e Filter.atTop).IsApproximateUnit) →
    ∃ a : ℕ → A, (Filter.map a Filter.atTop).IsApproximateUnit ∧
      (∀ n, 0 ≤ a n) ∧ (∀ n, ‖a n‖ ≤ 1) ∧ Monotone a ∧
      (∀ m n, a m * a n = a n * a m) ∧ ∀ n, a (n + 1) * a n = a n := by
  sorry

end OMA.S_mo_243074
