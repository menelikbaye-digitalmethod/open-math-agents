import Mathlib

/-!
# A229878: cyclic orderings of the quadratic residues modulo a prime

Source: https://oeis.org/A229878 (comment by Zhi-Wei Sun, Oct 02 2013)
Credit: @trnorga

A229878 (offset 3) counts the undirected circular permutations `tau` of
`1, ..., (p_n - 1) / 2` such that the cyclic sums of consecutive squares
`tau(1)^2 + tau(2)^2, tau(2)^2 + tau(3)^2, ..., tau((p_n - 1)/2)^2 + tau(1)^2`
give all the `(p_n - 1)/2` quadratic residues modulo `p_n`, where `p_n` is the
`n`-th prime.  Its data are 0, 0, 1, 0, 1, 2, 2, 88, 47, 4908, ... for
`p = 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, ...`.

Conjecture (OEIS comment): `a(n) > 0` for all `n > 6`.  In the author's own
restatement, quoted verbatim from the entry: for any prime `p = 2*n + 1 > 13`,
there is a circular permutation `a_1, ..., a_n` of the `n` quadratic residues
modulo `p` such that `a_1 + a_2, a_2 + a_3, ..., a_{n-1} + a_n, a_n + a_1` give
all the `n` quadratic residues modulo `p`.

The two formulations agree: `x` mapped to `x^2` is a bijection from
`1, ..., (p-1)/2` onto the nonzero residues modulo `p`, and `tau(i)^2 + tau(j)^2`
is the sum of the corresponding residues.  The statement below uses the
restatement, which speaks of the residues themselves.  Only the existence of one
ordering is at issue, so the undirected quotient (identifying a circular
permutation with its reverse) does not enter.

Conventions: `qres p` is the set of nonzero squares in `ZMod p`; the index type
is `ZMod ((p - 1) / 2)`, so `f i + f (i + 1)` is the sum of `f i` and its cyclic
successor.  `13 < p` is the hypothesis `p > 13` of the conjecture.  The last
condition says that the cyclic sums are exactly the nonzero quadratic residues:
each of them is such a sum, and each such residue occurs as one.
-/

namespace OMA.S_oeis_a229878

/-- The set of nonzero quadratic residues modulo `p`. -/
def qres (p : ℕ) : Finset (ZMod p) :=
  ((Finset.range p).image fun a : ℕ => (a : ZMod p) ^ 2).erase 0

theorem main : ∀ p : ℕ, p.Prime → 13 < p →
    ∃ f : ZMod ((p - 1) / 2) → ZMod p,
      Function.Injective f ∧
        (∀ i, f i ∈ qres p) ∧
        (∀ x : ZMod p, x ∈ qres p ↔ ∃ i, f i + f (i + 1) = x) := by
  sorry

end OMA.S_oeis_a229878
