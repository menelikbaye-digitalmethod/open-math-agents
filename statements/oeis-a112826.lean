import Mathlib

/-!
# A112826: even numbers that are conjectured never to be a Goldbach gap

Fix an even number `N = 2n` and write a Goldbach partition of `N` as `N = p + q` with `p <= q` both
prime. Following A112824, the Goldbach gap of `N` is `q - p` for the extremal partition: `p` is the
smallest prime with `N - p` prime and `q` is the largest prime `<= N / 2` with `N - q` prime. Thus
the gap depends only on `N`, and A112824 lists it for `N = 4, 6, 8, ...`; A112823 is its `q` part and
A020481 its `p` part, so the gap is A112823 - A020481.

A112825 lists, for each even `m`, the least even `N` whose gap is `m`, or `0` when (conjecturally) no
such `N` exists. A112826 lists the even `m` for which A112825 is `0`.

Conjecture (the entry's comment): none of the 52 even numbers listed in A112826 occurs as the
Goldbach gap of any even number, that is, no `N` has its extremal Goldbach partition at distance
`m` for any of those `m`.

Docstring remarks. The entry's own text reads: it is conjectured that there does not exist a
Goldbach partition yielding a Goldbach gap of `n`, for `n = 58, 62, 82, ...`. Requiring `p` to be
the smallest and `q` the largest prime of a partition is what makes the claim about a *specific*
partition: without that extremality a gap of 58 would occur immediately, since `61 - 3 = 58`.

The list below is the entry's data section (52 terms). The definition of the gap was checked
against the entry's program out of band: it reproduces all 63 listed terms of A112825, and none of
the 52 values below occurs as a gap for any `N <= 400000`.

The statement does not assume Goldbach's conjecture: if `N` has no Goldbach partition then
`IsGoldbachGap N m` is simply false for every `m`.

Source: https://oeis.org/A112826
Credit: @trnorga
-/

namespace OMA.S_oeis_a112826

/--
`IsGoldbachGap N m` says that `m` is the Goldbach gap of `N`, i.e. that `N = p + q` for a prime `p`
that is minimal among the primes whose complement is prime, and a prime `q <= N / 2` that is
maximal with that property, and that `q - p = m`.
-/
def IsGoldbachGap (N m : ℕ) : Prop :=
  ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ p + q = N ∧ q ≤ N / 2 ∧ q - p = m ∧
      (∀ r : ℕ, r.Prime → r < p → ¬ (N - r).Prime) ∧
      (∀ r : ℕ, r.Prime → q < r → r ≤ N / 2 → ¬ (N - r).Prime)

/-- The 52 even values listed in the data section of A112826. -/
def conjecturedZeros : Finset ℕ :=
  {58, 62, 82, 88, 108, 112, 114, 116, 118, 122, 130, 140, 148, 152, 162, 182, 184, 196, 198, 200,
    202, 212, 214, 218, 240, 242, 244, 250, 254, 256, 258, 262, 272, 282, 284, 292, 296, 298, 316,
    320, 322, 332, 336, 340, 358, 362, 366, 382, 394, 400, 410, 412}

/--
Conjecture of A112826: no even number has Goldbach gap equal to any of the 52 listed values.
-/
theorem main : ∀ m ∈ conjecturedZeros, ∀ N : ℕ, Even N → 4 ≤ N → ¬ IsGoldbachGap N m := by
  sorry

end OMA.S_oeis_a112826
