import Mathlib

/-!
# A389142: Lower (1/3)-midsequence of square numbers and triangular numbers; see Comments.

Source: https://oeis.org/A389142
Credit: @kristianstoyl

Comment of A389142 (Clark Kimberling, the author of the entry, Sep 24 2025), verbatim:
  Suppose that s = (s(n)) and t = (t(n)) are sequences of numbers and r > 0. The lower
  (r)-midsequence of s and t is given by u = floor(r*(s + t)); the upper r-midsequence of s and t
  is given by v = ceiling(r*(s + t)). If s and t are linearly recurrent and r is rational, then u
  and v are linearly recurrent. Conjecture: a(n+2) = A111097(n+2) for n>=0.

The sequences involved.
* A389142 (offset 0, data 0, 0, 2, 5, 8, 13, 19, 25, 33, 42, 51, 62, 74, 86, 100, ...): here
  s(n) = n^2 (A000290), t(n) = n*(n+1)/2 (A000217) and r = 1/3, so
  a(n) = floor((1/3) * (n^2 + n*(n+1)/2)). The floor is taken in the rationals, as in the entry.
* A111097 (offset 1, data 1, 2, 5, 8, 13, 19, 25, 33, 42, 51, 62, 74, 86, 100, ...): Maximum
  likelihood of the number of distinguishable marbles in an urn if repeated random sampling of
  one marble with replacement yields n different marbles before the first repeated marble.

Formalisation of A111097. With N equally likely marbles, the probability that the first n draws
are pairwise different and draw number n + 1 repeats one of them is
  (N/N) * ((N-1)/N) * ... * ((N-n+1)/N) * (n/N) = n * N*(N-1)*...*(N-n+1) / N^(n+1),
which is `likelihood n N` below (`N.descFactorial n` is the falling factorial; it is 0 for
N < n). A111097(n) is the positive N that maximises this probability, taken to be the least one
if there were several; the value at 0 is a placeholder that is never used. This is the
definition used by the statement of the conjectures in A111097 itself
(statements/oeis-a111097.lean).

The conjecture is stated for every n >= 0 exactly as written: a(n+2) = A111097(n+2). The two
entries differ at index 1 (a(1) = 0 and A111097(1) = 1), which is why the conjecture starts at
index 2; A111097 has no term of index 0. There is no natural subtraction.

Data check. `a` below reproduces all 54 DATA terms of A389142 (n = 0..53, evaluated in Lean).
For A111097, an exact rational search over all urn sizes 1 <= N < 3*n^2 + 60 found a unique
maximiser of the likelihood for each n = 1..53, equal to the DATA term of A111097 (all 53 terms).
The conjectured equality was confirmed on the DATA for n + 2 = 2..53.
-/

namespace OMA.S_oeis_a389142

/-- A389142(n), offset 0: the lower (1/3)-midsequence floor(r * (s(n) + t(n))) of the squares
s(n) = n^2 and the triangular numbers t(n) = n*(n+1)/2, with r = 1/3. -/
def a (n : ℕ) : ℕ := ⌊(1 / 3 : ℚ) * ((n : ℚ) ^ 2 + (n : ℚ) * ((n : ℚ) + 1) / 2)⌋₊

/-- The probability, for an urn with N equally likely marbles, that n draws with replacement
give n different marbles and the next draw repeats one of them. -/
def likelihood (n N : ℕ) : ℚ :=
  (n : ℚ) * (N.descFactorial n : ℚ) / (N : ℚ) ^ (n + 1)

/-- A111097(n), offset 1: the (least) positive urn size N that maximises `likelihood n N`. -/
noncomputable def A111097 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    sInf {N : ℕ | 0 < N ∧ ∀ K : ℕ, 0 < K → likelihood n K ≤ likelihood n N}

/-- The conjecture: a(n+2) = A111097(n+2) for n >= 0. -/
theorem main : ∀ n : ℕ, a (n + 2) = A111097 (n + 2) := by
  sorry

end OMA.S_oeis_a389142
