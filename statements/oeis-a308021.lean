import Mathlib

/-!
# A308021: Start at n=1. Fill in a(n) with a value d > 0 not used earlier such that n-d or n+d is the smallest possible index not visited earlier, then continue with that index.

Source: https://oeis.org/A308021
Credit: @K0-3A

The entry (Eric Angelini and Jean-Marc Falcoz, May 09 2019; name suggested by M. F. Hasler) defines
a walk on the indices `1, 2, 3, ...`: start at index `n = 1`; at the current index `n`, fill in
`a(n)` with a value `d > 0` that is not already a value `a(i)`, chosen so that `n - d` or `n + d` is
the smallest possible index not visited earlier; then move to that index and repeat. Offset 1, data
`1, 2, 5, 3, 7, 10, 4, 6, 12, 15, 17, 8, 20, 9, ...`. The conjecture is the comment of M. F. Hasler,
May 10 2019:

  Conjectured to be a permutation of the positive integers.

(Rémy Sigrist and N. J. A. Sloane, May 13 2019, note that the indices visited are
`R(1), R(2), ... = A081145`, the Slater-Vélez permutation, with `a(R(t)) = |R(t+1) - R(t)|`, so that
the conjecture is equivalent to Slater and Vélez's conjecture that the absolute first differences of
A081145 are a permutation of the positive integers; that one is `statements/oeis-a081145.lean`.
Here the walk is stated directly from the name.)

Conventions.
* `R t` (`t ≥ 1`) is the index where the walk stands at step `t`, so `R 1 = 1`, and `a (R t)` is the
  value filled in there. At step `t` the indices visited earlier are `R 1, ..., R t` (the current
  index too, so the walk always moves) and the values used earlier are `a (R 1), ..., a (R (t-1))`.
* "The smallest possible index" is the least positive `m`, not visited earlier, with `m = n - d` or
  `m = n + d` for some `d > 0` not used earlier, as in the example ("the leftmost possible empty
  cell"), in Hasler's comment and in his PARI program; `a(n)` is that `d`. As `d = |m - n|` is fixed
  by `m`, there are no ties. `m = n - d` is written `m + d = n`, to stay in `ℕ`.
* `Walk R a` says that `R` and `a` follow this procedure at every step `t ≥ 1`. It can always be
  followed (the index `R t + M + 1` qualifies, `M` being the largest index visited or value used so
  far), and by induction on `t` it determines every `R t` and every `a (R t)`. `main` quantifies over all
  such `R` and `a`; `a` is unconstrained at an index that is never visited.
* "Permutation of the positive integers" is `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`. This needs `a(n)`
  to be defined for every `n ≥ 1`, i.e. every index to be visited, which is the first conjunct. That
  part is known (it says that A081145 is a permutation, proved by Slater and Vélez in 1977, as the
  Sigrist-Sloane comment recalls), and the second conjunct implies it anyway, since `a` is arbitrary
  at an unvisited index. Positivity and injectivity of `a` hold by construction (A308049: "A308021 is
  by definition injective"); the open content is that every positive integer is a value of `a`.
* Numerical check: a Python transcription of `Walk` reproduces the 83 listed terms of A308021, agrees
  with Hasler's PARI program on `n ≤ 300`, gives the Sigrist-Sloane example `R(10) = 20`,
  `R(11) = 6`, `a(20) = 14`, and its inverse reproduces the 50 listed terms of A308049.
-/

namespace OMA.S_oeis_a308021

/-- Step `t ≥ 1` of the walk. The walk stands at index `R t`; the indices visited earlier are
`R 1, ..., R t` and the values used earlier are `a (R 1), ..., a (R (t - 1))`. The next index
`R (t + 1)` is the smallest positive index, not visited earlier, equal to `R t - d` or `R t + d` for
some `d > 0` not used earlier, and `a (R t)` is filled in with such a `d` (namely
`|R (t + 1) - R t|`). -/
def Step (R a : ℕ → ℕ) (t : ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ (∀ i, 1 ≤ i → i ≤ t → R i ≠ m) ∧
      ∃ d, 0 < d ∧ (∀ k, 1 ≤ k → k < t → a (R k) ≠ d) ∧ (m + d = R t ∨ m = R t + d)}
    (R (t + 1)) ∧
  0 < a (R t) ∧ (∀ k, 1 ≤ k → k < t → a (R k) ≠ a (R t)) ∧
    (R (t + 1) + a (R t) = R t ∨ R (t + 1) = R t + a (R t))

/-- `R` and `a` follow the procedure of A308021: start at index `1` and perform every step. -/
def Walk (R a : ℕ → ℕ) : Prop :=
  R 1 = 1 ∧ ∀ t, 1 ≤ t → Step R a t

/-- Conjecture in OEIS A308021 (M. F. Hasler): the sequence is a permutation of the positive
integers. Every index `n ≥ 1` is visited, so `a(n)` is defined, and `a` maps the positive integers
bijectively onto the positive integers. -/
theorem main :
    ∀ R a : ℕ → ℕ, Walk R a →
      (∀ n, 1 ≤ n → ∃ t, 1 ≤ t ∧ R t = n) ∧
        Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a308021
