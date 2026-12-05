import Mathlib

/-!
# A251417: Lengths of runs of identical terms in A251416.

Source: https://oeis.org/A251417
Credit: @K0-3A

The sequences involved (all with OEIS offset 1):
* A098550, the Yellowstone permutation: `A098550(n) = n` for `n ≤ 3`; for `n > 3`, `A098550(n)` is
  the smallest number not occurring earlier that has a common factor with `A098550(n-2)` but none
  with `A098550(n-1)` (data `1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, ...`).
* A251416(n) = the smallest number not in `{A098550(1), ..., A098550(n)}`
  (data `2, 3, 4, 5, 5, 5, 5, 5, 6, 7, ...`; `A251416(30) = 18`, `A251416(31) = 19`).
* A251417(n) = the length of the `n`-th run of identical consecutive terms of A251416
  (N. J. A. Sloane, Dec 03 2014; data `1, 1, 1, 5, 1, 5, 1, 6, 1, 7, 1, 12, 8, 10, 1, 17, 8, 1, 13,
  13, ...`).
* A251239(k) = the `k`-th index `i` with `A098550(i)` prime (data `2, 3, 9, 15, 22, 23, 30, 43, ...`),
  and A247253(n) = A251239(n+1) - A251239(n), its first differences (R. Zumkeller, Dec 02 2014;
  data `1, 6, 6, 7, 1, 7, 13, 8, 10, 1, ...`).

The entry A251417 records two conjectures, both stated here, as a conjunction:
1. "It appears (conjecture) that a(n)>1 for n>18." (Alexander R. Povolotsky, Dec 07 2014)
2. "Conjecture: a(n) = A247253(n-5) for n>12." (Reinhard Zumkeller, Dec 07 2014; the entry A247253
   records the same identity as its Conjecture 4, `A247253(n) = A251417(n+5)` for `n > 7`.)

The third sentence of the desk text, "The previous conjecture is equivalent to the statement that
A251416(n) lists all primes and only primes after a(30)=18." (M. F. Hasler, Dec 08 2014), is a
remark that Conjecture 2 is equivalent to Bradley Klee's conjecture on A251416 (stated separately in
`statements/oeis-a251416.lean`), not a further conjecture, so it is not part of `main`. Both
conjectures are still open: primes are known to occur in A098550 (it is a permutation, Applegate,
Havermann, Selcoe, Shevelev, Sloane and Zumkeller, J. Integer Seq. 2015), but not known to occur in
increasing order.

Conventions.
* `next`, `terms`, `yellowstone` and `missing` are copied from the merged statements
  `statements/oeis-a251411.lean` and `statements/oeis-a251416.lean`: `terms k` lists the first
  `k + 3` terms of A098550, newest first; `yellowstone n = A098550(n)` for `n ≥ 1`
  (`yellowstone 0 = 0`, outside the offset); `missing n = A251416(n)`, the least positive integer
  not among `A098550(1), ..., A098550(n)` (`sInf` of a nonempty set, since only finitely many
  values are excluded).
* Runs: `runStart 0 = 1` and `runStart k` is the least index after `runStart (k-1)` where A251416
  takes a value different from `A251416(runStart (k-1))`, so the `n`-th run (`n ≥ 1`) occupies
  the indices `runStart (n-1), ..., runStart n - 1`, and `a n = runStart n - runStart (n - 1)` is
  `A251417(n)`. This is the length of a maximal block of identical consecutive terms. Every run is
  finite because A098550 is a permutation, so A251416 is unbounded; if some run were infinite,
  `sInf ∅ = 0` would make the later values `0` and Conjecture 1 false.
* `primeIndex k = A251239(k)` for `k ≥ 1`, the `(k-1)`-th (from `0`) element of the set of indices
  `i ≥ 1` with `A098550(i)` prime (`Nat.nth`), and `a247253 n = A251239(n+1) - A251239(n)`. That
  set is infinite (every prime occurs in A098550), so `primeIndex` is strictly increasing and the
  natural-number subtraction is the true difference.
* Numerical check: a Python transcription of these definitions reproduces the listed data of
  A098550 (first 40 terms), A251416, A251239 (55 terms), A247253 (74 terms) and A251417 (65 terms);
  from 20000 terms of A098550 it finds that `A251417(n) ≤ 1` only for
  `n = 1, 2, 3, 5, 7, 9, 11, 15, 18`, and that `A251417(n) = A247253(n-5)` for `13 ≤ n ≤ 1170`
  (it fails at `n = 12`: `12 ≠ 13`).
-/

namespace OMA.S_oeis_a251417

/-- The next Yellowstone term after the list `L` (newest first): the least positive `m` not in `L`
with `gcd(m, L[0]) = 1` and `gcd(m, L[1]) > 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd m (L.getD 0 0) = 1 ∧ 1 < Nat.gcd m (L.getD 1 0)}

/-- The first `k + 3` terms of A098550, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A098550(n), the Yellowstone permutation, for `n ≥ 1` (`yellowstone 0 = 0` is a placeholder). -/
noncomputable def yellowstone (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- A251416(n): the smallest positive integer not among `A098550(1), ..., A098550(n)`. -/
noncomputable def missing (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ i ∈ Finset.Icc 1 n, yellowstone i ≠ m}

/-- `runStart k` is the index at which the `(k+1)`-st run of identical terms of A251416 begins. -/
noncomputable def runStart : ℕ → ℕ
  | 0 => 1
  | k + 1 => sInf {i : ℕ | runStart k < i ∧ missing i ≠ missing (runStart k)}

/-- A251417(n) for `n ≥ 1`: the length of the `n`-th run of identical terms of A251416
(`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  runStart n - runStart (n - 1)

/-- A251239(k) for `k ≥ 1`: the `k`-th index `i ≥ 1` such that `A098550(i)` is prime. -/
noncomputable def primeIndex (k : ℕ) : ℕ :=
  Nat.nth (fun i => 0 < i ∧ (yellowstone i).Prime) (k - 1)

/-- A247253(n) = A251239(n+1) - A251239(n) for `n ≥ 1`. -/
noncomputable def a247253 (n : ℕ) : ℕ :=
  primeIndex (n + 1) - primeIndex n

theorem main :
    (∀ n : ℕ, 18 < n → 1 < a n) ∧
    (∀ n : ℕ, 12 < n → a n = a247253 (n - 5)) := by
  sorry

end OMA.S_oeis_a251417
