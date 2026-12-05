import Mathlib

/-!
# OEIS A374404: a greedy sequence whose consecutive triples have primorial radical

Source: https://oeis.org/A374404 (David James Sycamore and Michael De Vlieger, Jul 2024)
Credit: @rantech-za

`a(1) = 1`, `a(2) = 2`. For `n > 2` let `i = a(n-2)` and `j = a(n-1)`.

* If `rad(i j)` is a primorial number `A002110(t)`, then `a(n)` is the least novel `k`
  (positive, not among the earlier terms) that is divisible by `prime(t+1)` and such that
  `rad(i j k)` is a primorial number.
* Otherwise `a(n)` is the least novel `k` with `rad(i j k) = A002110(s)`, where `prime(s)` is the
  greatest prime factor of `i j`, that is, the smallest primorial number divisible by `rad(i j)`.

The entry conjectures that the sequence is a permutation of the positive integers, with the
primes appearing in increasing order. We state that `a` maps `{n | n ≥ 1}` bijectively onto
`{m | m ≥ 1}`, and that a prime term is smaller than every later prime term.

Which rule: in the primorial case the NAME literally asks for `rad(i j k) = A002110(t+1)`, but
DATA and the b-file (n = 1..10000) disagree with that reading from `a(63) = 143` on
(with `a(61) = 80`, `a(62) = 147` the literal rule gives 154). The DATA, the b-file and the computations behind the
conjecture come from the entry's Mathematica program, which
in the primorial case takes the least novel multiple of `prime(t+1)` whose product with `i j` has
any primorial radical. We follow that program, since it is what the conjecture was fitted to;
a Python port of this rule reproduces the whole b-file (n = 1..10000). In the other case NAME and program agree.

Conventions: `rad n = ∏ p ∈ n.primeFactors, p`; the primorial numbers A002110 are exactly the
values of Mathlib's `primorial` (product of the primes `≤ m`). When `rad(i j) = A002110(t)`,
`prime(t+1)` is the least prime not dividing `i j`. The terms are kept as a list, newest first;
`a 0 = 0` is a placeholder outside the offset.
-/

namespace OMA.S_oeis_a374404

/-- The squarefree kernel `rad n`, the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `r` is a primorial number (a term of A002110). -/
def IsPrimorial (r : ℕ) : Prop := ∃ m : ℕ, primorial m = r

open Classical in
/-- The term following the earlier terms `l` (listed newest first), where `i = l[1]`, `j = l[0]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if IsPrimorial (rad (l.getD 1 0 * l.getD 0 0)) then
    sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
      sInf {q : ℕ | q.Prime ∧ ¬ q ∣ l.getD 1 0 * l.getD 0 0} ∣ k ∧
      IsPrimorial (rad (l.getD 1 0 * l.getD 0 0 * k))}
  else
    sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
      rad (l.getD 1 0 * l.getD 0 0 * k) =
        sInf {P : ℕ | IsPrimorial P ∧ rad (l.getD 1 0 * l.getD 0 0) ∣ P}}

/-- The first `k + 2` terms of A374404, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A374404(n) for `n ≥ 1` (`a 0 = 0` is a placeholder outside the offset). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    (∀ i j : ℕ, 0 < i → i < j → (a i).Prime → (a j).Prime → a i < a j) := by
  sorry

end OMA.S_oeis_a374404
