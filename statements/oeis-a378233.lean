import Mathlib

/-!
# OEIS A378233: least novel multiple of a prime determined by the kernel of i*j

Source: https://oeis.org/A378233
Credit: Sudharsan Rajendiran

A378233: `a(1) = 1`, `a(2) = 2`; let `i = a(n-2)`, `j = a(n-1)`. For `n > 2`, if `i*j` is a term of
A055932 (numbers whose squarefree kernel is a primorial, i.e. divisible by every prime not exceeding
their greatest prime factor), `a(n)` is the least novel multiple of the smallest prime which does not
divide `i*j`. Otherwise `a(n)` is the least novel multiple of the greatest prime `< gpf(i*j)` which
does not divide `i*j`.

The OEIS entry conjectures that the sequence is a
permutation of the positive integers with the primes in order, and that prime powers (of the same
prime) and, more generally, numbers that share the same squarefree kernel also appear in order. We
state: `Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`; for `1 ≤ m < n` with `a m`, `a n` prime, `a m < a n`;
and for `1 ≤ m < n` with `rad (a m) = rad (a n)`, `a m < a n` (this includes powers of one prime).

Conventions: `x ∈ A055932` is `∀ p q prime, p ≤ q → q ∣ x → p ∣ x`; `gpf x` is the largest prime
factor. `terms k = [a(k+2), ..., a(1)]` (newest first), `terms 0 = [2, 1]`; novel means positive and
not among the previous terms; least elements are `sInf`, the greatest prime is `sSup` of a finite
nonempty set. `a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a378233

/-- `x` has primorial squarefree kernel (A055932). -/
def PrimorialKernel (x : ℕ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → q ∣ x → p ∣ x

/-- The squarefree kernel of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The greatest prime factor of `x`. -/
def gpf (x : ℕ) : ℕ := x.primeFactors.sup id

open Classical in
/-- The prime whose least novel multiple is the next term, for `x = i * j`. -/
noncomputable def thePrime (x : ℕ) : ℕ :=
  if PrimorialKernel x then sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}
  else sSup {p : ℕ | p.Prime ∧ p < gpf x ∧ ¬ p ∣ x}

/-- The next term after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ thePrime (l.getD 1 0 * l.getD 0 0) ∣ m}

/-- `terms k = [a(k+2), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A378233(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      (∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n) ∧
        (∀ m n : ℕ, 1 ≤ m → m < n → rad (a m) = rad (a n) → a m < a n) := by
  sorry

end OMA.S_oeis_a378233
