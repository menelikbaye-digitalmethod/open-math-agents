import Mathlib

/-!
# OEIS A391282: primitive e-semiproper perfect numbers

Source: https://oeis.org/A391282
Credit: Sudharsan Rajendiran

A391282 lists the powerful numbers `k` whose sum of exponential semiproper divisors (A323309) is
`2k`; the known terms are 36, 1800, 2700, 238492800 and one more. The entry conjectures
`a(n) = A064549(A002827(n))`, where A002827 lists the unitary perfect numbers (6, 60, 90, 87360, ...)
in increasing order and `A064549(m) = m * rad(m)`.

Conventions: an exponential semiproper divisor of `k` is a divisor `d` with `rad(d) = rad(k)` and
`gcd(d / rad(k), k / d) = 1`, where `rad(m) = ∏_{p ∣ m} p` (A323309). A unitary divisor of `m` is a
divisor `d` with `gcd(d, m / d) = 1`; `m > 0` is unitary perfect when the sum of its unitary divisors
is `2m`. Powerful means every prime factor occurs at least squared. Both sequences are enumerated
with `Nat.nth` (index 0 is the first term). If either set is finite, `Nat.nth` gives `0` past its
size, so the identity for all indices also says that both sets have the same size.
-/

namespace OMA.S_oeis_a391282

/-- The squarefree kernel `rad m = ∏_{p ∣ m} p` (A007947). -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- A323309(k): the sum of the exponential semiproper divisors of `k`. -/
def eSemiproperSigma (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors.filter (fun d => rad d = rad k ∧ Nat.gcd (d / rad k) (k / d) = 1), d

/-- `k` is powerful: every prime dividing `k` divides it at least squared. -/
def Powerful (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k

/-- `k` is a term of A391282 (a primitive e-semiproper perfect number). -/
def IsTerm (k : ℕ) : Prop := 0 < k ∧ Powerful k ∧ eSemiproperSigma k = 2 * k

/-- `m` is a unitary perfect number (a term of A002827). -/
def UnitaryPerfect (m : ℕ) : Prop :=
  0 < m ∧ ∑ d ∈ m.divisors.filter (fun d => Nat.gcd d (m / d) = 1), d = 2 * m

theorem main :
    ∀ n : ℕ, Nat.nth IsTerm n = Nat.nth UnitaryPerfect n * rad (Nat.nth UnitaryPerfect n) := by
  sorry

end OMA.S_oeis_a391282
