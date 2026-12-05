import Mathlib

/-!
# A218622: A183161 modulo 4 never takes the value 3

Source: https://oeis.org/A218622
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Nov 03 2012), as listed in the entry.

A218622 (offset 0): a(n) = A183161(n) (mod 4), n >= 0; data 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 0, ...

A183161 (offset 0) is defined by the convolution
Sum_{k=0..n} A183161(n-k)*A183161(k) = Sum_{k=0..n} C(n+k,n-k)*C(2*n-k,k) = A183160(n),
with A183161(0) = 1; data 1, 1, 5, 26, 145, 841, 5006, ...

Conjecture (Paul D. Hanna, Nov 03 2012): a(n) never equals 3.

Formalization: `A183160 n` is the sum above. The convolution identity determines A183161(0) only up
to sign and then every later term from the earlier ones (2*A183161(0)*A183161(n) = A183160(n) - ...),
so `main` quantifies over every integer sequence A with A(0) = 1 and the convolution identity for
all n ≥ 0 (the listed data show that one exists). `a A n` is A(n) mod 4, a residue in 0..3, and
`main` states a(n) ≠ 3 for every n ≥ 0.
-/

namespace OMA.S_oeis_a218622

/-- A183160(n) = Sum_{k=0..n} C(n+k, n-k) C(2n-k, k). -/
def A183160 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose (n + k) (n - k) * Nat.choose (2 * n - k) k

/-- A218622(n) = A183161(n) mod 4, for a sequence A standing for A183161. -/
def a (A : ℕ → ℤ) (n : ℕ) : ℤ := A n % 4

/-- Hanna's conjecture: A183161(n) mod 4 never equals 3. -/
theorem main : ∀ A : ℕ → ℤ, A 0 = 1 →
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), A (n - k) * A k = (A183160 n : ℤ)) →
    ∀ n : ℕ, a A n ≠ 3 := by
  sorry

end OMA.S_oeis_a218622
