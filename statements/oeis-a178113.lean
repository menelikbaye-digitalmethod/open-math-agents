import Mathlib

/-!
# A178113: Transform of C(n+1,floor((n+1)/2)) by A178112

Source: https://oeis.org/A178113
Author of the entry: Paul Barry, May 20 2010.

Conjecture (from the entry, formula section): "Conjecture: a(2*n) = A005773(n+1),
a(2*n+1) = 2*a(2*n). - Jason Yuen, Feb 09 2025"

Formalization notes.
* Offset 0. `T n k` is the triangle A178112,
  T(n,k) = C(floor(n/2),floor(k/2))*(1+(-1)^(n-k))/2 for 0 ≤ k ≤ n, and 0 for k > n;
  the factor (1+(-1)^(n-k))/2 is 1 when n-k is even and 0 otherwise.
* `b n = C(n+1, floor((n+1)/2))`.
* Which way the transform goes: the entry's own formula
  a(n) = Sum_{k=0..n} T(n,k)*C(k+1,floor((k+1)/2)) is annotated there by R. J. Mathar
  ("The formula seems to generate A026392, not these terms"), and indeed it gives
  1, 2, 4, 8, 17, 34, ... The data 1, 2, 2, 4, 5, 10, 13, 26, 35, 70, ... of the entry,
  on which the conjecture is based, is the sequence whose transform by A178112 is b,
  that is, Sum_{k=0..n} T(n,k)*a(k) = b(n) for all n (equivalently, the transform of b
  by the inverse triangle A178111). Since T(n,n) = 1 this is the recursion
  a(n) = b(n) - Sum_{k<n} T(n,k)*a(k), which is the definition of `a` below.
  It reproduces the data (checked on the first 14 terms).
* `A005773` uses the formula of that entry (Paul Barry, Jun 22 2004):
  A005773(0) = 1, A005773(n+1) = Sum_{k=0..n} (-1)^(n+k)*C(n,k)*C(2*k+1,k+1).
* Both parts of the conjecture are stated for every n ≥ 0.
-/

namespace OMA.S_oeis_a178113

/-- The triangle A178112. -/
def T (n k : ℕ) : ℤ := if k ≤ n ∧ (n + k) % 2 = 0 then (Nat.choose (n / 2) (k / 2) : ℤ) else 0

/-- The sequence being transformed: C(n+1, floor((n+1)/2)). -/
def b (n : ℕ) : ℤ := (Nat.choose (n + 1) ((n + 1) / 2) : ℤ)

/-- A178113: the sequence with Sum_{k=0..n} T(n,k)*a(k) = b(n). -/
def a (n : ℕ) : ℤ := b n - ∑ k : Fin n, T n k * a k

/-- A005773, by the formula a(n+1) = Sum_{k=0..n} (-1)^(n+k)*C(n,k)*C(2k+1,k+1). -/
def A005773 : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1),
      (-1) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose (2 * k + 1) (k + 1) : ℤ)

theorem main : ∀ n : ℕ, a (2 * n) = A005773 (n + 1) ∧ a (2 * n + 1) = 2 * a (2 * n) := by
  sorry

end OMA.S_oeis_a178113
