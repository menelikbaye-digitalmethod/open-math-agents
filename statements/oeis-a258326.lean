import Mathlib

/-!
# OEIS A258326 versus A073271

Source: https://oeis.org/A258326

Credit: @max-otc

Conjecture: except for a(3)=8 and a(8)=24, A258326 coincides with A073271.
Conventions: both sequences have offset 1, and prime(k) is `Nat.nth Nat.Prime (k-1)`. The claim is for all n ≥ 1 with n ≠ 3 and n ≠ 8.
A258326 is defined over ℤ. Its value at index 0 is an unused placeholder.
-/

namespace OMA.S_oeis_a258326

/-- The k-th prime, with prime(1) = 2. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A258326: a(1)=3, a(n) = a(n-1) + prime(n+2) - 2*prime(n+1) + 2*prime(n) - prime(n-1) for n>1.
The value at 0 is an unused placeholder. -/
noncomputable def a : ℕ → ℤ
  | 0 => 0
  | 1 => 3
  | (n + 2) => a (n + 1) + (pr (n + 4) : ℤ) - 2 * (pr (n + 3) : ℤ) + 2 * (pr (n + 2) : ℤ) - (pr (n + 1) : ℤ)

/-- A073271: a(n) = floor(prime(n) * prime(n+2) / prime(n+1)). -/
noncomputable def b (n : ℕ) : ℕ := pr n * pr (n + 2) / pr (n + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 3 → n ≠ 8 → a n = (b n : ℤ) := by
  sorry

end OMA.S_oeis_a258326
