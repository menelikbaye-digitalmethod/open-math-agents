import Mathlib

/-!
# A386311 conjecture: the smallest-prime variant gives prime(n)

Source: https://oeis.org/A386311
Credit: @max-otc

Claim: Let a'(1)=2, b'(1)=1, and let a'(n+1) be the smallest prime p > a'(n) such that
b'(n+1) = b'(n)*(p + a'(n))/(p - a'(n)) is a positive integer. Then a'(n) = prime(n) and
b'(n) = A352743(n-1), where A352743(m) = Product_{k=1..m} (prime(k+1)+prime(k))/(prime(k+1)-prime(k)).
Conventions: indices are shifted to start at 0, so f m is the pair (a'(m+1), b'(m+1)).
The condition p > a'(n) is forced by positivity (p = a'(n) is undefined).
Not stated here: the variant of the conjecture phrased through the largest k for b'.
-/

namespace OMA.S_oeis_a386311

/-- One step: given (a, b), the next a is the least prime p > a with (p - a) ∣ b*(p + a),
and the next b is b*(p + a)/(p - a). -/
noncomputable def step (x : ℕ × ℕ) : ℕ × ℕ :=
  let p := sInf {p : ℕ | p.Prime ∧ x.1 < p ∧ (p - x.1) ∣ x.2 * (p + x.1)}
  (p, x.2 * (p + x.1) / (p - x.1))

/-- The pairs (a'(m+1), b'(m+1)), starting from (2, 1). -/
noncomputable def f : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | m + 1 => step (f m)

/-- The k-th prime, with prime 1 = 2. -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- A352743(m) = product over k=1..m of (p(k+1)+p(k))/(p(k+1)-p(k)), in ℚ. -/
noncomputable def A352743 (m : ℕ) : ℚ :=
  ∏ k ∈ Finset.Icc 1 m, (((pr (k + 1) : ℚ) + pr k) / ((pr (k + 1) : ℚ) - pr k))

theorem main : ∀ m : ℕ, (f m).1 = pr (m + 1) ∧ ((f m).2 : ℚ) = A352743 m := by
  sorry

end OMA.S_oeis_a386311
