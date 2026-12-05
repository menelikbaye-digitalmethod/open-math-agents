import Mathlib

/-!
# A327701: base-n variant of A326344, conjecture on when the maximum equals n-1

Source: https://oeis.org/A327701
Credit: @max-otc

Claim (N. J. A. Sloane's conjecture): for n ≥ 2, a(n) = n-1 iff n-1 is 1 or an odd prime. Here a(n) is the maximum over k ≥ 1 of b_n(k).
Conventions: b_n(1) = 1; for k ≥ 2, b_n(k) is the base-n digit reversal of nextprime(b_n(k-1)) if k is prime, and of nextcompo(b_n(k-1)) if k is composite. nextprime(x) is the least prime > x and nextcompo(x) is the least composite > x. The sequence is indexed by j = k-1 ≥ 0 in Lean.
The maximum is stated as IsGreatest on the range of the sequence, so the claim also asserts that the maximum exists when it equals n-1.
-/

namespace OMA.S_oeis_a327701

/-- Reverse the base-n digits of x and read the result back as a number. -/
def rev (n x : ℕ) : ℕ := Nat.ofDigits n (Nat.digits n x).reverse

/-- Least prime strictly greater than x. -/
noncomputable def nextPrime (x : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ x < p}

/-- Least composite number strictly greater than x. -/
noncomputable def nextCompo (x : ℕ) : ℕ := sInf {c : ℕ | 1 < c ∧ ¬ c.Prime ∧ x < c}

/-- b n j is b_n(j+1): b n 0 = 1, and for k = j+2 apply the reversal to the next prime or next composite. -/
noncomputable def b (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if (j + 2).Prime then rev n (nextPrime (b n j)) else rev n (nextCompo (b n j))

theorem main : ∀ n : ℕ, 2 ≤ n →
    (IsGreatest (Set.range (b n)) (n - 1) ↔
      (n - 1 = 1 ∨ (Nat.Prime (n - 1) ∧ Odd (n - 1)))) := by
  sorry

end OMA.S_oeis_a327701
