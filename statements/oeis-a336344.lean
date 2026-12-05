import Mathlib

/-!
# A336344: Number of k's, 1 <= k <= n where gcd(n,k) = 1, such that the continued fraction for n^2/k^2 has twice as many elements as the continued fraction for n/k.

Source: https://oeis.org/A336344
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A336344 (Benoit Cloitre, Oct 04 2020), first
conjecture: Conjecture: a(n) >= 1 for n >= 71.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, ...).
* For positive integers a and b the continued fraction of a/b is produced by the Euclidean
  algorithm; its number of elements (partial quotients, including the integer part) is the number
  of division steps, the helper `cfLen a b` (with cfLen a 0 = 0). For example cfLen 1 1 = 1,
  matching 1 = [1].
* a(n) >= 1 says that some k with 1 <= k <= n and gcd(n, k) = 1 has cfLen (n^2) (k^2) = 2 * cfLen
  n k.
-/

namespace OMA.S_oeis_a336344

/-- The number of elements of the continued fraction of a/b (Euclidean algorithm). -/
def cfLen (a b : ℕ) : ℕ :=
  match b with
  | 0 => 0
  | b + 1 => cfLen (b + 1) (a % (b + 1)) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

/-- The conjecture recorded in A336344. -/
theorem main : ∀ n : ℕ, 71 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  sorry

end OMA.S_oeis_a336344
