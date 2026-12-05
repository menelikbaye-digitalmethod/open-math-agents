import Mathlib

/-!
# OEIS A325237: squarefree k with gpf prime(n) and 1/2 - phi(k)/k positive and minimal

Source: https://oeis.org/A325237
Credit: Sudharsan Rajendiran

A325237(n) is the squarefree `k` with greatest prime factor `prime(n)` such that
`1/2 - phi(k)/k` is positive and minimal; the data begin 2, 6, 10, 105, 165, 195, 4641.
The entry conjectures: for `n > 3`, `k` is always odd. We state: for every `n > 3`, every `k` in
the candidate set below at which `1/2 - phi(k)/k` is minimal over that set is odd.

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)` (offset 1). `k` has greatest prime factor
`q` when `q ∣ k` and every prime factor of `k` is at most `q`. The candidate set for `n` consists of
the squarefree `k` with greatest prime factor `prime(n)` and `1/2 - phi(k)/k > 0` (computed in `ℚ`);
it is finite and, for `n ≥ 2`, nonempty (for `n = 1` the only candidate `k = 2` gives `0`, and the
entry lists `a(1) = 2`; this case is irrelevant for `n > 3`).
-/

namespace OMA.S_oeis_a325237

/-- The quantity `1/2 - phi(k)/k`. -/
noncomputable def gap (k : ℕ) : ℚ := 1 / 2 - (Nat.totient k : ℚ) / k

/-- The candidates for `n`: squarefree `k` with greatest prime factor `prime(n)` and positive gap. -/
def Cand (n k : ℕ) : Prop :=
  Squarefree k ∧ Nat.nth Nat.Prime (n - 1) ∣ k ∧
    (∀ q : ℕ, q.Prime → q ∣ k → q ≤ Nat.nth Nat.Prime (n - 1)) ∧ 0 < gap k

theorem main :
    ∀ n k : ℕ, 3 < n → Cand n k → (∀ k' : ℕ, Cand n k' → gap k ≤ gap k') → Odd k := by
  sorry

end OMA.S_oeis_a325237
