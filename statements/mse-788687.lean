import Mathlib

/-!
# A prime between n and the n-th composite

Source: https://math.stackexchange.com/questions/788687
Credit: @jarrettbranch

The question: *Let c_n be the n-th composite. Then the problem is to prove that
π(c_n) - π(n) > 0 ∀ n > m* for some `m`.

Conventions:
* Composites are the integers `> 1` that are not prime; `c_n` (`n ≥ 1`) is
  `Nat.nth (fun k => 1 < k ∧ ¬ k.Prime) (n - 1)`, so `c_1 = 4`.
* `π(c_n) - π(n) > 0` means that some prime `p` satisfies `n < p ≤ c_n`.
-/

namespace OMA.S_mse_788687

/-- The `n`-th composite number, `n ≥ 1`. -/
noncomputable def c (n : ℕ) : ℕ := Nat.nth (fun k => 1 < k ∧ ¬ k.Prime) (n - 1)

/-- The claim of mse-788687. -/
theorem main : ∃ m : ℕ, ∀ n : ℕ, m < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ c n := by
  sorry

end OMA.S_mse_788687
