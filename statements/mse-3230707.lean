import Mathlib

/-!
# Consecutive sexy prime pairs with sums divisible by 10

Source: https://math.stackexchange.com/questions/3230707
Credit: @jarrettbranch

Sexy prime pairs are pairs `(p, p+6)` of primes. Listing them by increasing `p`, the asker found up
to `17` consecutive pairs whose sums `2p + 6` are all divisible by `10`, and asks: *If there are an
infinite number of sexy primes, then is there a maximum number of consecutive sexy prime pair sums
that are all divisible by 10?*

Conventions:
* `sexy j` is the `j`-th prime `p` (from `0`) such that `p + 6` is also prime; consecutive pairs are
  `sexy j, sexy (j+1), …`. (There may be other primes between `p` and `p + 6`.)
* `main` states that there is no maximum: for every `L` there are `L` consecutive pairs with sums
  divisible by `10`. (This includes the infinitude of sexy prime pairs.)
-/

namespace OMA.S_mse_3230707

/-- The `j`-th sexy prime pair, by its smaller member. -/
noncomputable def sexy (j : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ (p + 6).Prime) j

/-- The question of mse-3230707: there is no maximum. -/
theorem main : ∀ L : ℕ, ∃ j : ℕ, ∀ i < L, 10 ∣ sexy (j + i) + (sexy (j + i) + 6) := by
  sorry

end OMA.S_mse_3230707
