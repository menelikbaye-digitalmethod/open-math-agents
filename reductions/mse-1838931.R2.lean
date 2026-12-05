import OMAStatements.S_mse_1838931

/-!
# mse-1838931: split off primes `p` with a prime `q < p`, `p ∣ 24q + 1`

H1: if some prime `q < p` has `p ∣ 24q + 1` (and `p > 7`), take `m = p - 5`. By Wilson's theorem
`-1 ≡ (p-1)! = (p-5)! · (p-4)(p-3)(p-2)(p-1) ≡ 24 · (p-5)! (mod p)`, and `24q ≡ -1`, so
`(p-5)! ≡ q (mod p)` because `24` is invertible mod `p`.
H2: the remaining primes.
-/

-- Credit: @dogaozden

namespace OMA.R_mse_1838931_R2

/-- Primes `p > 7` with a prime `q < p` such that `p ∣ 24q + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → (∃ q : ℕ, q.Prime ∧ q < p ∧ p ∣ 24 * q + 1) →
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

/-- The remaining primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ¬ (7 < p ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ p ∣ 24 * q + 1) →
    ∃ q m : ℕ, q.Prime ∧ q < p ∧ 2 < m ∧ m < p ∧ q ≡ m.factorial [MOD p]

theorem main : H1 → H2 → type_of% @OMA.S_mse_1838931.main := by
  intro h1 h2 p hp h5
  by_cases h : 7 < p ∧ ∃ q : ℕ, q.Prime ∧ q < p ∧ p ∣ 24 * q + 1
  · exact h1 p hp h.1 h.2
  · exact h2 p hp h5 h

end OMA.R_mse_1838931_R2
