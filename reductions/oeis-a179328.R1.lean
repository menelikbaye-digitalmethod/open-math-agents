import OMAStatements.S_oeis_a179328
import Mathlib

namespace OMA.R_oeis_a179328_R1

open OMA.S_oeis_a179328

/-- For every n, primes q with denominator prime(n+1) exist above any bound (the conjecture core). -/
def H1 : Prop := ∀ n m : ℕ, ∃ q : ℕ, q.Prime ∧ m < q ∧
      ((((q - Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1) : ℕ) : ℚ) /
        ((Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) - q : ℕ) : ℚ)).den
        = Nat.nth Nat.Prime n)

/-- The infimum of a nonempty set of primes is positive. -/
def H2 : Prop := ∀ S : Set ℕ, (∀ q ∈ S, q.Prime) → S.Nonempty → 0 < sInf S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179328.main := by
  intro h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a]
  apply h2
  · intro q hq
    exact hq.1
  · obtain ⟨q, hq, hm, hd⟩ := h1 k (a k)
    exact ⟨q, hq, hm, hd⟩

end OMA.R_oeis_a179328_R1
