import OMAReductions.R_Erdos828_erdos_828_R2

-- Reduction Erdos828.erdos_828.R2.H2.R1 of step Erdos828.erdos_828.R2.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cofinal Totient-Divisibility Reduction of Erdős Problem 828 (`R2.H2.R1`)

Reduces `OMA.R_Erdos828_erdos_828_R2.H2` completely out of `ℤ` and `Set.Infinite`: writing a
negative odd integer `a < 0` as `-(k : ℤ)` for an odd natural number `k : ℕ`, every `n ≥ k`
satisfies `(n : ℤ) + a = ((n - k : ℕ) : ℤ)`. Thus cofinal odd solutions `n ≥ N` to
`n.totient ∣ n - k` lift losslessly to `Set.Infinite {n | Odd n ∧ (n.totient : ℤ) ∣ n + a}`.
-/

namespace OMA.R_Erdos828_erdos_828_R2_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, Odd k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ Odd n ∧ n.totient ∣ (n - k)) →
  (
    ∀ a : ℤ, Odd a → a < 0 →
      Set.Infinite {n : ℕ | Odd n ∧ ((Nat.totient n : ℕ) : ℤ) ∣ (n : ℤ) + a}
  )

def H2 : Prop :=
  ∀ k : ℕ, Odd k → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k ≤ n ∧ Odd n ∧ n.totient ∣ (n - k)

theorem main : H1 → H2 → OMA.R_Erdos828_erdos_828_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos828_erdos_828_R2_H2_R1
