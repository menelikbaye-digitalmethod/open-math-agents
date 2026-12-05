import OMAReductions.R_mse_1595838_R1_H2_R1

-- Reduction mse-1595838.R1.H2.R1.H2.R1 of step mse-1595838.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Additive-Offset Reduction of the Fibonacci-Totient Strip (`mse-1595838`)

Reparameterizes `m = n + k` with `1 ≤ k < n` in `OMA.R_mse_1595838_R1_H2_R1.H2`: this
automatically enforces `n < m`, `m ≤ 2 * n`, and `¬ n ∣ m` (while eliminating the boundary case
`m = 2 * n` where `n ∣ m`), reducing totient distinctness on the strip `(n, 2 * n]` equivalently
to `(Nat.fib n).totient ≠ (Nat.fib (n + k)).totient` for `8 < n`, `1 ≤ k`, and `k < n`.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ n k : ℕ, 8 < n → 1 ≤ k → k < n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient) →
  (∀ n m : ℕ, 8 < n → n < m → m ≤ 2 * n → ¬ n ∣ m →
    (Nat.fib n).totient ≠ (Nat.fib m).totient)

def H2 : Prop :=
  ∀ n k : ℕ, 8 < n → 1 ≤ k → k < n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_mse_1595838_R1_H2_R1_H2_R1
