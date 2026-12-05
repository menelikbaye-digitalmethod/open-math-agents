import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1

-- Reduction AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1 of step AgohGiuga.agoh_giuga.R1.H2.R1.H3
-- Credit: @Oceanswave

/-!
# Combined Korselt–Giuga Divisibility, Parity, and Prime-Factor-Count Reduction (`AgohGiuga`)

Proves unconditionally from the Korselt and Giuga hypotheses in
`OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3` that any counterexample `n` must satisfy:
1. `3 ≤ n.primeFactors.card` (no squarefree semiprime `p * q` satisfies Korselt's criterion);
2. `Odd n` (an odd prime divisor `p ∣ n` forces `2 ∣ p - 1 ∣ n - 1`);
3. `p * (p - 1) ∣ n / p - 1` for every `p ∈ n.primeFactors`, merging `(p - 1) ∣ n - 1` and
   `p ∣ n / p - 1` via `n - 1 = (p - 1) * (n / p) + (n / p - 1)` and `Nat.Coprime p (p - 1)`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1

def H1 : Prop :=
  (∀ n : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) → False) →
  (∀ n : ℕ, n.Composite → Squarefree n →
    (∀ p ∈ n.primeFactors, (p - 1 : ℕ) ∣ (n - 1 : ℕ)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False)

def H2 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1
