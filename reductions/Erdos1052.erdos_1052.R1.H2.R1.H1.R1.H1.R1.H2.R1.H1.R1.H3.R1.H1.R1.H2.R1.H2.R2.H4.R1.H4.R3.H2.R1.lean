import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R3.H2
-- Credit: @ReSparkOS
--
-- The step says: a = padicValNat 2 n is bounded for unitary perfect n whose only repeated odd prime
-- is 3, when a = 8k mod 16k for one of k = 487, 503, 523, 547.
-- This reduction splits it into its classes, one hypothesis per k (a an odd multiple of 3896, 4024, 4184, 4376).
-- In the class of k, 2^(8k) + 1 divides 2^a + 1, and each class has its own obstruction, which uses
-- only prime factors of 2^(8k) + 1 (taken from factordb.com and re-verified), not the exponent of 3:
--   H(k = 487): forced primes 257 (prime factor of 2^3896 + 1); 6277 <- 75323 <- 451937 (prime factor of 2^3896 + 1); contradiction: 43 divides both 257 + 1 and 6277 + 1.
--   H(k = 503): forced primes 43 <- 257 (prime factor of 2^4024 + 1); 2683 <- 16097 (prime factor of 2^4024 + 1); contradiction: 11 divides both 43 + 1 and 2683 + 1.
--   H(k = 523): forced primes 97 <- 686177 (prime factor of 2^4184 + 1); contradiction: 7 ^ 2 divides 97 + 1.
--   H(k = 547): forced primes 43 <- 257 (prime factor of 2^4376 + 1); 1187 <- 40357 <- 80713 <- 1452833 (prime factor of 2^4376 + 1); contradiction: 11 divides both 43 + 1 and 1187 + 1.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3_H2_R1

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 3896 mod 7792. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 7792 = 3896 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4024 mod 8048. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 8048 = 4024 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4184 mod 8368. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 8368 = 4184 → padicValNat 2 n ≤ A

/-- No unitary perfect number with 3 as its only repeated odd prime has a = 4376 mod 8752. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    padicValNat 2 n % 8752 = 4376 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n x0 x1 ⟨k, hk, hc⟩ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have := h1 n x0 x1 (by omega)
    omega
  · have := h2 n x0 x1 (by omega)
    omega
  · have := h3 n x0 x1 (by omega)
    omega
  · have := h4 n x0 x1 (by omega)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3_H2_R1
