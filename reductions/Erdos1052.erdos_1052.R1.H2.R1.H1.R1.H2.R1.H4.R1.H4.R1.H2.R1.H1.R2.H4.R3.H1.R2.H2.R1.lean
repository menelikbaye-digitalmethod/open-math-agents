import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R2.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: the unitary-divisor product formula, sigma*(n) = prod_(p^e || n) (1 + p^e), so n is unitary perfect
--     iff prod (1 + p^e) = 2n. H2: the target with IsUnitaryPerfect replaced by that arithmetic condition.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2_H2_R1

open Classical in
open Classical in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

def H2 : Prop :=
  ∃ A : ℕ, ∀ n m : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 5 ∣ n → 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17} : Finset ℕ) → 64 < p) →
    (67 ∣ n → ∀ p ∈ n.primeFactors, p ∉ ({2,3,5,7,13,17,67} : Finset ℕ) → 1450 < p) →
    padicValNat 2 n = 4*m → ¬ m.Prime → 63001 ≤ m →
    (∀ r : ℕ, r.Prime → r ∣ m → 251 ≤ r) →
    (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m →
      let M := r^(j+1)
      ∃ q : ℕ, q.Prime ∧ 100000 < q ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      ¬ q ∣ 17^(n.factorization 17)+1 ∧ 24*M ∣ q-1 ∧ 24*M^2 < (M.log2+3)*q ∧ orderOf (-(16 : ZMod q)) = M) → (∀ r j : ℕ, r.Prime → r^(j+1) ∣ m → ∃ q : ℕ, q.Prime ∧
      q ∣ 2^(padicValNat 2 n)+1 ∧ q ≤ A ∧ 24*r^(j+1) ∣ q-1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R2_H2_R1
