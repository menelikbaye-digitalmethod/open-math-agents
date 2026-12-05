import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2

open scoped BigOperators

-- Distinct prime bases give coprime local gcds. If each is at most B,
-- their product divides B factorial, even without a bound on the set size.
def H1 : Prop :=
  ∀ (T : Finset ℕ) (e : ℕ → ℕ) (m B : ℕ),
    (∀ q ∈ T, q.Prime) →
    (∀ q ∈ T, Nat.gcd (q ^ e q) m ≤ B) →
    Nat.gcd (∏ q ∈ T, q ^ e q) m ∣ B.factorial

-- The arithmetic obligation involves just one repeated prime at a time.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ a →
    ∀ q ∈ R, q ∣ 2 ^ a + 1 → Nat.gcd (q ^ n.factorization q) (2 ^ a + 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4.H2 := by
  rintro h ⟨B, hb⟩
  refine ⟨B.factorial, ?_⟩
  intro n hn S R a hS hR ha _
  apply Nat.le_of_dvd (Nat.factorial_pos B)
  apply h (R.filter (fun q => q ∣ 2 ^ a + 1)) n.factorization (2 ^ a + 1) B
  · intro q hq
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  · intro q hq
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hq
    exact hb n hn hS hR ha q hr hd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R2
