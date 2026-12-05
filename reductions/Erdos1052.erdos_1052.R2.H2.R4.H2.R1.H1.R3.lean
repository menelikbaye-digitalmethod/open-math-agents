import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

/-! Stop the odd-prime expansion at the prime divisors of the fixed coefficient c.
Every visited odd prime contributes one label, including the terminal primes.
The label at an unmarked odd prime q continues through the prime factors of q+1.
In this stopped forest the label product of c equals c. Testing one prime r
at a time therefore bounds its multiplicity by one plus its multiplicity in c.
The remaining arithmetic is about the actual stopped forest of the quotient. -/
-- Credit: @Rexarrior

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3

/-- Construct the stopped forest and extract its pointwise multiplicity budget
from the marked tests. The expansion test is unnecessary in this direction. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∃ D : ℕ →* ℕ, (D 0 = 0 ∧ D 2 = 1 ∧ (∀ n : ℕ, 0 < n → 0 < D n) ∧
    ∀ q : ℕ, q.Prime → 3 ≤ q → D q = if q ∣ c then q else q * D (1+q)) ∧
    ∀ x : ℕ, 0 < x →
      (∀ (r : ℕ) (g : ℕ →* ℕ), g 2 = 1 → (∀ n, 0 < n → 0 < g n) →
        (∀ q, Nat.Prime q → 3 ≤ q →
          g q ≤ (if q = r then 2 else 1) * g (1+q)) → g x ≤ 2 * g c) →
      ∀ r : ℕ, (D x).factorization r ≤ 1 + c.factorization r

/-- For fixed c and k, only finitely many prime indices meet the stopped-forest
budget. Equivalently, after one copy of each prime is removed from D(x),
the product of the remaining copies divides c. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ (k : ℕ) (D : ℕ →* ℕ), (D 0 = 0 ∧ D 2 = 1 ∧ (∀ n : ℕ, 0 < n → 0 < D n) ∧
    ∀ q : ℕ, q.Prime → 3 ≤ q → D q = if q ∣ c then q else q * D (1+q)) →
      {p : ℕ | p.Prime ∧ Odd p ∧
        let x := (2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)
        ∀ r : ℕ, (D x).factorization r ≤ 1 + c.factorization r}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H1 := by
  intro extract finite c hc full k
  obtain ⟨D, hD, budget⟩ := extract c hc
  apply (finite c hc full k D hD).subset
  rintro p ⟨hp, odd, _, marked⟩
  refine ⟨hp,odd,budget _ ?_ marked⟩
  apply Nat.div_pos _ (by positivity)
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by
    have := hp.one_lt
    exact Nat.le_mul_of_pos_right _ (by omega))) 1

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R3
