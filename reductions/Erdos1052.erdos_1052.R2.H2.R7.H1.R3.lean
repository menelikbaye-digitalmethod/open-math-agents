import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

-- Reduction Erdos1052.erdos_1052.R2.H2.R7.H1.R3 of step Erdos1052.erdos_1052.R2.H2.R7.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3

/- Uniform bound on the number of simple prime factors for a fixed powerful core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k*181^h) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) → S.card ≤ K

/- Products of bounded length cannot approach a fixed positive ratio strictly
from below along increasing exponents. Sort the denominators and extract a
coordinatewise nondecreasing subsequence by the well-quasi-order on tuples. -/
def H2 : Prop :=
  ∀ c U K : ℕ, 0 < c → 0 < U →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*U)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H1 := by
  intro bound finite c hc powerful outside
  obtain ⟨K,hK⟩ := bound c hc powerful outside
  have pos : 0 < c := by obtain ⟨i,hi⟩ := hc; omega
  apply (finite c (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) K pos
    (Finset.prod_pos fun q _ => by positivity)).subset
  rintro a ⟨ha,S,hcard,hsub,hp,E⟩
  refine ⟨S,hK a ha S hcard hsub hp E,fun p h => (hp p h).1.pos,?_⟩
  rw [Core19181.sigma_power_two_times (by omega : 0 < a) hc pos.ne'] at E
  exact E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3
