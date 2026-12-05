import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2

-- Bound the number of simple odd primes uniformly at each repeated core.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p → S.card ≤ K

-- At bounded length, Dickson's lemma gives comparable denominator tuples
-- along any increasing exponent sequence, contradicting the balance.
def H2 : Prop :=
  ∀ (C D K : ℕ), 0 < C → 0 < D →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (2^a+1)*C*(∏ p ∈ S, (1+p)) = 2^a*D*∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12.H1 := by
  intro bound finite c odd powerful
  obtain ⟨K,hK⟩ := bound c odd powerful
  let C := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have pos : 0 < C := Finset.prod_pos fun q _ => by positivity
  apply (finite C (2*c) K pos (Nat.mul_pos (by decide) odd.pos)).subset
  intro a ha
  obtain ⟨even,large,S,card,range,primes,bal⟩ := ha
  refine ⟨S,hK a S even large card range primes bal,fun p hp => (primes p hp).1.pos,?_⟩
  have fact := FixedCoreOddLayers.sigma_power_two_times (a := a) (by omega) odd odd.pos.ne'
  dsimp only at fact bal
  rw [fact] at bal
  simpa only [C, mul_left_comm, mul_assoc, mul_comm] using bal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2
