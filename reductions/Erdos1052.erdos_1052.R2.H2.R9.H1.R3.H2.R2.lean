import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2

/-- Uniform bound on the number of residual primes for a fixed core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, 5 ≤ a → (c = 3^7*139^2 → 4 ∣ a) →
      ∀ k t : ℕ, 0 < k → Odd t → a = 2^k*t →
        let p := (Nat.fermatNumber k).minFac
        let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
        ¬ p ∣ c → ∀ r : ℕ, 2^a+1 = p*r → ¬ p ∣ r*C →
          ∀ U : Finset ℕ, 3 ≤ U.card → p ∉ U →
            (∀ q ∈ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) →
            r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) → U.card ≤ B

/-- Fixed-length products of successor ratios cannot compensate for
strictly increasing exponents along an infinite subsequence. -/
def H2 : Prop :=
  ∀ C D B : ℕ, 0 < C →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ q ∈ S, 0 < q) ∧
      (2^a+1)*C*(∏ q ∈ S, (1+q)) = 2^a*D*(∏ q ∈ S, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3.H2 := by
  intro bound finiteRatios c hc hcore
  classical
  obtain ⟨B,hB⟩ := bound c hc hcore
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hC : 0 < C := Finset.prod_pos fun q _ => by positivity
  apply (finiteRatios C (2*c) (B+1) hC).subset
  rintro a ⟨ha,hs,k,t,hk,ht,hat,hd,r,hr,hclean,U,hcard,hout,hU,hbal⟩
  let p := (Nat.fermatNumber k).minFac
  have hp : p.Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one k)
  have hodd := hp.odd_of_ne_two ((Nat.odd_fermatNumber k).ne_two_of_dvd_nat (Nat.minFac_dvd _))
  have hhalf : 2*((1+p)/2) = 1+p := by obtain ⟨j,hj⟩ := hodd; omega
  have hsize := hB a ha hs k t hk ht hat hd r hr hclean U hcard hout hU hbal
  change p ∉ U at hout
  change 2^a+1 = p*r at hr
  change r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) at hbal
  refine ⟨insert p U, by simpa [Finset.card_insert_of_notMem hout] using Nat.add_le_add_right hsize 1, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hp.pos
    · exact (hU q h).1.pos
  · rw [Finset.prod_insert hout, Finset.prod_insert hout, hr, ← hhalf]
    linear_combination 2*p*hbal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H2_R2
