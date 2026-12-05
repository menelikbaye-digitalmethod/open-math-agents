import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R1

/-- Uniform bound on the number of squarefree support primes for a fixed
powerful core and a fixed Fermat divisor in that core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, 0 < k → (Nat.fermatNumber k).minFac ∣ c →
    ∃ B : ℕ, ∀ t : ℕ, let a := 2^k*t
                       let p := (Nat.fermatNumber k).minFac
                       let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
                       Odd t → 5 ≤ a → (c = 3^7*139^2 → 4 ∣ a) →
                       ∀ r : ℕ, 2^a+1 = p*r → ∀ S : Finset ℕ, 4 ≤ S.card →
                         (∀ q ∈ S, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) →
                         r*C*(∏ q ∈ S, (1+q)) = 2^(a+1)*(c/p)*(∏ q ∈ S, q) →
                         S.card ≤ B

/-- A fixed rational product of at most B successor ratios together with
one exponential successor ratio admits only finitely many exponents.
Sorting supports of equal size gives tuples ordered coordinatewise. -/
def H2 : Prop :=
  ∀ b A D B : ℕ, 1 < b → 0 < A →
    {t : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ q ∈ S, 0 < q) ∧
      (b^t+1)*A*(∏ q ∈ S, (1+q)) = b^t*D*(∏ q ∈ S, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3.H1 := by
  intro bound finite c hc hpower k hk hd
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  let p := (Nat.fermatNumber k).minFac
  obtain ⟨B,hB⟩ := bound c hc hpower k hk hd
  have hC : 0 < C := Finset.prod_pos fun q _ => by positivity
  apply (finite (2^(2^k)) C (2*(c/p)*p) B (by
    exact one_lt_pow₀ (by decide) (by positivity)) hC).subset
  rintro t ⟨ht,ha,hs,r,hr,S,hcard,hq,heq⟩
  refine ⟨S,hB t ht ha hs r hr S hcard hq heq, fun q h => lt_trans (by decide) (hq q h).2.1,?_⟩
  rw [← pow_mul, hr]
  change r*C*(∏ q ∈ S, (1+q)) = 2^(2^k*t+1)*(c/p)*(∏ q ∈ S, q) at heq
  rw [pow_succ] at heq
  linear_combination p * heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R1
