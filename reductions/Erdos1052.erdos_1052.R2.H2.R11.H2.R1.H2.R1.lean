import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R1

/-- Bound the number of shifts with a factor in the support. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        (S.filter (fun q => ∃ p ∈ S, p ∣ 1+q)).card ≤ B

/-- Bound the number of support factors in each individual shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    let K := ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    (∀ p : ℕ, p.Prime → ¬ p ∣ 2*c → ¬ p^2 ∣ K) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1)*K*(∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q) →
        ∀ q ∈ S, (S.filter (fun p => p ∣ 1+q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1.H2 := by
  classical
  intro sources width c odd powerful excluded K sieve
  obtain ⟨M, hm⟩ := sources c odd powerful excluded sieve
  obtain ⟨N, hn⟩ := width c odd powerful excluded sieve
  refine ⟨M*N, ?_⟩
  intro a S ha hc sub primes bal
  let T := S.filter (fun q => ∃ p ∈ S, p ∣ 1+q)
  let F := fun q => S.filter (fun p => p ∣ 1+q)
  have cover : S.filter (fun p => ∃ q ∈ S, p ∣ 1+q) ⊆ T.biUnion F := by
    intro p hp
    obtain ⟨hpS, q, hqS, hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, p, hpS, hd⟩,
      Finset.mem_filter.mpr ⟨hpS, hd⟩⟩
  calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ q ∈ T, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ T, N := Finset.sum_le_sum fun q hq =>
      hn a S ha hc sub primes bal q (Finset.mem_filter.mp hq).1
    _ = T.card * N := by simp
    _ ≤ M*N := Nat.mul_le_mul_right N (hm a S ha hc sub primes bal)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R1_H2_R1
