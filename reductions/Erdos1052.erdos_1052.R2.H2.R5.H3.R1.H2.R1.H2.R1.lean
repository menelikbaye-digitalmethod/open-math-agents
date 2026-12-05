import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1

/-- Rough odd parts can occur only on supports of bounded cardinality,
once their least prime factor exceeds the core-dependent threshold. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * ∏ q ∈ S, q →
      4 ∣ a → ∀ p ∈ S,
      let T := S.filter (fun q => ¬ q ∣ u * ∏ r ∈ S.erase p, (1 + r))
      T.Nonempty → (∀ q ∈ T, 5 ≤ q) →
      ordCompl[2] (1 + p) = ∏ q ∈ T, q →
      (∀ q ∈ T, K < q) → S.card ≤ K

/-- On supports of bounded size the core product is uniformly bounded.
The balance prescribes a strictly increasing rational ratio in the
exponent, while products of boundedly many reciprocal shifts admit
no infinite strictly increasing sequence. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ K : ℕ, ∃ U : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * ∏ q ∈ S, q →
      S.card ≤ K → u ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1.H2 := by
  intro rough bounded c hc powerful
  obtain ⟨K, hk⟩ := rough c hc powerful
  obtain ⟨U, hu⟩ := bounded c hc powerful K
  refine ⟨max K U, ?_⟩
  intro a S b u ha hcard hsub primes bal four p hp T hne hmin hprod
  by_cases small : ∃ q ∈ T, q ≤ K
  · obtain ⟨q, hq, hle⟩ := small
    exact ⟨q, hq, hle.trans (le_max_left _ _)⟩
  have size := hk a S ha hcard hsub primes bal four p hp hne hmin hprod
    (fun q hq => lt_of_not_ge (fun h => small ⟨q, hq, h⟩))
  obtain ⟨q, hq⟩ := hne
  have hs : q ∈ S := (Finset.mem_filter.mp hq).1
  exact ⟨q, hq, (Finset.mem_Icc.mp (hsub hs)).2.trans
    ((hu a S ha hcard hsub primes bal size).trans (le_max_right _ _))⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1_H2_R1
