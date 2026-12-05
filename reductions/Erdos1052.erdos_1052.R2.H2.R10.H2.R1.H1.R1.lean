import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H1_R1

open scoped Classical

/-- Count shifts with at least one Mersenne prime divisor above the core cutoff. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) →
      (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) →
      (S.filter (fun r => ∃ q ∈ (1+r).primeFactors, max 3 c < q ∧
        ∃ k : ℕ, 1+q = 2^k)).card ≤ B

/-- Bound the number of distinct large Mersenne primes whose product
divides a single shift in a balanced support. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ D : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let K := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 ((2^a+1)*K) →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c) →
      (2^a+1)*K*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p) →
      ∀ r ∈ S, ∀ T : Finset ℕ,
        (∀ q ∈ T, q.Prime ∧ max 3 c < q ∧ ∃ k : ℕ, 1+q = 2^k) →
        (∏ q ∈ T, q) ∣ 1+r → T.card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1.H1 := by
  classical
  intro count packing c hc powerful other
  obtain ⟨B, hB⟩ := count c hc powerful other
  obtain ⟨D, hD⟩ := packing c hc powerful other
  refine ⟨max 3 c + 1 + B*D, ?_⟩
  intro a S b u ha hcard hsub hp bal
  dsimp only [u, b] at hsub bal hp
  rw [Core42255027.sigma_power_two_times (by omega) hc hc.pos.ne'] at hsub bal
  let R := S.filter (fun r => ∃ q ∈ (1+r).primeFactors, max 3 c < q ∧
    ∃ k : ℕ, 1+q = 2^k)
  let T (r : ℕ) := (1+r).primeFactors.filter (fun q => max 3 c < q ∧
    ∃ k : ℕ, 1+q = 2^k)
  have parents : R.card ≤ B := hB a S ha hcard hsub hp bal
  have capacity (r : ℕ) (hr : r ∈ R) : (T r).card ≤ D := by
    apply hD a S ha hcard hsub hp bal r (Finset.mem_filter.mp hr).1
    · intro q hq
      obtain ⟨hq, spec⟩ := Finset.mem_filter.mp hq
      exact ⟨Nat.prime_of_mem_primeFactors hq, spec⟩
    · exact (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q)
        (Finset.filter_subset ..)).trans (Nat.prod_primeFactors_dvd _)
  apply le_trans (Finset.card_le_card (t := Finset.range (max 3 c + 1) ∪ R.biUnion T) ?_)
  · apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range]
    apply Nat.add_le_add_left
    calc
      (R.biUnion T).card ≤ ∑ r ∈ R, (T r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, D := Finset.sum_le_sum capacity
      _ ≤ B*D := by simpa using Nat.mul_le_mul_right D parents
  · intro q hq
    obtain ⟨hq, hone, _, _, r, hr, hd⟩ := Finset.mem_filter.mp hq
    by_cases small : q ≤ max 3 c
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    have hpow := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [hone, mul_one] at hpow
    have spec : max 3 c < q ∧ ∃ k : ℕ, 1+q = 2^k :=
      ⟨by omega, (1+q).factorization 2, hpow.symm⟩
    have hfac := Nat.mem_primeFactors.mpr ⟨(hp q hq).1, hd, by omega⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_filter.mpr ⟨hr, q, hfac, spec⟩, Finset.mem_filter.mpr ⟨hfac, spec⟩⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H1_R1
