import OMAReductions.R_oeis_a143224_R1

-- Reduction oeis-a143224.R1.H2.R1 of step oeis-a143224.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a143224_R1_H2_R1

open scoped BigOperators

/-- The von Mangoldt mass in each open interval between consecutive squares is positive. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n →
    0 < ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt m

/-- The intervals indexed by prime powers of odd exponent at least three contain primes. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → Odd k → 3 ≤ k → 500 < (p ^ k).sqrt →
    ∃ q : ℕ, q.Prime ∧ (p ^ k).sqrt ^ 2 < q ∧ q < ((p ^ k).sqrt + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a143224_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m, hm, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (h1 n hn))
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm_ne)
  by_cases hk_one : k = 1
  · subst k
    exact ⟨p, hp, by simpa only [pow_one] using hlo, by simpa only [pow_one] using hhi⟩
  have hsqrt : n = (p ^ k).sqrt := Nat.eq_sqrt'.mpr ⟨hlo.le, hhi⟩
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk_odd
  · have hsq : p ^ k = (p ^ j) ^ 2 := by
      rw [hj, pow_add, pow_two]
    rw [hsq, Nat.sqrt_eq'] at hsqrt
    rw [hsq, hsqrt] at hlo
    exact (lt_irrefl _ hlo).elim
  · have hk_ge : 3 ≤ k := by
      obtain ⟨j, hj⟩ := hk_odd
      omega
    simpa only [← hsqrt] using h2 p k hp hk_odd hk_ge (hsqrt ▸ hn)

end OMA.R_oeis_a143224_R1_H2_R1
