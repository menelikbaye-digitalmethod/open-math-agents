import FormalConjectures.ErdosProblems.«10»

-- Reduction Erdos10.erdos_10.variants.granville_soundararajan_odd.R2
-- Credit: @sntntHb

namespace OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2

def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 1 → 9 ≤ n → ¬ n.Prime → n ∈ Erdos10.sumPrimeAndTwoPows 3

def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → 9 ≤ n → ¬ n.Prime → n ∈ Erdos10.sumPrimeAndTwoPows 3

theorem main : H1 → H2 → type_of% @Erdos10.erdos_10.variants.granville_soundararajan_odd := by
  intro h1 h2
  have hodd : {n : ℕ | Odd n ∧ 1 < n} ⊆ Erdos10.sumPrimeAndTwoPows 3 := by
    rintro n ⟨⟨k, rfl⟩, hn1⟩
    by_cases hp : (2 * k + 1).Prime
    · exact ⟨2 * k + 1, 0, hp, by simp, by simp⟩
    have h9 : 9 ≤ 2 * k + 1 := by
      by_contra hlt
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> exact hp (by norm_num)
    rcases (show (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 by omega) with hm1 | hm3
    · exact h1 _ hm1 h9 hp
    · exact h2 _ hm3 h9 hp
  refine ⟨hodd, ?_⟩
  rintro n ⟨⟨k, rfl⟩, hn0⟩
  have hk0 : k ≠ 0 := by omega
  by_cases hk1 : k = 1
  · subst hk1; exact ⟨2, 0, Nat.prime_two, by simp, by simp⟩
  have hm : 2 * k - 1 ∈ Erdos10.sumPrimeAndTwoPows 3 :=
    hodd ⟨⟨k - 1, by omega⟩, by omega⟩
  rcases hm with ⟨p, s, hp, hs, heq⟩
  refine ⟨p, 0 ::ₘ s, hp, ?_, ?_⟩
  · simpa using Nat.add_le_add_right hs 1
  · simp only [Multiset.map_cons, Multiset.sum_cons, pow_zero]
    omega

end OMA.R_Erdos10_erdos_10_variants_granville_soundararajan_odd_R2
