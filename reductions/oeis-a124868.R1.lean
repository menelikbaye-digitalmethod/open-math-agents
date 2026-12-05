import OMAStatements.S_oeis_a124868
import Mathlib

/-!
# Reduction oeis-a124868.R1 (numbers that are not a sum of 3 distinct primes)

Proved here: none of 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 17 is a sum of three
distinct primes, and 10, 12, 14, 15, 16 are. Every other even n is 2 + p + q
and every other odd n is 3 + p + q, with 3 < p < q primes and p + q = n - 2
or n - 3 an even number at least 16. What is left is that Goldbach variant:
every even m at least 16 is a sum of two distinct primes larger than 3,
split at m = 10000 (H1 below, H2 above).
-/

namespace OMA.R_oeis_a124868_R1

/-- Even m with 16 ≤ m ≤ 10000 are sums of two distinct primes larger than 3. -/
def H1 : Prop := ∀ m : ℕ, Even m → 16 ≤ m → m ≤ 10000 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧ p + q = m

/-- Even m above 10000 are sums of two distinct primes larger than 3. -/
def H2 : Prop := ∀ m : ℕ, Even m → 10000 < m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧ p + q = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124868.main := by
  intro h1 h2
  have G : ∀ m : ℕ, Even m → 16 ≤ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧ p + q = m := by
    intro m hm h
    by_cases hb : m ≤ 10000
    · exact h1 m hm h hb
    · exact h2 m hm (by omega)
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hno⟩
    by_contra hne
    apply hno
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · by_cases h18 : 18 ≤ n
      · obtain ⟨p, q, hp, hq, h3p, hpq, hs⟩ := G (n - 2) ⟨k - 1, by omega⟩ (by omega)
        exact ⟨2, p, q, Nat.prime_two, hp, hq, by omega, hpq, by omega⟩
      · have : n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact ⟨2, 3, 5, by norm_num⟩
        · exact ⟨2, 3, 7, by norm_num⟩
        · exact ⟨2, 5, 7, by norm_num⟩
        · exact ⟨2, 3, 11, by norm_num⟩
    · by_cases h19 : 19 ≤ n
      · obtain ⟨p, q, hp, hq, h3p, hpq, hs⟩ := G (n - 3) ⟨k - 1, by omega⟩ (by omega)
        exact ⟨3, p, q, Nat.prime_three, hp, hq, by omega, hpq, by omega⟩
      · have : n = 15 := by omega
        subst this
        exact ⟨3, 5, 7, by norm_num⟩
  · intro h
    have hn : 0 < n ∧ n ≤ 17 := by
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num
    refine ⟨hn.1, ?_⟩
    rintro ⟨p, q, r, hp, hq, hr, hpq, hqr, hs⟩
    have h2 := hp.two_le
    have hp5 : p ≤ 5 := by omega
    have hq7 : q ≤ 7 := by omega
    obtain rfl : r = n - p - q := by omega
    interval_cases p <;> interval_cases q <;>
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      revert hp hq hr hpq hqr hs <;> norm_num

end OMA.R_oeis_a124868_R1
