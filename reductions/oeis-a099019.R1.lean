import OMAStatements.S_oeis_a099019

/-!
# Reduction of A099019 (composites that are neither a sum nor a difference of two primes)

For odd `k` the conclusion is proved: a composite odd `k > 1` is at least `9`, and if `k - 2`
(resp. `k + 2`) were prime then `k = (k - 2) + 2` (resp. `k = (k + 2) - 2`) would be a sum
(resp. difference) of two primes. Even composite `k` must be excluded, i.e. every even `k ≥ 4`
is a sum or a difference of two primes (implied by Goldbach); this is split by `k mod 4`.
-/

namespace OMA.R_oeis_a099019_R1

/-- Every `k ≥ 4` with `k ≡ 0 (mod 4)` is a sum or a difference of two primes. -/
def H1 : Prop := ∀ k : ℕ, 4 ≤ k → k % 4 = 0 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

/-- Every `k ≥ 4` with `k ≡ 2 (mod 4)` is a sum or a difference of two primes. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → k % 4 = 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099019.main := by
  intro h1 h2 k hk hnp hsum hdiff
  rcases Nat.even_or_odd k with he | ho
  · exfalso
    have h4 : 4 ≤ k := by
      obtain ⟨j, hj⟩ := he
      by_contra h
      have : k = 2 := by omega
      exact hnp (this ▸ Nat.prime_two)
    have key : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p + q = k ∨ p - q = k) := by
      obtain ⟨j, hj⟩ := he
      rcases (by omega : k % 4 = 0 ∨ k % 4 = 2) with h | h
      · exact h1 k h4 h
      · exact h2 k h4 h
    obtain ⟨p, q, hp, hq, h | h⟩ := key
    · exact hsum p q hp hq h
    · exact hdiff p q hp hq h
  · have h9 : 9 ≤ k := by
      by_contra h
      have hk2 : k % 2 = 1 := Nat.odd_iff.mp ho
      interval_cases k <;> first | omega | exact hnp (by norm_num)
    refine ⟨ho, by omega, ?_, ?_⟩
    · intro hp
      exact hsum (k - 2) 2 hp Nat.prime_two (by omega)
    · intro hp
      exact hdiff (k + 2) 2 hp Nat.prime_two (by omega)

end OMA.R_oeis_a099019_R1
