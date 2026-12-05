import OMAStatements.S_oeis_a356741

-- Reduction oeis-a356741.R1: finite range up to 1000 plus open tail.
-- The open tail only keeps primes q with q + 2, q + 6 and q + 30 all composite,
-- since primorial 2 = 2, primorial 3 = 6 and primorial 5 = 30.
-- Origin: unsubmitted/e8c + antigravity/gemini-4-neon; tail strengthening by LTS Neon 2.
-- Credit: @gblacher2

namespace OMA.R_oeis_a356741_R1

/-- Finite range (q ≤ 1000). -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ 1000 → ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

/-- Open tail (beyond 1000), outside the cases p = 2, 3, 5. -/
def H2 : Prop :=
  ∀ q : ℕ, 1000 < q → q.Prime → q ≠ 2 → ¬ (q + 2).Prime → ¬ (q + 6).Prime → ¬ (q + 30).Prime →
    ∃ p : ℕ, p.Prime ∧ (q + primorial p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356741.main := by
  intro h1 h2 q hp0 hp1
  have hP2 : primorial 2 = 2 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have hP3 : primorial 3 = 6 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  have hP5 : primorial 5 = 30 := by norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]
  rcases Nat.lt_or_ge 1000 q with h | h
  · by_cases ha : (q + 2).Prime
    · exact ⟨2, Nat.prime_two, by rw [hP2]; exact ha⟩
    by_cases hb : (q + 6).Prime
    · exact ⟨3, Nat.prime_three, by rw [hP3]; exact hb⟩
    by_cases hc : (q + 30).Prime
    · exact ⟨5, Nat.prime_five, by rw [hP5]; exact hc⟩
    exact h2 q h hp0 hp1 ha hb hc
  · exact h1 q hp0 hp1 h

end OMA.R_oeis_a356741_R1
