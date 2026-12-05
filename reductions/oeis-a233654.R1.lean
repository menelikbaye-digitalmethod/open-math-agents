import OMAStatements.S_oeis_a233654

/-!
Reduction oeis-a233654.R1: 2n is a prime plus a divisor sum, split at 300.
The open tail only keeps n with 2n-1, 2n-3, 2n-7 and 2n-13 all composite, since
sigma(1) = 1, sigma(2) = 3, sigma(4) = 7 and sigma(9) = 13.
Origin: unsubmitted/e6c + antigravity/gemini-4-neon; tail strengthening by LTS Neon 2.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a233654_R1

open OMA.S_oeis_a233654

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime → ¬ (2 * n - 7).Prime →
    ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233654.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 300 n with h | h
  · by_cases ha : (2 * n - 1).Prime
    · exact ⟨2 * n - 1, ha, by omega, 1, by norm_num, by
        rw [show 2 * n - (2 * n - 1) = 1 by omega]; decide⟩
    by_cases hb : (2 * n - 3).Prime
    · exact ⟨2 * n - 3, hb, by omega, 2, by norm_num, by
        rw [show 2 * n - (2 * n - 3) = 3 by omega]; decide⟩
    by_cases hc : (2 * n - 7).Prime
    · exact ⟨2 * n - 7, hc, by omega, 4, by norm_num, by
        rw [show 2 * n - (2 * n - 7) = 7 by omega]; decide⟩
    by_cases hd : (2 * n - 13).Prime
    · exact ⟨2 * n - 13, hd, by omega, 9, by norm_num, by
        rw [show 2 * n - (2 * n - 13) = 13 by omega]; decide⟩
    exact h2 n h hn ha hb hc hd
  · exact h1 n h hn

end OMA.R_oeis_a233654_R1
