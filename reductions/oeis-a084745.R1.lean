import OMAStatements.S_oeis_a084745

/-!
Reduction of OEIS A084745 (every n >= 2 has some k >= 1 with n^k - k prime) to the
finite range 2 <= n <= 21 (including the 19-digit case n = 11, k = 18) and a
strengthened open tail n > 21 where n - 1, n^2 - 2, n^3 - 3, and n^4 - 4 are all
non-prime.
-/
-- Credit: @gblacher2

open OMA.S_oeis_a084745

namespace OMA.R_oeis_a084745_R1

/-- The finite range 2 <= n <= 21. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 21 → 2 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n ^ k - k).Prime

/-- The strengthened open tail: n > 21 where k = 1, 2, 3, 4 do not yield a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 < n → ¬ (n - 1).Prime → ¬ (n ^ 2 - 2).Prime → ¬ (n ^ 3 - 3).Prime →
    ¬ (n ^ 4 - 4).Prime → ∃ k : ℕ, 1 ≤ k ∧ (n ^ k - k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084745.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 21 n with hgt | hle
  · by_cases hp1 : (n - 1).Prime
    · exact ⟨1, by omega, by simpa using hp1⟩
    · by_cases hp2 : (n ^ 2 - 2).Prime
      · exact ⟨2, by omega, hp2⟩
      · by_cases hp3 : (n ^ 3 - 3).Prime
        · exact ⟨3, by omega, hp3⟩
        · by_cases hp4 : (n ^ 4 - 4).Prime
          · exact ⟨4, by omega, hp4⟩
          · exact h2 n hgt hp1 hp2 hp3 hp4
  · exact h1 n hle hn

end OMA.R_oeis_a084745_R1
