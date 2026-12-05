import OMAStatements.S_oeis_a338489

-- Reduction oeis-a338489.R1 of A338489: triangular factorials.
-- Credit: @markgoho
-- Proves the four known solutions (n = 0, 1, 3, 5), proves the algebraic reduction
-- from n! = k(k+1)/2 to IsSquare (8 * n! + 1), rules out n = 2, 4, 6, 7, 8, 9, 10,
-- and splits the remaining range into the finite verification range 11 <= n <= 1000
-- and the asymptotic Diophantine range n > 1000.

namespace OMA.R_oeis_a338489_R1

/-- Finite verification: 8 * n! + 1 is not a square for 11 <= n <= 1000. -/
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 1000 → ¬ IsSquare (8 * n.factorial + 1)

/-- Asymptotic core: 8 * n! + 1 is not a square for n > 1000. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ¬ IsSquare (8 * n.factorial + 1)

private lemma isSquare_of_triangular {m k : ℕ} (h : m = k * (k + 1) / 2) :
    IsSquare (8 * m + 1) := by
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  have h2m : 2 * m = k * (k + 1) := by
    rw [h]
    exact Nat.mul_div_cancel' heven
  refine ⟨2 * k + 1, ?_⟩
  linarith

private lemma not_isSquare_between {m a : ℕ} (h1 : a ^ 2 < m) (h2 : m < (a + 1) ^ 2) :
    ¬ IsSquare m := by
  rintro ⟨r, rfl⟩
  have hlt1 : a < r := by nlinarith
  have hlt2 : r < a + 1 := by nlinarith
  omega

private lemma small_not_square (n : ℕ) (hn : n ≤ 10)
    (hne : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 3 ∧ n ≠ 5) :
    ¬ IsSquare (8 * n.factorial + 1) := by
  have hcases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_isSquare_between (a := 4) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · exact not_isSquare_between (a := 13) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · exact not_isSquare_between (a := 75) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · exact not_isSquare_between (a := 200) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · exact not_isSquare_between (a := 567) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · exact not_isSquare_between (a := 1703) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · exact not_isSquare_between (a := 5387) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338489.main := by
  intro h1 h2 n
  constructor
  · rintro ⟨k, hk⟩
    have hsq : IsSquare (8 * n.factorial + 1) := isSquare_of_triangular hk
    by_contra hne
    have hne' : n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 3 ∧ n ≠ 5 := by tauto
    by_cases h10 : n ≤ 10
    · exact small_not_square n h10 hne' hsq
    · by_cases h1000 : n ≤ 1000
      · exact h1 n (by omega) h1000 hsq
      · exact h2 n (by omega) hsq
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, by norm_num [Nat.factorial]⟩
    · exact ⟨1, by norm_num [Nat.factorial]⟩
    · exact ⟨3, by norm_num [Nat.factorial]⟩
    · exact ⟨15, by norm_num [Nat.factorial]⟩

end OMA.R_oeis_a338489_R1
