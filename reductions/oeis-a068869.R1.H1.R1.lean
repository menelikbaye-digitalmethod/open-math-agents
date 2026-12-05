import OMAReductions.R_oeis_a068869_R1

/-!
For even n ≥ 6, n! + n^2 is never a square. This file checks the first even
values (n = 6, 8, 10, 12, 14, 16) by placing each n! + n^2 strictly between
two consecutive squares, and isolates the two remaining ranges named in the
statement comments: the finite mid-range 18 ≤ n ≤ 5000, and the open tail
n > 5000.
-/

namespace OMA.R_oeis_a068869_R1_H1_R1

/-- Even n from 18 through 5000: n! + n^2 is not a square. -/
def H1 : Prop :=
  ∀ n : ℕ, 18 ≤ n → n ≤ 5000 → Even n → ¬ IsSquare (Nat.factorial n + n ^ 2)

/-- Even n greater than 5000: n! + n^2 is not a square. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → Even n → ¬ IsSquare (Nat.factorial n + n ^ 2)

lemma not_square_between {n a : ℕ} (hlo : a * a < n) (hhi : n < (a + 1) * (a + 1)) :
    ¬ IsSquare n := by
  rintro ⟨s, hs⟩
  rcases le_or_gt s a with h | h
  · have : s * s ≤ a * a := Nat.mul_le_mul h h
    omega
  · have : (a + 1) * (a + 1) ≤ s * s := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    omega

lemma not_square_six : ¬ IsSquare (Nat.factorial 6 + 6 ^ 2) := by
  have hval : Nat.factorial 6 + 6 ^ 2 = 756 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 27) (by norm_num) (by norm_num)

lemma not_square_eight : ¬ IsSquare (Nat.factorial 8 + 8 ^ 2) := by
  have hval : Nat.factorial 8 + 8 ^ 2 = 40384 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 200) (by norm_num) (by norm_num)

lemma not_square_ten : ¬ IsSquare (Nat.factorial 10 + 10 ^ 2) := by
  have hval : Nat.factorial 10 + 10 ^ 2 = 3628900 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 1904) (by norm_num) (by norm_num)

lemma not_square_twelve : ¬ IsSquare (Nat.factorial 12 + 12 ^ 2) := by
  have hval : Nat.factorial 12 + 12 ^ 2 = 479001744 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 21886) (by norm_num) (by norm_num)

lemma not_square_fourteen : ¬ IsSquare (Nat.factorial 14 + 14 ^ 2) := by
  have hval : Nat.factorial 14 + 14 ^ 2 = 87178291396 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 295259) (by norm_num) (by norm_num)

lemma not_square_sixteen : ¬ IsSquare (Nat.factorial 16 + 16 ^ 2) := by
  have hval : Nat.factorial 16 + 16 ^ 2 = 20922789888256 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 4574143) (by norm_num) (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a068869_R1.H1 := by
  intro h1 h2 n hn he
  have heven : n % 2 = 0 := by
    obtain ⟨k, rfl⟩ := he
    omega
  by_cases h16 : n ≤ 16
  · have : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 := by
      have h6 : 6 ≤ n := hn
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_square_six
    · exact not_square_eight
    · exact not_square_ten
    · exact not_square_twelve
    · exact not_square_fourteen
    · exact not_square_sixteen
  · have h18 : 18 ≤ n := by omega
    by_cases h5k : n ≤ 5000
    · exact h1 n h18 h5k he
    · exact h2 n (by omega) he

end OMA.R_oeis_a068869_R1_H1_R1
