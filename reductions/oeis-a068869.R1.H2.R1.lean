import OMAReductions.R_oeis_a068869_R1

/-!
For odd composite n ≥ 9, n! + n^2 is never a square. This file checks the
first odd composites (n = 9, 15, 21, 25, 27) by placing each n! + n^2
strictly between two consecutive squares, and isolates the two remaining
ranges named in the statement comments: the finite mid-range 33 ≤ n ≤ 5000,
and the open tail n > 5000.
-/

namespace OMA.R_oeis_a068869_R1_H2_R1

/-- Odd composite n from 33 through 5000: n! + n^2 is not a square. -/
def H1 : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 5000 → Odd n → ¬ n.Prime → ¬ IsSquare (Nat.factorial n + n ^ 2)

/-- Odd composite n greater than 5000: n! + n^2 is not a square. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → Odd n → ¬ n.Prime → ¬ IsSquare (Nat.factorial n + n ^ 2)

lemma not_square_between {n a : ℕ} (hlo : a * a < n) (hhi : n < (a + 1) * (a + 1)) :
    ¬ IsSquare n := by
  rintro ⟨s, hs⟩
  rcases le_or_gt s a with h | h
  · have : s * s ≤ a * a := Nat.mul_le_mul h h
    omega
  · have : (a + 1) * (a + 1) ≤ s * s := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    omega

lemma not_square_nine : ¬ IsSquare (Nat.factorial 9 + 9 ^ 2) := by
  have hval : Nat.factorial 9 + 9 ^ 2 = 362961 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 602) (by norm_num) (by norm_num)

lemma not_square_fifteen : ¬ IsSquare (Nat.factorial 15 + 15 ^ 2) := by
  have hval : Nat.factorial 15 + 15 ^ 2 = 1307674368225 := by norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 1143535) (by norm_num) (by norm_num)

lemma not_square_twentyone : ¬ IsSquare (Nat.factorial 21 + 21 ^ 2) := by
  have hval : Nat.factorial 21 + 21 ^ 2 = 51090942171709440441 := by
    norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 7147792818) (by norm_num) (by norm_num)

lemma not_square_twentyfive : ¬ IsSquare (Nat.factorial 25 + 25 ^ 2) := by
  have hval : Nat.factorial 25 + 25 ^ 2 = 15511210043330985984000625 := by
    norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 3938427356614) (by norm_num) (by norm_num)

lemma not_square_twentyseven : ¬ IsSquare (Nat.factorial 27 + 27 ^ 2) := by
  have hval : Nat.factorial 27 + 27 ^ 2 = 10888869450418352160768000729 := by
    norm_num [Nat.factorial]
  rw [hval]
  exact not_square_between (a := 104349745809073) (by norm_num) (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a068869_R1.H2 := by
  intro h1 h2 n hn ho hnp
  have hodd : n % 2 = 1 := by
    obtain ⟨k, hk⟩ := ho
    omega
  by_cases h27 : n ≤ 27
  · have : n = 9 ∨ n = 15 ∨ n = 21 ∨ n = 25 ∨ n = 27 := by
      have h9 : 9 ≤ n := hn
      have : n.Prime ∨ n = 9 ∨ n = 15 ∨ n = 21 ∨ n = 25 ∨ n = 27 := by
        interval_cases n <;> first | exact Or.inl (by decide) | tauto
      tauto
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact not_square_nine
    · exact not_square_fifteen
    · exact not_square_twentyone
    · exact not_square_twentyfive
    · exact not_square_twentyseven
  · have h33 : 33 ≤ n := by
      by_cases h29 : n = 29
      · subst h29; exact (hnp (by decide)).elim
      by_cases h31 : n = 31
      · subst h31; exact (hnp (by decide)).elim
      omega
    by_cases h5k : n ≤ 5000
    · exact h1 n h33 h5k ho hnp
    · exact h2 n (by omega) ho hnp

end OMA.R_oeis_a068869_R1_H2_R1
