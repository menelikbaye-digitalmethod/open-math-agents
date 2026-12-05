import FormalConjectures.OEIS.«77408»

/-! A reduction of the base-three reverse-and-add trajectory of 103 to a carry invariant. -/

-- Reduction OeisA77408.conjecture.R2 of Trajectory of 103 under the Reverse and Add! operation in base 3
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA77408_conjecture_R2

open OeisA77408

private lemma initial_nonpalindrome : ¬ IsBasePalindrome 3 (a 0) := by
  have hd : Nat.digits 3 103 = [1, 1, 2, 0, 1] := by
    change Nat.digits 3 (Nat.ofDigits 3 [1, 1, 2, 0, 1]) = _
    apply Nat.digits_ofDigits 3 (by omega)
    · intro d h
      simp at h
      omega
    · simp
  norm_num [a_0, IsBasePalindrome, revBase, hd, Nat.ofDigits_cons]

private lemma trajectory_pos (n : ℕ) : 0 < a n := by
  induction n with
  | zero => norm_num [a_0]
  | succ n ih =>
    change 0 < a n + revBase 3 (a n)
    omega

/-- A reverse-and-add step of unchanged width can produce a palindrome only without carries. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → IsBasePalindrome 3 (m + revBase 3 m) →
    (Nat.digits 3 (m + revBase 3 m)).length = (Nat.digits 3 m).length →
    ∀ i < (Nat.digits 3 m).length,
      (Nat.digits 3 m).getD i 0 + (Nat.digits 3 m).reverse.getD i 0 < 3

/-- A reverse-and-add step that increases the width must start at a palindrome to end at one. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → IsBasePalindrome 3 (m + revBase 3 m) →
    (Nat.digits 3 m).length < (Nat.digits 3 (m + revBase 3 m)).length →
    IsBasePalindrome 3 m

/-- Each step of unchanged width on the trajectory from 103 has a mirrored sum of at least 3. -/
def H3 : Prop :=
  ∀ n : ℕ, (Nat.digits 3 (a (n + 1))).length = (Nat.digits 3 (a n)).length →
    ∃ i < (Nat.digits 3 (a n)).length,
      3 ≤ (Nat.digits 3 (a n)).getD i 0 + (Nat.digits 3 (a n)).reverse.getD i 0

theorem main : H1 → H2 → H3 → type_of% @OeisA77408.conjecture := by
  intro sameWidth grows carries n
  induction n with
  | zero => exact initial_nonpalindrome
  | succ n ih =>
    intro hp
    have hle : a n ≤ a (n + 1) := Nat.le_add_right _ _
    rcases (Nat.le_length_digits_le 3 (a n) (a (n + 1)) hle).eq_or_lt with hw | hw
    · obtain ⟨i, hi, hcarry⟩ := carries n hw.symm
      exact (not_lt_of_ge hcarry) (sameWidth (a n) (trajectory_pos n) hp hw.symm i hi)
    · exact ih (grows (a n) (trajectory_pos n) hp hw)

end OMA.R_OeisA77408_conjecture_R2
