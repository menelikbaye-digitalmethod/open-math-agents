import OMAReductions.R_OeisA77408_conjecture_R1

-- Step OeisA77408.conjecture.R1.H1: hypothesis H1 of reduction OeisA77408.conjecture.R1
-- Credit: @AaronAugust2
-- H1 := ∀ n : ℕ, n ≤ 40 → ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n)

-- None of the first 41 terms of the base-3 Reverse and Add trajectory of 103 is a
-- base-3 palindrome. Every check compares the term a n with its base-3 digit
-- reversal revBase 3 (a n), a plain kernel computation (a 40 has 29 base-3 digits).

/-- Base-3 palindromicity of a natural number is decided by comparing it with its
base-3 digit reversal (this is the definition of IsBasePalindrome). -/
instance palDec3 (m : ℕ) : Decidable (OeisA77408.IsBasePalindrome 3 m) :=
  Nat.decEq m (OeisA77408.revBase 3 m)

/-- The negation of base-3 palindromicity is decidable by case analysis. -/
instance notPalDec3 (m : ℕ) : Decidable (¬ OeisA77408.IsBasePalindrome 3 m) :=
  match palDec3 m with
  | isTrue h => isFalse (fun hn => hn h)
  | isFalse h => isTrue h

/-- The finite verification: none of the terms a n for n at most 40 equals its base-3
digit reversal, so none is a base-3 palindrome. One kernel computation. -/
theorem oma_check : ∀ n ∈ List.range 41, ¬ OeisA77408.IsBasePalindrome 3 (OeisA77408.a n) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R1.H1 := by
  intro n hn
  exact oma_check n (List.mem_range.mpr (by omega))
