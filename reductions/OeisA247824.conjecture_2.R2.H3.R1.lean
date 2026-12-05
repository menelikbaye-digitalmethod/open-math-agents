import OMAReductions.R_OeisA247824_conjecture_2_R2

/-! Split the backward rank-trap computation into four independent slope bands.
Each band still uses the same 850 prime-count iterations, but can be certified and
further subdivided independently. -/

namespace OMA.R_OeisA247824_conjecture_2_R2_H3_R1

/-- Backward rank traps for slopes 15 through 18. -/
def H1 : Prop :=
  ∀ k : ℕ, 15 ≤ k → k ≤ 18 →
    ((fun b : ℕ => min b (Nat.primeCounting (k*(b+1322164)-20868473)))^[850]) 1748116320731 ≤
    (match k with
    | 16 => 1868339
    | 17 => 5440172
    | 18 => 13035616
    | 19 => 30841468
    | 20 => 74817962
    | 21 => 186410819
    | 22 => 473516561
    | 23 => 1217243869
    | 24 => 3150831589
    | 25 => 8190661754
    | 26 => 21351698676
    | 27 => 55776385170
    | 28 => 145951135246
    | 29 => 382482495585
    | 30 => 1003670521551
    | _ => 0)

/-- Backward rank traps for slopes 19 through 22. -/
def H2 : Prop :=
  ∀ k : ℕ, 19 ≤ k → k ≤ 22 →
    ((fun b : ℕ => min b (Nat.primeCounting (k*(b+1322164)-20868473)))^[850]) 1748116320731 ≤
    (match k with
    | 16 => 1868339
    | 17 => 5440172
    | 18 => 13035616
    | 19 => 30841468
    | 20 => 74817962
    | 21 => 186410819
    | 22 => 473516561
    | 23 => 1217243869
    | 24 => 3150831589
    | 25 => 8190661754
    | 26 => 21351698676
    | 27 => 55776385170
    | 28 => 145951135246
    | 29 => 382482495585
    | 30 => 1003670521551
    | _ => 0)

/-- Backward rank traps for slopes 23 through 26. -/
def H3 : Prop :=
  ∀ k : ℕ, 23 ≤ k → k ≤ 26 →
    ((fun b : ℕ => min b (Nat.primeCounting (k*(b+1322164)-20868473)))^[850]) 1748116320731 ≤
    (match k with
    | 16 => 1868339
    | 17 => 5440172
    | 18 => 13035616
    | 19 => 30841468
    | 20 => 74817962
    | 21 => 186410819
    | 22 => 473516561
    | 23 => 1217243869
    | 24 => 3150831589
    | 25 => 8190661754
    | 26 => 21351698676
    | 27 => 55776385170
    | 28 => 145951135246
    | 29 => 382482495585
    | 30 => 1003670521551
    | _ => 0)

/-- Backward rank traps for slopes 27 through 30. -/
def H4 : Prop :=
  ∀ k : ℕ, 27 ≤ k → k ≤ 30 →
    ((fun b : ℕ => min b (Nat.primeCounting (k*(b+1322164)-20868473)))^[850]) 1748116320731 ≤
    (match k with
    | 16 => 1868339
    | 17 => 5440172
    | 18 => 13035616
    | 19 => 30841468
    | 20 => 74817962
    | 21 => 186410819
    | 22 => 473516561
    | 23 => 1217243869
    | 24 => 3150831589
    | 25 => 8190661754
    | 26 => 21351698676
    | 27 => 55776385170
    | 28 => 145951135246
    | 29 => 382482495585
    | 30 => 1003670521551
    | _ => 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2.H3 := by
  intro h₁ h₂ h₃ h₄ k hlo hhi
  by_cases h18 : k ≤ 18
  · exact h₁ k hlo h18
  · by_cases h22 : k ≤ 22
    · exact h₂ k (by omega) h22
    · by_cases h26 : k ≤ 26
      · exact h₃ k (by omega) h26
      · exact h₄ k (by omega) hhi

end OMA.R_OeisA247824_conjecture_2_R2_H3_R1
