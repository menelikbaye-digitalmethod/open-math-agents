import OMAReductions.R_OeisA247824_conjecture_2_R2

/-! Split the forward rank-trap computation into four independent slope bands.
Each band still uses the same 850 prime-count iterations, but can be certified and
further subdivided independently. -/

namespace OMA.R_OeisA247824_conjecture_2_R2_H2_R1

/-- Forward rank traps for slopes 16 through 19. -/
def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 19 →
    (match k with
    | 16 => 1868322
    | 17 => 5439831
    | 18 => 13035617
    | 19 => 30841311
    | 20 => 74817963
    | 21 => 186410820
    | 22 => 473516362
    | 23 => 1217243845
    | 24 => 3150831586
    | 25 => 8190661628
    | 26 => 21351698632
    | 27 => 55776385171
    | 28 => 145951135231
    | 29 => 382482495192
    | 30 => 1003670521498
    | _ => 1748116320732) ≤ ((fun a : ℕ => max a (min 1748116320732
        (Nat.primeCounting' (k*(a+1322164)-20868473)+1)))^[850]) 1

/-- Forward rank traps for slopes 20 through 23. -/
def H2 : Prop :=
  ∀ k : ℕ, 20 ≤ k → k ≤ 23 →
    (match k with
    | 16 => 1868322
    | 17 => 5439831
    | 18 => 13035617
    | 19 => 30841311
    | 20 => 74817963
    | 21 => 186410820
    | 22 => 473516362
    | 23 => 1217243845
    | 24 => 3150831586
    | 25 => 8190661628
    | 26 => 21351698632
    | 27 => 55776385171
    | 28 => 145951135231
    | 29 => 382482495192
    | 30 => 1003670521498
    | _ => 1748116320732) ≤ ((fun a : ℕ => max a (min 1748116320732
        (Nat.primeCounting' (k*(a+1322164)-20868473)+1)))^[850]) 1

/-- Forward rank traps for slopes 24 through 27. -/
def H3 : Prop :=
  ∀ k : ℕ, 24 ≤ k → k ≤ 27 →
    (match k with
    | 16 => 1868322
    | 17 => 5439831
    | 18 => 13035617
    | 19 => 30841311
    | 20 => 74817963
    | 21 => 186410820
    | 22 => 473516362
    | 23 => 1217243845
    | 24 => 3150831586
    | 25 => 8190661628
    | 26 => 21351698632
    | 27 => 55776385171
    | 28 => 145951135231
    | 29 => 382482495192
    | 30 => 1003670521498
    | _ => 1748116320732) ≤ ((fun a : ℕ => max a (min 1748116320732
        (Nat.primeCounting' (k*(a+1322164)-20868473)+1)))^[850]) 1

/-- Forward rank traps for slopes 28 through 31. -/
def H4 : Prop :=
  ∀ k : ℕ, 28 ≤ k → k ≤ 31 →
    (match k with
    | 16 => 1868322
    | 17 => 5439831
    | 18 => 13035617
    | 19 => 30841311
    | 20 => 74817963
    | 21 => 186410820
    | 22 => 473516362
    | 23 => 1217243845
    | 24 => 3150831586
    | 25 => 8190661628
    | 26 => 21351698632
    | 27 => 55776385171
    | 28 => 145951135231
    | 29 => 382482495192
    | 30 => 1003670521498
    | _ => 1748116320732) ≤ ((fun a : ℕ => max a (min 1748116320732
        (Nat.primeCounting' (k*(a+1322164)-20868473)+1)))^[850]) 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2.H2 := by
  intro h₁ h₂ h₃ h₄ k hlo hhi
  by_cases h19 : k ≤ 19
  · exact h₁ k hlo h19
  · by_cases h23 : k ≤ 23
    · exact h₂ k (by omega) h23
    · by_cases h27 : k ≤ 27
      · exact h₃ k (by omega) h27
      · exact h₄ k (by omega) hhi

end OMA.R_OeisA247824_conjecture_2_R2_H2_R1
