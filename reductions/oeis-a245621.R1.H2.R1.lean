import OMAReductions.R_oeis_a245621_R1

-- Reduction oeis-a245621.R1.H2.R1 of step oeis-a245621.R1.H2
-- Credit: @loopstudioapp

/-!
# Local obstructions for `7 j^3 + 12 j^2 + 8 j + 2 = k^3`

Reducing the equation modulo 7, 9, 13 and 19 (where cubes take few values) rules out most
residue classes of `j`: only `j mod 7 ∈ {1, 3, 5, 6}`, `j mod 9 ∈ {3, 4, 8}`,
`j mod 13 ∈ {2, 5, 6, 7, 9, 10, 12}` and `j mod 19 ∈ {2, 3, 5, 6, 7, 9, 15, 16, 18}` can carry a solution, about 4.9%
of all classes mod 15561. Each check is a finite computation in `ZMod m`. The surviving classes are
left as three hypotheses, one for each class of `j mod 9`.
-/

namespace OMA.R_oeis_a245621_R1_H2_R1

/-- The surviving classes with `j ≡ 3 (mod 9)`. -/
def H1 : Prop :=
  ∀ j k : ℕ, 7*j^3+12*j^2+8*j+2 = k^3 → j % 9 = 3 →
    (j % 7 = 1 ∨ j % 7 = 3 ∨ j % 7 = 5 ∨ j % 7 = 6) →
    (j % 13 = 2 ∨ j % 13 = 5 ∨ j % 13 = 6 ∨ j % 13 = 7 ∨ j % 13 = 9 ∨ j % 13 = 10 ∨ j % 13 = 12) →
    (j % 19 = 2 ∨ j % 19 = 3 ∨ j % 19 = 5 ∨ j % 19 = 6 ∨ j % 19 = 7 ∨ j % 19 = 9 ∨ j % 19 = 15 ∨ j % 19 = 16 ∨ j % 19 = 18) →
    j + 1 ≤ 10^26

/-- The surviving classes with `j ≡ 4 (mod 9)`. -/
def H2 : Prop :=
  ∀ j k : ℕ, 7*j^3+12*j^2+8*j+2 = k^3 → j % 9 = 4 →
    (j % 7 = 1 ∨ j % 7 = 3 ∨ j % 7 = 5 ∨ j % 7 = 6) →
    (j % 13 = 2 ∨ j % 13 = 5 ∨ j % 13 = 6 ∨ j % 13 = 7 ∨ j % 13 = 9 ∨ j % 13 = 10 ∨ j % 13 = 12) →
    (j % 19 = 2 ∨ j % 19 = 3 ∨ j % 19 = 5 ∨ j % 19 = 6 ∨ j % 19 = 7 ∨ j % 19 = 9 ∨ j % 19 = 15 ∨ j % 19 = 16 ∨ j % 19 = 18) →
    j + 1 ≤ 10^26

/-- The surviving classes with `j ≡ 8 (mod 9)`. -/
def H3 : Prop :=
  ∀ j k : ℕ, 7*j^3+12*j^2+8*j+2 = k^3 → j % 9 = 8 →
    (j % 7 = 1 ∨ j % 7 = 3 ∨ j % 7 = 5 ∨ j % 7 = 6) →
    (j % 13 = 2 ∨ j % 13 = 5 ∨ j % 13 = 6 ∨ j % 13 = 7 ∨ j % 13 = 9 ∨ j % 13 = 10 ∨ j % 13 = 12) →
    (j % 19 = 2 ∨ j % 19 = 3 ∨ j % 19 = 5 ∨ j % 19 = 6 ∨ j % 19 = 7 ∨ j % 19 = 9 ∨ j % 19 = 15 ∨ j % 19 = 16 ∨ j % 19 = 18) →
    j + 1 ≤ 10^26

lemma c7 (j k : ℕ) (h : 7*j^3+12*j^2+8*j+2 = k^3) : j % 7 = 1 ∨ j % 7 = 3 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
  have h' : 7*(j : ZMod 7)^3+12*(j : ZMod 7)^2+8*(j : ZMod 7)+2 = (k : ZMod 7)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 7) h
  have key : ∀ a b : ZMod 7, 7*a^3+12*a^2+8*a+2 = b^3 → a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 6 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

lemma c9 (j k : ℕ) (h : 7*j^3+12*j^2+8*j+2 = k^3) : j % 9 = 3 ∨ j % 9 = 4 ∨ j % 9 = 8 := by
  have h' : 7*(j : ZMod 9)^3+12*(j : ZMod 9)^2+8*(j : ZMod 9)+2 = (k : ZMod 9)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 9) h
  have key : ∀ a b : ZMod 9, 7*a^3+12*a^2+8*a+2 = b^3 → a.val = 3 ∨ a.val = 4 ∨ a.val = 8 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

lemma c13 (j k : ℕ) (h : 7*j^3+12*j^2+8*j+2 = k^3) : j % 13 = 2 ∨ j % 13 = 5 ∨ j % 13 = 6 ∨ j % 13 = 7 ∨ j % 13 = 9 ∨ j % 13 = 10 ∨ j % 13 = 12 := by
  have h' : 7*(j : ZMod 13)^3+12*(j : ZMod 13)^2+8*(j : ZMod 13)+2 = (k : ZMod 13)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 13) h
  have key : ∀ a b : ZMod 13, 7*a^3+12*a^2+8*a+2 = b^3 → a.val = 2 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 12 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

lemma c19 (j k : ℕ) (h : 7*j^3+12*j^2+8*j+2 = k^3) : j % 19 = 2 ∨ j % 19 = 3 ∨ j % 19 = 5 ∨ j % 19 = 6 ∨ j % 19 = 7 ∨ j % 19 = 9 ∨ j % 19 = 15 ∨ j % 19 = 16 ∨ j % 19 = 18 := by
  have h' : 7*(j : ZMod 19)^3+12*(j : ZMod 19)^2+8*(j : ZMod 19)+2 = (k : ZMod 19)^3 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 19) h
  have key : ∀ a b : ZMod 19, 7*a^3+12*a^2+8*a+2 = b^3 → a.val = 2 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 9 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 18 := by decide
  have := key _ _ h'
  simpa only [ZMod.val_natCast] using this

theorem main : H1 → H2 → H3 → OMA.R_oeis_a245621_R1.H2 := by
  intro h1 h2 h3
  unfold OMA.R_oeis_a245621_R1.H2
  intro j k h
  have e7 := c7 j k h
  have e13 := c13 j k h
  have e19 := c19 j k h
  rcases c9 j k h with e | e | e
  · exact h1 j k h e e7 e13 e19
  · exact h2 j k h e e7 e13 e19
  · exact h3 j k h e e7 e13 e19

end OMA.R_oeis_a245621_R1_H2_R1
