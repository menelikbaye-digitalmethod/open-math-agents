import OMAStatements.S_mo_209029

-- Reduction mo-209029.R1 of Every integer, and every positive integer?
-- Credit: @christos-h
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The question has two halves of very different difficulty, so they are separated here.

The rule picks the least admissible difference, which is the same as picking the least admissible
value. That makes the statement about values (`H3`) accessible to a least-missing-value argument:
if `n` is the least positive integer that never occurs, then from some index on `n - a k` is always
a difference used already, so all but boundedly many differences are negative, and a sequence of
nonnegative integers cannot decrease forever. `H3` is proved in the step file.

The statement about differences is split by sign (`0` is the difference `d 0`). No such argument
is known to us for `H1` and `H2`: in a computation of the first 20000 terms every positive
difference is used soon after it becomes the least unused one, while a negative difference can
stay unused for a long time (for example `-561` is first used at index 3115).
-/

namespace OMA.R_mo_209029_R1

/-- Every positive integer occurs among the differences. -/
def H1 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, 0 < z → ∃ k, d k = z

/-- Every negative integer occurs among the differences. -/
def H2 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, z < 0 → ∃ k, d k = z

/-- Every positive integer occurs among the values. -/
def H3 : Prop := ∀ a d : ℕ → ℤ, a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
      (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ z : ℤ, 0 < z → ∃ k, a k = z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_209029.main := by
  intro h1 h2 h3 a d ha hd hr
  refine ⟨fun z => ?_, h3 a d ha hd hr⟩
  rcases lt_trichotomy z 0 with hz | hz | hz
  · exact h2 a d ha hd hr z hz
  · exact ⟨0, by rw [hd, hz]⟩
  · exact h1 a d ha hd hr z hz

end OMA.R_mo_209029_R1
