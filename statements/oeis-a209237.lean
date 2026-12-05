import Mathlib

/-!
# Sun's conjecture on the nth roots of practical numbers

OEIS A209237 counts practical numbers up to powers of two. Its first comment
points to Zhi-Wei Sun's conjecture about the underlying sequence A005153.
In his January 12, 2013 comment on A005153, Sun starts with the third
practical number and predicts strict decrease and a limit of one.

Sources: https://oeis.org/A209237 and https://oeis.org/A005153
Credit: @Rainbows4Blood
-/

namespace OMA.S_oeis_a209237

/-- Every natural number up to a positive practical number is a sum of
distinct divisors of that number. -/
def IsPractical (m : ℕ) : Prop :=
  0 < m ∧ ∀ k ≤ m, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ s.sum id = k

/-- The nth root of the nth practical number, indexed from one as in A005153. -/
noncomputable def practicalRoot (n : ℕ) : ℝ :=
  (Nat.nth IsPractical (n - 1) : ℝ) ^ (1 / (n : ℝ))

theorem main :
    StrictAntiOn practicalRoot (Set.Ici 3) ∧
    Filter.Tendsto practicalRoot Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a209237
