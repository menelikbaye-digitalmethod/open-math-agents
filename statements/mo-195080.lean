import Mathlib

/-!
# Boundedness of the primal spread under Goldbach

Source: https://mathoverflow.net/questions/195080
Author: Sylvain JULIEN

The offset is the least nonnegative r for which m - r and m + r are
prime. The Goldbach hypothesis ensures this offset exists for m ≥ 2.
Only indices with m - i ≥ 2 enter the spread. Bounding every admissible
radius is equivalent to bounding the supremum of the radii.
-/

namespace OMA.S_mo_195080

def IsGoldbachOffset (m r : ℕ) : Prop :=
  r ≤ m ∧ Nat.Prime (m - r) ∧ Nat.Prime (m + r)

noncomputable def offset (m : ℕ) : ℕ :=
  sInf {r : ℕ | IsGoldbachOffset m r}

theorem main :
    (∀ m : ℕ, 2 ≤ m → ∃ r, IsGoldbachOffset m r) →
      ∃ B : ℕ, ∀ m k : ℕ, k + 2 ≤ m →
        (∀ i ≤ k, offset (m + i) = offset (m - i)) → k ≤ B := by
  sorry

end OMA.S_mo_195080
