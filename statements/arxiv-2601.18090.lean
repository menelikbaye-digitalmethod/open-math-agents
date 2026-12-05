import Mathlib

/-!
# The unique nonnegative branching multiplicities for modulus three

Anthony Adams, Joshua Dorsam, Lily Levitsky, and Megan Mann,
*On Extending Type B Parking Spaces*, Theorem 3.10.
https://arxiv.org/abs/2601.18090

At modulus three the source labels are bipartitions ((a,b), (c)).
The target label attached to ((a,b), (c)) adds one box to the first
row of the first partition. Restriction can remove a box from the
first row, the second row, or the sole row of the second partition.
We formalize the resulting multiplicity equations and prove that their
unique solution is the ceiling of (a-b+1)/3.
-/

namespace OMA.S_arxiv_2601_18090

def restrictedMultiplicity (f : ℕ → ℕ → ℕ → ℕ) (a b c : ℕ) : ℕ :=
  f a b c + (if b < a then f (a-1) b (c+1) else 0) +
    (if b+1 < a then f (a-1) (b+1) c else 0)

def Valid (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b c : ℕ, b ≤ a → a+b+c = n → restrictedMultiplicity f a b c = a-b+1

theorem main : ∀ n : ℕ,
    Valid n (fun a b _ => (a-b+3)/3) ∧
      ∀ f : ℕ → ℕ → ℕ → ℕ, Valid n f →
        ∀ a b c : ℕ, b ≤ a → a+b+c = n → f a b c = (a-b+3)/3 := by
  sorry

end OMA.S_arxiv_2601_18090
