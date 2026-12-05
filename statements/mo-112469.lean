import Mathlib

/-!
# Characterization of the elements of an infinite simple group

Source: https://mathoverflow.net/questions/112469/characterization-of-the-elements-of-an-infinite-simple-group
Credit: @romechenko

Stefan Kohl's question, also Problem 17.59 of the Kourovka Notebook.
On the residue class r + mℤ, an affine map has the form r + km ↦ a k + b.
Here b is the image of r and a is the difference of the images of r + m and r.
-/

namespace OMA.S_mo_112469

def residueClass (r m : ℤ) : Set ℤ :=
  Set.range fun k : ℤ => r + k * m

def IsClassTransposition (f : Equiv.Perm ℤ) : Prop :=
  ∃ r₁ r₂ m₁ m₂ : ℤ,
    0 ≤ r₁ ∧ r₁ < m₁ ∧ 0 ≤ r₂ ∧ r₂ < m₂ ∧
    Disjoint (residueClass r₁ m₁) (residueClass r₂ m₂) ∧
    (∀ k : ℤ, f (r₁ + k * m₁) = r₂ + k * m₂ ∧ f (r₂ + k * m₂) = r₁ + k * m₁) ∧
    (∀ x, x ∉ residueClass r₁ m₁ → x ∉ residueClass r₂ m₂ → f x = x)

def classTranspositionGroup : Subgroup (Equiv.Perm ℤ) :=
  Subgroup.closure {f | IsClassTransposition f}

def IsResidueClassWiseAffine (f : Equiv.Perm ℤ) : Prop :=
  ∃ m : ℤ, 0 < m ∧
    ∀ r : ℤ, 0 ≤ r → r < m → ∃ a b : ℤ, ∀ k : ℤ, f (r + k * m) = a * k + b

theorem main :
    ∀ f : Equiv.Perm ℤ,
      f ∈ classTranspositionGroup ↔
        IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x := by
  sorry

end OMA.S_mo_112469
