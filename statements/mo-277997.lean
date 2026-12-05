import Mathlib

/-! Source: https://mathoverflow.net/questions/277997 -/

namespace OMA.S_mo_277997

open scoped Cardinal

abbrev Tuples {S : Type*} (a : S → ℕ) (n : ℕ) := Σ r : S, Fin (a r) → Fin n

abbrev Structures {S : Type*} (a : S → ℕ) (n : ℕ) := Tuples a n → Bool

instance relabel {S : Type*} (a : S → ℕ) (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Structures a n) where
  smul σ R t := R ⟨t.1, σ.symm ∘ t.2⟩
  one_smul R := by funext ⟨r, t⟩; rfl
  mul_smul σ τ R := by funext ⟨r, t⟩; rfl

abbrev IsoTypes {S : Type*} (a : S → ℕ) (n : ℕ) :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Structures a n)

abbrev Fixed {S : Type*} (a : S → ℕ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :=
  {R : Structures a n // ∀ t : Tuples a n, R ⟨t.1, σ.symm ∘ t.2⟩ = R t}

/-- Relational structures on an n-element set are counted up to isomorphism by Burnside averaging over permutations. For an infinite space of labelled structures the finite permutation group does not change its cardinality. -/
theorem main : ∀ (S : Type*) (a : S → ℕ) (n : ℕ),
    (∀ [Finite (Tuples a n)],
      Nat.card (IsoTypes a n) =
        (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial) ∧
    (∀ [Infinite (Tuples a n)], #(IsoTypes a n) = 2 ^ #(Tuples a n)) := by sorry

end OMA.S_mo_277997
