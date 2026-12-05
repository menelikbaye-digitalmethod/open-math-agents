import Mathlib

/-!
# Rectangular interval partitions for ideals on the square of the naturals

Source: https://mathoverflow.net/questions/107354
Credit: @harryxo

The question asks for general situations in which the two-dimensional analogue of
Talagrand's interval partition theorem holds. The sufficient condition here is that the
ideal is a Fubini sum of meagre ideals on the naturals over a meagre ideal on the naturals.

Formalization notes:
* An ideal on the naturals is an order ideal of the lattice of sets of naturals.
  Meagreness uses its characteristic functions in the product space `ℕ → Bool`.
* Fubini sum membership means that the set of row indices whose fiber is outside its
  row ideal belongs to the outer ideal. The row ideals may vary with the index.
* A strictly increasing sequence of endpoints starting at zero defines a partition into
  nonempty half-open intervals. The two successive quantifiers express that for infinitely
  many row blocks there are infinitely many column blocks whose rectangle lies in `A`.
-/

namespace OMA.S_mo_107354

/-- Meagreness in Cantor space under the identification by characteristic functions. -/
def IsMeagreIdeal (I : Order.Ideal (Set ℕ)) : Prop :=
  IsMeagre {f : ℕ → Bool | {n | f n = true} ∈ I}

/-- The interval with index `n` in a partition specified by its endpoints. -/
def block (p : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  Set.Ico (p n) (p (n + 1))

/-- The rows of `A` whose fibers lie outside their corresponding ideals. -/
def largeRows (J : ℕ → Order.Ideal (Set ℕ)) (A : Set (ℕ × ℕ)) : Set ℕ :=
  {x | {y | (x, y) ∈ A} ∉ J x}

theorem main : ∀ (I : Order.Ideal (Set ℕ)) (J : ℕ → Order.Ideal (Set ℕ)),
    IsMeagreIdeal I → (∀ x, IsMeagreIdeal (J x)) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 0 ∧ StrictMono p ∧ StrictMono q ∧
      ∀ A : Set (ℕ × ℕ),
        (∀ M : ℕ, ∃ m ≥ M, ∀ N : ℕ, ∃ n ≥ N, block p m ×ˢ block q n ⊆ A) →
        largeRows J A ∉ I := by
  sorry

end OMA.S_mo_107354
