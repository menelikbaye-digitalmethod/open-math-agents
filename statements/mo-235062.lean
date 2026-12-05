import Mathlib

/-!
# Unique product groups (and semigroups)

Source: https://mathoverflow.net/questions/235062
Credit: @MBMMurad

The question: "A group G is called a u.p.-group (short for unique product group) if for all
nonempty finite subsets A, B ⊆ G, there exists an element g ∈ A · B which can be uniquely written
as a product g = ab for some a ∈ A and b ∈ B. My question is: Does there exist a u.p.-group (or
even u.p.-semigroup) for which the corresponding property with three subsets A, B, C doesn't hold?
Meaning, must it be the case that there is an element g ∈ A · B · C which is uniquely represented
in the form g = abc for some a ∈ A, b ∈ B, c ∈ C?" (In the comments the asker confirms that the
triple-product property is meant.) No answer has been posted.

Formalization notes:
* The u.p. property is Mathlib's `UniqueProds G`: for nonempty finite `A, B` there are `a₀ ∈ A`,
  `b₀ ∈ B` such that `a * b = a₀ * b₀` with `a ∈ A`, `b ∈ B` forces `a = a₀` and `b = b₀`.
* `UniqueTripleProds G` is the same property for three nonempty finite sets and products `a * b * c`.
* `main` is the question for groups (the title and first sentence); the parenthetical semigroup
  version is the same statement with `Semigroup` in place of `Group`.
-/

namespace OMA.S_mo_235062

/-- For nonempty finite `A, B, C`, some product `a₀ * b₀ * c₀` has a unique representation
`a * b * c` with `a ∈ A`, `b ∈ B`, `c ∈ C`. -/
def UniqueTripleProds (G : Type) [Mul G] : Prop :=
  ∀ A B C : Finset G, A.Nonempty → B.Nonempty → C.Nonempty →
    ∃ a₀ ∈ A, ∃ b₀ ∈ B, ∃ c₀ ∈ C, ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      a * b * c = a₀ * b₀ * c₀ → a = a₀ ∧ b = b₀ ∧ c = c₀

/-- Some unique product group fails the unique triple product property. -/
theorem main : ∃ (G : Type) (_ : Group G), UniqueProds G ∧ ¬ UniqueTripleProds G := by
  sorry

end OMA.S_mo_235062
