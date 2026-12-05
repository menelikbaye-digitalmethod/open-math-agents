import FormalConjectures.ErdosProblems.«477»

namespace OMA.R_Erdos477_erdos_477_variants_X_pow_three_R1

/--
Reduces Erdős Problem 477 for `X ^ 3` (nonexistence of an additive complement to integer cubes)
to elementary integer arithmetic: eliminates `Polynomial`, `eval`, `×ˢ`, and `∃!`, normalizes
`0 ∈ A` via translation invariance, and ensures `∃ a ∈ A, 0 < a` via negation symmetry `A ↦ -A`
together with `2 ∉ {k ^ 3 | k : ℤ}`.
-/
def H1 : Prop :=
  (¬ ∃ A : Set ℤ, 0 ∈ A ∧ (∃ a ∈ A, 0 < a) ∧
    (∀ z : ℤ, ∃ k : ℤ, z - k ^ 3 ∈ A) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x y : ℤ, a - b ≠ x ^ 3 - y ^ 3)) →
  letI f : Polynomial ℤ := Polynomial.X ^ 3
  ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2

def H2 : Prop :=
  ¬ ∃ A : Set ℤ, 0 ∈ A ∧ (∃ a ∈ A, 0 < a) ∧
    (∀ z : ℤ, ∃ k : ℤ, z - k ^ 3 ∈ A) ∧
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x y : ℤ, a - b ≠ x ^ 3 - y ^ 3)

theorem main : H1 → H2 → type_of% @Erdos477.erdos_477.variants.X_pow_three :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos477_erdos_477_variants_X_pow_three_R1
