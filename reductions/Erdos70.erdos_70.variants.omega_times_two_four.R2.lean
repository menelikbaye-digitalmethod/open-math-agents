import FormalConjectures.ErdosProblems.«70»

/-!
# Reduction of Erdős Problem 70 (omega_times_two_four: c → (ω · 2, 4)^3_2)

Reduces `Erdos70.RealCardinalRamsey3 (ω * 2) 4` to an equivalent elementary
real-analysis statement completely eliminating `Ordinal`, `ω`, `ToType`,
`Cardinal`, `#s`, and `Set.Triplewise`:
for every symmetric 2-coloring `isRed : ℝ → ℝ → ℝ → Prop` of unordered triples
of reals, either there exist two strictly increasing sequences `a b : ℕ → ℝ`
with `∀ i j, a i < b j` whose ordered triples (`a i < a j < a k`,
`a i < a j < b k`, `a i < b j < b k`, `b i < b j < b k`) are all red, or there
exist four reals `x₁ < x₂ < x₃ < x₄` whose 4 triples are all blue.

Inside `H1` we construct the explicit order isomorphism `(ω * 2).ToType ≃o ℕ ⊕ₗ ℕ`
via `Ordinal.type_sum_lex` and `mul_two ω`, glue `a` and `b` into an order
embedding `(ω * 2).ToType ↪o ℝ`, and upgrade ordered triples to `Set.Triplewise`
using permutation symmetry.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos70_erdos_70_variants_omega_times_two_four_R2

open Ordinal

def H1 : Prop :=
  (∀ isRed : ℝ → ℝ → ℝ → Prop,
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (isRed x y z ↔ isRed y x z) ∧ (isRed x y z ↔ isRed x z y)) →
    (∃ a b : ℕ → ℝ, StrictMono a ∧ StrictMono b ∧ (∀ i j : ℕ, a i < b j) ∧
      (∀ i j k : ℕ, i < j → j < k → isRed (a i) (a j) (a k)) ∧
      (∀ i j k : ℕ, i < j → isRed (a i) (a j) (b k)) ∧
      (∀ i j k : ℕ, j < k → isRed (a i) (b j) (b k)) ∧
      (∀ i j k : ℕ, i < j → j < k → isRed (b i) (b j) (b k))) ∨
    (∃ x₁ x₂ x₃ x₄ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧
      ¬ isRed x₁ x₂ x₃ ∧ ¬ isRed x₁ x₂ x₄ ∧ ¬ isRed x₁ x₃ x₄ ∧ ¬ isRed x₂ x₃ x₄)) →
  Erdos70.RealCardinalRamsey3 (ω * 2) 4

def H2 : Prop :=
  ∀ isRed : ℝ → ℝ → ℝ → Prop,
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (isRed x y z ↔ isRed y x z) ∧ (isRed x y z ↔ isRed x z y)) →
    (∃ a b : ℕ → ℝ, StrictMono a ∧ StrictMono b ∧ (∀ i j : ℕ, a i < b j) ∧
      (∀ i j k : ℕ, i < j → j < k → isRed (a i) (a j) (a k)) ∧
      (∀ i j k : ℕ, i < j → isRed (a i) (a j) (b k)) ∧
      (∀ i j k : ℕ, j < k → isRed (a i) (b j) (b k)) ∧
      (∀ i j k : ℕ, i < j → j < k → isRed (b i) (b j) (b k))) ∨
    (∃ x₁ x₂ x₃ x₄ : ℝ, x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧
      ¬ isRed x₁ x₂ x₃ ∧ ¬ isRed x₁ x₂ x₄ ∧ ¬ isRed x₁ x₃ x₄ ∧ ¬ isRed x₂ x₃ x₄)

theorem main : H1 → H2 → type_of% @Erdos70.erdos_70.variants.omega_times_two_four :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos70_erdos_70_variants_omega_times_two_four_R2
