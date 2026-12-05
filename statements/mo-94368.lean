import Mathlib

/-!
# Genericity of sets without unique mean value

Source: https://mathoverflow.net/questions/94368
Credit: @harryxo

The question asks for a probabilistic interpretation under which a generic subset of the
integers lacks a unique invariant mean value. The posted answer uses independent membership
events. Here each integer is included independently with probability one half.

Formalization notes
* A mean on the integers is represented by a nonnegative finitely additive probability on
  all subsets, invariant under every integer translation. This is the set-function form of
  an invariant mean on bounded real functions, obtained by evaluating on indicators.
* Mathlib's set Bernoulli law on all integers models the independent membership events.
  The conclusion asks for two invariant means whose evaluations on the sampled set differ.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_94368

structure InvariantMean where
  value : Set ℤ → ℝ
  nonneg : ∀ A, 0 ≤ value A
  univ : value Set.univ = 1
  add_union : ∀ A B, Disjoint A B → value (A ∪ B) = value A + value B
  translate : ∀ (A : Set ℤ) (t : ℤ), value {z | z + t ∈ A} = value A

theorem main :
    ∀ᵐ A ∂setBernoulli (Set.univ : Set ℤ) ⟨1 / 2, by norm_num⟩,
      ∃ m₁ m₂ : InvariantMean, m₁.value A ≠ m₂.value A := by
  sorry

end OMA.S_mo_94368
