import Mathlib

/-!
# A linear generalized integral that annihilates zero-mean periodic functions

Source: https://mathoverflow.net/questions/235276
Credit: @joaonevess

What I want is a theory of generalized integration over ${\bf R}^d$ such that
compactly supported functions integrate to their usual value, while periodic
functions with mean value $0$ integrate to $0$; and I want this theory to apply
to a vector space of functions (that is, I want arbitrary linear combinations
of finitely many generalized-integrable functions to be generalized-integrable).

Is there (or could there be) such a theory?

The score-one answer describes a distributional approach on the line and
mentions multivariate distributions. The proof gives a direct construction
for every positive dimension. A product of translation differences annihilates
any finite sum of periodic functions by taking one nonzero period from each
summand. Each difference acts injectively on compactly supported functions,
so a compactly supported function in the periodic span is zero.

The ambient space is real-valued functions on $\mathbb R^d$ with pointwise
linear operations. Usual values are Lebesgue integrals, for compactly
supported functions with an ordinary integral. Multidimensional periodicity
uses a full-rank period lattice, specified by the vectors of a basis. Mean
zero means integrability and zero integral on a fundamental parallelepiped,
expressed in its unit-cube coordinates. The generalized integral is a
linear functional on a subspace containing both required classes.
-/

namespace OMA.S_mo_235276

open MeasureTheory

abbrev Coordinates (d : ℕ) := Fin d → ℝ

def PeriodicMeanZero {d : ℕ} (f : Coordinates d → ℝ) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (Coordinates d),
    (∀ i, Function.Periodic f (b i)) ∧
    IntegrableOn (fun x : Coordinates d => f (b.equivFun.symm x)) (Set.Icc 0 1) ∧
    (∫ x in Set.Icc (0 : Coordinates d) 1, f (b.equivFun.symm x)) = 0

theorem main :
    ∀ d : ℕ, 0 < d →
      ∃ (S : Submodule ℝ (Coordinates d → ℝ)) (J : S →ₗ[ℝ] ℝ),
        (∀ f : Coordinates d → ℝ, HasCompactSupport f → Integrable f →
          ∃ h : f ∈ S, J ⟨f, h⟩ = ∫ x, f x) ∧
        (∀ f : Coordinates d → ℝ, PeriodicMeanZero f →
          ∃ h : f ∈ S, J ⟨f, h⟩ = 0) := by
  sorry

end OMA.S_mo_235276
