import Mathlib

/-!
# Injective $L_\infty(\mu)$ spaces non-isomorphic to a dual space

Source: https://mathoverflow.net/questions/211428 (M.González, 2015-07-13; CC BY-SA).
Credit: @Toolbloxindex

"Suppose that $L_\infty(\mu)$ is non-isomorphic to a dual space. Is it posible for $L_\infty(\mu)$ to be injective?"
The claim is that there exists such a measure with injective $L_\infty(\mu)$.

Conventions: The scalar field is ℝ. The measure is an arbitrary Mathlib measure on a
measurable space, with no finiteness assumption. $L_\infty(\mu)$ is Mathlib's `Lp` at
exponent `⊤`, with functions identified almost everywhere and the essential supremum norm.
An isomorphism is a continuous linear equivalence over ℝ. A dual is the space of
continuous linear functionals on a complete real normed space. Injectivity means that
every norm-one continuous linear map from a linear subspace of a real Banach space has
a norm-one extension to the whole space. The measurable space, preduals, and ambient
Banach spaces are taken in the same arbitrary universe.

Not stated here: The introductory implication from being isomorphic to a dual to
injectivity, its averaging argument, the examples of noninjective spaces, and the
discussion of $L_1(\mu)$ as a predual, including the finite set with finite and infinite
point masses.
-/

namespace OMA.S_mo_211428

universe u

/-- Every norm-one operator from a linear subspace of a Banach space extends with norm one. -/
def IsInjectiveBanachSpace (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) (T : Y →L[ℝ] E),
    (‖T‖ = 1 → ∃ S : X →L[ℝ] E, ‖S‖ = 1 ∧ ∀ y : Y, S (y : X) = T y)

theorem main :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (μ : @MeasureTheory.Measure Ω m),
      let E := MeasureTheory.Lp ℝ ⊤ μ
      (¬ ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F)
        (_ : CompleteSpace F), Nonempty (E ≃L[ℝ] (F →L[ℝ] ℝ))) ∧
      IsInjectiveBanachSpace E := by
  sorry

end OMA.S_mo_211428
