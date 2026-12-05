import Mathlib

/-!
# The Hilali inequality at the radius of convergence

Source: https://arxiv.org/html/2007.01490
Credit: @romechenko

Question 4.3 of Toshihiro Yamaguchi and Shoji Yokura. The homotopical
series starts in degree two. The homological polynomial starts with one
in degree zero and has no linear term because the space is simply connected.
The radius is the supremum of the nonnegative real arguments at which the
homotopical series is summable.
-/

namespace OMA.S_arxiv_2007_01490

open scoped TensorProduct

noncomputable abbrev rationalHomology (X : Type) [TopologicalSpace X] (k : ℕ) :
    ModuleCat ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- The rational homotopy group in degree `k + 2`. -/
abbrev rationalHomotopy {X : Type} [TopologicalSpace X] (x : X) (k : ℕ) :=
  ℚ ⊗[ℤ] Additive (HomotopyGroup.Pi (k + 2) X x)

noncomputable def homotopyTerm {X : Type} [TopologicalSpace X]
    (x : X) (t : ℝ) (k : ℕ) : ℝ :=
  (Module.finrank ℚ (rationalHomotopy x k) : ℝ) * t ^ (k + 2)

noncomputable def homologyPolynomial (X : Type) [TopologicalSpace X] (t : ℝ) : ℝ :=
  1 + ∑' k : ℕ, (Module.finrank ℚ (rationalHomology X (k + 2)) : ℝ) * t ^ (k + 2)

def IsRationallyHyperbolic {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  (∀ k, Module.Finite ℚ (rationalHomology X k)) ∧
  (∀ k, Module.Finite ℚ (rationalHomotopy x k)) ∧
  {k : ℕ | 0 < Module.finrank ℚ (rationalHomology X k)}.Finite ∧
  {k : ℕ | 0 < Module.finrank ℚ (rationalHomotopy x k)}.Infinite

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X),
      IsRationallyHyperbolic x → ∀ r : ℝ,
        IsLUB {t : ℝ | 0 ≤ t ∧ Summable (homotopyTerm x t)} r →
        Summable (homotopyTerm x r) →
        (∑' k, homotopyTerm x r k) ≤ homologyPolynomial X r := by
  sorry

end OMA.S_arxiv_2007_01490
