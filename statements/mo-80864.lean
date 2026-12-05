import Mathlib

/-!
# A left inverse for the comultiplication on a Hopf von Neumann algebra

Source: https://mathoverflow.net/questions/80864
Credit: Yemon Choi

The main question asks for a completely bounded linear retraction. The separate
normality question is obtained by replacing `false` with `true` in `AlwaysSplits`.
The source assumes injectivity, normality and coassociativity of a star homomorphism.
-/

namespace OMA.S_mo_80864

open scoped TensorProduct InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

/-- Completion in the Hilbert tensor product norm. -/
abbrev Square (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  UniformSpace.Completion (H ⊗[ℂ] H)

noncomputable def tensorVector (x y : H) : Square H :=
  ((x ⊗ₜ[ℂ] y : H ⊗[ℂ] H) : Square H)

/-- Elementary operators are characterized by their action on a total set. -/
def elementary (M : VonNeumannAlgebra H) : Set (Op (Square H)) :=
  {c | ∃ a b : M.toStarSubalgebra, ∀ x y : H,
    c (tensorVector x y) = tensorVector (a.val x) (b.val y)}

/-- The bicommutant of the elementary operators on the Hilbert space tensor square. -/
noncomputable def spatial (M : VonNeumannAlgebra H) : StarSubalgebra ℂ (Op (Square H)) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (elementary M))

def squareSummable (x : ℕ → H) : Prop := Summable (fun n => ‖x n‖ ^ 2)

/-- Every normal functional on a concrete von Neumann algebra is the restriction
of a sum of vector functionals with square-summable coefficient families. -/
def IsUltraweakFunctional (A : StarSubalgebra ℂ (Op H)) (f : A → ℂ) : Prop :=
  ∃ u v : ℕ → H, squareSummable u ∧ squareSummable v ∧
    ∀ a : A, f a = ∑' n, ⟪u n, a.val (v n)⟫_ℂ

def IsNormal {A : StarSubalgebra ℂ (Op H)} {B : StarSubalgebra ℂ (Op K)}
    (L : A →ₗ[ℂ] B) : Prop :=
  ∀ f : B → ℂ, IsUltraweakFunctional B f → IsUltraweakFunctional A (f ∘ L)

/-- A bound for the squared operator norm of a block operator on Hⁿ. -/
def AmplificationBound {n : ℕ} (a : Fin n → Fin n → Op H) (r : ℝ) : Prop :=
  ∀ v : Fin n → H, (∑ i, ‖∑ j, a i j (v j)‖^2) ≤ r^2 * ∑ j, ‖v j‖^2

def IsCompletelyBounded {A : StarSubalgebra ℂ (Op H)} {B : StarSubalgebra ℂ (Op K)}
    (L : A →ₗ[ℂ] B) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a : Fin n → Fin n → A) (r : ℝ), 0 ≤ r →
    AmplificationBound (fun i j => (a i j).val) r →
    AmplificationBound (fun i j => (L (a i j)).val) (C*r)

/-- Test the two coproduct iterates against three arbitrary vector functionals.
The witnesses are the rightmost and leftmost slices of the middle operator. -/
def IsCoassociative (M : VonNeumannAlgebra H) (D : M.toStarSubalgebra →ₗ[ℂ] spatial M) : Prop :=
  ∀ (x : M.toStarSubalgebra) (u v a b c d : H), ∃ y z : M.toStarSubalgebra,
    (∀ l r : H, ⟪l,y.val r⟫_ℂ =
      ⟪tensorVector l c, (D x).val (tensorVector r d)⟫_ℂ) ∧
    (∀ l r : H, ⟪l,z.val r⟫_ℂ =
      ⟪tensorVector u l, (D x).val (tensorVector v r)⟫_ℂ) ∧
    ⟪tensorVector u a, (D y).val (tensorVector v b)⟫_ℂ =
      ⟪tensorVector a c, (D z).val (tensorVector b d)⟫_ℂ

def AlwaysSplits (requireNormal : Bool) : Prop :=
  ∀ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (M : VonNeumannAlgebra H) (D : M.toStarSubalgebra →ₗ[ℂ] spatial M),
    (∀ x y, D (x*y) = D x * D y) → (∀ x, D (star x) = star (D x)) →
    Function.Injective D → IsNormal D → IsCoassociative M D →
    ∃ T : spatial M →ₗ[ℂ] M.toStarSubalgebra,
      IsCompletelyBounded T ∧ Function.LeftInverse T D ∧ (requireNormal = true → IsNormal T)

theorem main : AlwaysSplits false := by
  sorry

end OMA.S_mo_80864
