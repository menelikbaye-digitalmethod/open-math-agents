import Mathlib

/-!
# Nonvanishing of the Euler characteristic of a subfactor planar algebra

Source: https://mathoverflow.net/questions/265306

The biprojection lattice of the planar algebra of an irreducible
finite-index inclusion `N ⊆ M` is represented by the finite lattice of
intermediate von Neumann algebras. The weight at `P` is the Jones
index `[M:P]`, expressed as the reciprocal of the best Pimsner–Popa
constant. The question asks whether the negative sum of these weights
against the top column of the lattice Möbius function can vanish.

The ambient type II₁ factor is represented with a faithful tracial
unit vector, as in its standard representation.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_265306

open Set
open scoped InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The relative commutant of `N` in `M` consists of scalars. -/
def IsIrreducible (N M : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ M, (∀ a ∈ N, a * x = x * a) → ∃ z : ℂ, x = z • (1 : H →L[ℂ] H)

/-- The normal vector state in the chosen representation. -/
noncomputable def traceValue (ξ : H) (x : H →L[ℂ] H) : ℂ :=
  ⟪ξ, x ξ⟫_ℂ

/-- A Pimsner–Popa lower bound for the trace-preserving expectation onto `P`. -/
def IsIndexBound (ξ : H) (P M : VonNeumannAlgebra H) (c : ℝ) : Prop :=
  0 ≤ c ∧
    ∃ E : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
      (∀ x, (E x : H →L[ℂ] H) ∈ P) ∧
      (∀ a : M.toStarSubalgebra, (a : H →L[ℂ] H) ∈ P → E a = a) ∧
      (∀ a b x : M.toStarSubalgebra, (a : H →L[ℂ] H) ∈ P →
        (b : H →L[ℂ] H) ∈ P → E (a * x * b) = a * E x * b) ∧
      (∀ x : M.toStarSubalgebra, traceValue ξ (E x) = traceValue ξ x) ∧
      (∀ x : M.toStarSubalgebra,
        ((E (star x * x) : H →L[ℂ] H) -
          (c : ℂ) • ((star x * x : M.toStarSubalgebra) : H →L[ℂ] H)).IsPositive)

/-- The index of an intermediate factor, via the optimal lower bound. -/
noncomputable def jonesIndex (ξ : H) (P M : VonNeumannAlgebra H) : ℝ :=
  (sSup {c : ℝ | IsIndexBound ξ P M c})⁻¹

/-- The recurrence for the top column of the Möbius function of `[N,M]`. -/
def IsTopMobius (N M : VonNeumannAlgebra H) (S : Finset (VonNeumannAlgebra H))
    (μ : VonNeumannAlgebra H → ℤ) : Prop := by
  classical
  exact μ M = 1 ∧ ∀ P ∈ Ico N M, (∑ Q ∈ S.filter (fun Q => P ≤ Q), μ Q) = 0

/-- The index-weighted Möbius sum of every irreducible finite-index inclusion is nonzero. -/
theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ (N M : VonNeumannAlgebra H) (ξ : H),
        N ≤ M → IsIrreducible N M → ¬ FiniteDimensional ℂ M.toStarSubalgebra →
        ‖ξ‖ = 1 →
        (∀ x : M.toStarSubalgebra, (x : H →L[ℂ] H) ξ = 0 → x = 0) →
        (∀ x y : M.toStarSubalgebra, traceValue ξ (x * y) = traceValue ξ (y * x)) →
        (∃ c > (0 : ℝ), IsIndexBound ξ N M c) →
        ∀ (S : Finset (VonNeumannAlgebra H)) (μ : VonNeumannAlgebra H → ℤ),
          (S : Set (VonNeumannAlgebra H)) = Icc N M → IsTopMobius N M S μ →
          -(∑ P ∈ S, (μ P : ℝ) * jonesIndex ξ P M) ≠ 0 := by
  sorry

end OMA.S_mo_265306
