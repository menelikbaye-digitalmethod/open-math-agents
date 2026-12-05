import Mathlib

namespace OMA.S_mo_91700

open scoped ComplexOrder

/-- A C*-algebra `A` is simple if every closed two-sided *-ideal of `A` is either `{0}` or all of
`A`. -/
def IsSimpleCStar (A : Type) [CStarAlgebra A] : Prop :=
  ∀ S : Set A,
    IsClosed S →
    (0 : A) ∈ S →
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) →
    (∀ (c : ℂ) (x : A), x ∈ S → c • x ∈ S) →
    (∀ (a : A) (x : A), x ∈ S → a * x ∈ S) →
    (∀ (a : A) (x : A), x ∈ S → x * a ∈ S) →
    (∀ x ∈ S, star x ∈ S) →
    (∀ x ∈ S, x = 0) ∨ (∀ x : A, x ∈ S)

/-- Properties of orthogonality-preserving positive linear maps between unital C*-algebras
(MathOverflow 91700, Aaron Tikuisis):
1. For any unital C*-algebras `A, C` and any positive linear map `φ : A →ₚ[ℂ] C`:
   - The associativity identity `φ (a * b) * φ c = φ a * φ (b * c)` is equivalent to
     `φ a * φ b = φ 1 * φ (a * b)` for all `a, b : A`.
   - If `φ` preserves orthogonality (`a * b = 0 → φ a * φ b = 0`), then:
     (i) `φ (a * b) * φ c = φ a * φ (b * c)` for all `a, b, c : A`;
     (ii) `‖φ (a * b)‖ ≤ ‖a‖ * ‖φ b‖` for all `a, b : A`;
     the kernel `{a : A | φ a = 0}` is a closed two-sided *-ideal of `A`;
     (iii) if `A` is simple, then `‖φ a‖ = ‖a‖ * ‖φ 1‖` for all `a : A`.
2. Every full matrix C*-algebra `CStarMatrix (Fin n) (Fin n) ℂ` is simple.
3. Simplicity in (iii) is necessary: on `Fin 2 → ℂ`, there exists an orthogonality-preserving
   positive linear map `φ` and an element `a` with `‖φ a‖ < ‖a‖ * ‖φ 1‖`. -/
theorem main :
    (∀ {A C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (φ : A →ₚ[ℂ] C),
      ((∀ a b c : A, φ (a * b) * φ c = φ a * φ (b * c)) ↔
        (∀ a b : A, φ a * φ b = φ 1 * φ (a * b))) ∧
      ((∀ a b : A, a * b = 0 → φ a * φ b = 0) →
        (∀ a b c : A, φ (a * b) * φ c = φ a * φ (b * c)) ∧
        (∀ a b : A, ‖φ (a * b)‖ ≤ ‖a‖ * ‖φ b‖) ∧
        (IsClosed {a : A | φ a = 0} ∧
          (∀ a x : A, φ x = 0 → φ (a * x) = 0) ∧
          (∀ a x : A, φ x = 0 → φ (x * a) = 0) ∧
          (∀ x : A, φ x = 0 → φ (star x) = 0)) ∧
        (IsSimpleCStar A → ∀ a : A, ‖φ a‖ = ‖a‖ * ‖φ 1‖))) ∧
    (∀ n : ℕ, IsSimpleCStar (CStarMatrix (Fin n) (Fin n) ℂ)) ∧
    (∃ (φ : (Fin 2 → ℂ) →ₚ[ℂ] (Fin 2 → ℂ)) (a : Fin 2 → ℂ),
      (∀ x y : Fin 2 → ℂ, x * y = 0 → φ x * φ y = 0) ∧
      ‖φ a‖ < ‖a‖ * ‖φ 1‖) := by
  sorry

end OMA.S_mo_91700
