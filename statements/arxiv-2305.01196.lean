import Mathlib

namespace OMA.S_arxiv_2305_01196

abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℂ

/-- A polynomial representation specifies a commuting tuple by its images of
the coordinate variables. Conversely commuting operators define polynomial evaluation. -/
abbrev Tuple (m : ℕ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :=
  Poly m →ₐ[ℂ] (X →L[ℂ] X)

noncomputable def orbit {m k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : Tuple m X) (u : Fin k → X) : (Fin k → Poly m) →ₗ[ℂ] X where
  toFun p := ∑ j, A (p j) (u j)
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.smul_sum]

def SimultaneouslySimilar {m : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (A B : Tuple m X) :=
  ∃ S : X ≃L[ℂ] X, ∀ i x, S (A (MvPolynomial.X i) x) = B (MvPolynomial.X i) (S x)

/-- Simultaneous similarity of commuting operator tuples. The polynomial-orbit norm criterion holds in Banach spaces, and in finite dimension equality of annihilating relations suffices (Theorems 2.3 and 3.2). -/
theorem main :
    ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (m k : ℕ) (A B : Tuple m X) (u : Fin k → X), DenseRange (orbit A u) →
      (SimultaneouslySimilar A B ↔ ∃ v : Fin k → X, DenseRange (orbit B v) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ p, ‖orbit A u p‖ ≤ c * ‖orbit B v p‖ ∧
          ‖orbit B v p‖ ≤ c * ‖orbit A u p‖) ∧
      (FiniteDimensional ℂ X → (SimultaneouslySimilar A B ↔ ∃ v : Fin k → X,
        DenseRange (orbit B v) ∧ (orbit A u).ker = (orbit B v).ker)) := by sorry

end OMA.S_arxiv_2305_01196
