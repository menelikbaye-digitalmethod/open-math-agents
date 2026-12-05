import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Polynomiality of the normalized inverse Varchenko matrix
Source: https://mathoverflow.net/questions/378052 (CC BY-SA). Credit: @davidNbreslauer.

The indexed affine forms have nonzero normals, and may have repeated geometric
supports with either orientation. A chamber is a realized strict sign pattern:
its realizing set is a nonempty intersection of open half-spaces and is convex.
Two chambers differ at exactly those indices whose hyperplanes separate them.
The polynomial right-inverse identity clears the common denominator in the question.
-/
namespace OMA.S_mo_378052
open Matrix Polynomial
noncomputable section
open scoped Classical BigOperators Matrix

abbrev Point (d : ℕ) := Fin d → ℝ

def Chamber {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :=
  {P : Finset (Fin m) // ∃ x : Point d, ∀ i, if i ∈ P then c i < v i ⬝ᵥ x else v i ⬝ᵥ x < c i}

instance {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) : Fintype (Chamber v c) :=
  inferInstanceAs (Fintype {_P : Finset (Fin m) // _})

instance {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) : DecidableEq (Chamber v c) :=
  Classical.decEq _

def sep {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ} (P Q : Chamber v c) : ℕ :=
  ((P.val \ Q.val) ∪ (Q.val \ P.val)).card

def varchenko {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) :=
  fun P Q => X ^ (sep P Q)

def semigeneral {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (∃ x : Point d, ∀ i ∈ I, v i ⬝ᵥ x = c i) →
    LinearIndependent ℝ (fun i : I => v i.val)

theorem main : ∀ (d m : ℕ), 0 < d → ∀ (v : Fin m → Point d) (c : Fin m → ℝ),
    (∀ i, v i ≠ 0) →
    ((∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1-X^2 : Polynomial ℤ)^d) • (1 : Matrix _ _ _)) ↔
      semigeneral v c) := by
  sorry

end
end OMA.S_mo_378052
