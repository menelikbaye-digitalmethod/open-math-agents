import Mathlib

/-!
# The quotient of the real general linear group by row permutations

Source: https://mathoverflow.net/questions/478118
Credit: @marcusbuffett

The quotient is locally Euclidean of dimension (n^2): changing the
order of the rows is a free finite action. The quotient map is a
covering, and the action on the ambient Euclidean coordinates is by
smooth linear maps.
-/

open Matrix
open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_478118

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev InvertibleMatrix (n : ℕ) := {A : Mat n // A.det ≠ 0}

def permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : InvertibleMatrix n) : InvertibleMatrix n :=
  ⟨A.val.submatrix σ.symm id, by
    rw [Matrix.det_permute]
    exact mul_ne_zero (show ((Equiv.Perm.sign σ.symm : ℤˣ) : ℝ) ≠ 0 by
      exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ.symm))) A.property⟩

def rowSetoid (n : ℕ) : Setoid (InvertibleMatrix n) where
  r A B := ∃ σ : Equiv.Perm (Fin n), permute σ A = B
  iseqv := by
    constructor
    · intro A
      exact ⟨1, by apply Subtype.ext; rfl⟩
    · rintro A B ⟨σ, rfl⟩
      exact ⟨σ.symm, by apply Subtype.ext; ext i j; simp [permute]⟩
    · rintro A B C ⟨σ, rfl⟩ ⟨τ, rfl⟩
      exact ⟨τ * σ, by apply Subtype.ext; rfl⟩

theorem main :
    ∀ n : ℕ,
      IsCoveringMap (Quotient.mk (rowSetoid n)) ∧
      T2Space (Quotient (rowSetoid n)) ∧
      SecondCountableTopology (Quotient (rowSetoid n)) ∧
      Module.finrank ℝ (Mat n) = n * n ∧
      ∃ C : ChartedSpace (Mat n) (Quotient (rowSetoid n)),
        ∀ e ∈ C.atlas, ∀ e' ∈ C.atlas,
          ContDiffOn ℝ ⊤ (e.symm.trans e') (e.symm.trans e').source := by
  sorry

end OMA.S_mo_478118
