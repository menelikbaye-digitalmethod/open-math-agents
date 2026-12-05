import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.SetTheory.Cardinal.NatCard

namespace OMA.S_arxiv_2506_06463

def Exceptional {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let B : Matrix (Fin n) (Fin n) ℚ := A.map (fun x : ℤ => (x : ℚ))
  ¬ Nonempty (B.charpoly.Gal ≃* Equiv.Perm (Fin n))

noncomputable def exceptionalCount (n : ℕ) (T : ℝ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
    (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A}

noncomputable def scale (n : ℕ) (T : ℝ) : ℝ :=
  T ^ (n ^ 2 - n + 1) * Real.log T

/-- Conjecture 1.2 on the order of the number of matrices
in the large box with exceptional characteristic-polynomial Galois group. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < T₀ ∧
        ∀ T : ℝ, T₀ ≤ T →
          c * scale n T ≤ (exceptionalCount n T : ℝ) ∧
          (exceptionalCount n T : ℝ) ≤ C * scale n T := by
  sorry

end OMA.S_arxiv_2506_06463
