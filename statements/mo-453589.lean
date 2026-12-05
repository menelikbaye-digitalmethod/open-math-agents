import Mathlib

/-!
# Invertible linear preservers of Hurwitz stability

Source: https://mathoverflow.net/questions/453589 (Fiktor).
Credit: @matteson

The source exhibits positive multiples of similarity and transpose-similarity
and asks whether these exhaust the invertible real-linear preservers. We
state that proposed exhaustive classification as an equivalence. The choice
between similarity and transpose-similarity is uniform over all input matrices.

Hurwitz stability tests all complex characteristic roots of the real matrix;
checking only real eigenvalues would omit unstable complex conjugate pairs.
For a linear equivalence f, preserving stability in both directions is exactly
the source's set equality f(V_-) = V_-.
-/

namespace OMA.S_mo_453589

def Hurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, (A.map (fun r => (r : ℂ))).charpoly.IsRoot z → z.re < 0

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ f : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ B : Matrix (Fin n) (Fin n) ℝ, Hurwitz (f B) ↔ Hurwitz B) ↔
      ∃ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
        0 < c ∧ A.det ≠ 0 ∧
          ((∀ B : Matrix (Fin n) (Fin n) ℝ, f B = c • (A⁻¹ * B * A)) ∨
           (∀ B : Matrix (Fin n) (Fin n) ℝ, f B = c • (A⁻¹ * B.transpose * A))) := by
  sorry

end OMA.S_mo_453589
