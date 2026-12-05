import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

namespace OMA.S_arxiv_2403_04101

def IsTableauFilling {n : ℕ} {shape : YoungDiagram} (T : ↥shape.cells → Fin n) : Prop :=
  ∃ S : SemistandardYoungTableau shape, ∀ b : ↥shape.cells, S b.val.1 b.val.2 = (T b).val

/-- The coefficient of the shift variable to power i in the Schur polynomial. -/
noncomputable def derivedSchur (n : ℕ) (shape : YoungDiagram) (i : ℕ) :
    MvPolynomial (Fin n) ℤ := by
  classical
  exact ∑ T : ↥shape.cells → Fin n,
    if IsTableauFilling T then
      ∑ A ∈ (Finset.univ : Finset ↥shape.cells).powersetCard i,
        ∏ b ∈ Finset.univ \ A, MvPolynomial.X (T b)
    else 0

def IsSchurPositive {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : Prop :=
  ∃ c : YoungDiagram →₀ ℕ,
    p = c.sum fun μ m => MvPolynomial.C (m : ℤ) * derivedSchur n μ 0

/-- Schur positivity of the adjacent derived Schur difference, Conjecture 1.1. -/
theorem main :
    ∀ (n i : ℕ) (shape : YoungDiagram), 1 ≤ i →
      IsSchurPositive
        (derivedSchur n shape i ^ 2 - derivedSchur n shape (i - 1) * derivedSchur n shape (i + 1)) := by
  sorry

end OMA.S_arxiv_2403_04101
