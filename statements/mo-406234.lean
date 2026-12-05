import Mathlib

namespace OMA.S_mo_406234

open Matrix

/-- Count the rows perpendicular to the first eigenvector (the first column of U). -/
noncomputable def perpCount {n d : ℕ} (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => ∑ j, X i j * U j 0 = 0)).card

/-- With the eigenvalues indexed in decreasing order, does the stated bound
on the last eigenvalue force at least √n rows perpendicular to the first eigenvector? -/
theorem main : ∀ (n d : ℕ) (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
    (∀ i, ∑ j, (X i j)^2 = 1) → U.transpose * U = 1 →
    X.transpose * X = U * diagonal v * U.transpose → Antitone v →
    Real.sqrt n ≤ v (Fin.last d) → Real.sqrt n ≤ (perpCount X U : ℝ) := by sorry

end OMA.S_mo_406234
