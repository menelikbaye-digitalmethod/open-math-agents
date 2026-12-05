import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace OMA.S_arxiv_2606_13162

def TotallyNonnegative {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (r : ℕ) (u v : Fin r → Fin n), StrictMono u → StrictMono v →
    0 ≤ (A.submatrix u v).det

noncomputable def principalPermanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (A.submatrix (fun u : ↥S => u.val) (fun u : ↥S => u.val)).permanent

/-- The initial-interval permanent inequality for all totally nonnegative matrices. -/
theorem main :
    ∀ (n h : ℕ), 0 < h → h < n →
      ∀ A : Matrix (Fin n) (Fin n) ℝ, TotallyNonnegative A →
        let L := Finset.univ.filter (fun i : Fin n => i.val < h)
        let R := Finset.univ.filter (fun i : Fin n => h ≤ i.val)
        let E := Finset.univ.filter (fun i : Fin n => (i.val + 1) % 2 = 0)
        let O := Finset.univ.filter (fun i : Fin n => (i.val + 1) % 2 = 1)
        principalPermanent A E * principalPermanent A O ≤
          principalPermanent A L * principalPermanent A R := by
  sorry

end OMA.S_arxiv_2606_13162
