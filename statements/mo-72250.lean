import Mathlib

namespace OMA.S_mo_72250

/-- https://mathoverflow.net/questions/72250
Replacing two rows changes the matrix by a rank-at-most-two update. The
vectors v and w are the row increments. This is a structural reduction
for an SVD update, not an algorithmic complexity claim. -/
theorem main : ∀ {m n : ℕ} (r s : Fin m) (v w : Fin n → ℝ),
    Matrix.rank (fun i j => (if i = r then v j else 0) +
      (if i = s then w j else 0) : Matrix (Fin m) (Fin n) ℝ) ≤ 2 := by
  sorry

end OMA.S_mo_72250
