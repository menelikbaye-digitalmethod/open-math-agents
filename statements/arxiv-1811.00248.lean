import Mathlib

namespace OMA.S_arxiv_1811_00248

/-- Coefficient of the k-th power of x in the r-th power of the Catalan generating function. -/
def coeff (r k : ℕ) : ℚ := (r : ℚ) / (2 * k + r : ℕ) * (2 * k + r).choose k

noncomputable def hankel (r s : ℕ) : ℚ :=
  Matrix.det (fun i j : Fin s => coeff r (i.val + j.val))

def represented (d : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ P : Polynomial ℚ, P.degree = d ∧ ∀ n : ℕ, P.eval (n : ℚ) = f n

/-- Wang and Xin, Conjectures 9 and 10 in arXiv:1811.00248.
Both index ranges include j = t as printed in the paper. -/
theorem main :
    (∀ t j : ℕ, 1 ≤ j → j ≤ t →
      let r := 2*t + 1
      let d := (j-1)*(r-2*j)
      represented d (fun n => (-1)^(t*n) * hankel r (r*n+j)) ∧
      represented d (fun n => (-1)^(t*n) * hankel r (r*n+r+1-j))) ∧
    (∀ t j : ℕ, 0 < t → 1 ≤ j → j ≤ t →
      let d := (2*j-1)*(t-j)
      represented d (fun n => (-1)^(n*t.choose 2) * hankel (2*t) (t*n+j)) ∧
      represented d (fun n => (-1)^(n*t.choose 2) * hankel (2*t) (t*n+t-j+1))) := by sorry

end OMA.S_arxiv_1811_00248
