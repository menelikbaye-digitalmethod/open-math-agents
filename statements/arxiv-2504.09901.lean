import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace OMA.S_arxiv_2504_09901

/-- Ibarra, Mathews and Purcell, Lemma 4.19, the `p = q = 2` case.
The six tetrahedra have positive angles and satisfy the tetrahedron
sums and the edge equations (4.8), (4.9), and (4.15) through (4.18). -/
theorem main :
    ∃ a b c : Fin 6 → ℝ,
      (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i ∧ a i + b i + c i = Real.pi) ∧
      c 0 + c 2 + a 3 + c 5 = 2 * Real.pi ∧
      c 0 + c 1 + a 3 + c 4 = 2 * Real.pi ∧
      2 * b 0 + a 1 + b 1 + a 2 + b 2 + b 3 + a 4 + a 5 = 2 * Real.pi ∧
      b 3 + b 4 + b 5 + c 4 + c 5 = 2 * Real.pi ∧
      a 0 + a 1 + a 2 + 2 * c 3 + a 4 + b 4 + a 5 + b 5 = 2 * Real.pi ∧
      a 0 + b 1 + b 2 + c 1 + c 2 = 2 * Real.pi := by sorry

end OMA.S_arxiv_2504_09901
