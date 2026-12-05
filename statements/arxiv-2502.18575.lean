import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace OMA.S_arxiv_2502_18575

-- The braid generators in equations 33 and 39, with s the square root of q.
def fundamentalGenerator (s : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 0, -s, 0;
     0, -s, 1 - s ^ 2, 0;
     0, 0, 0, 1]

def adjointGenerator (s : ℚ) : Matrix (Fin 9) (Fin 9) ℚ :=
  let q := s ^ 2
  let a := -s + s ^ 5
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -q, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, q ^ 2, 0, 0;
     0, -q, 0, 1 - q ^ 2, 0, 0, 0, 0, 0;
     0, 0, 0, 0, q, 0, a, 0, 0;
     0, 0, 0, 0, 0, 0, 0, -q, 0;
     0, 0, q ^ 2, 0, a, 0, 1 - q - q ^ 2 + q ^ 3, 0, 0;
     0, 0, 0, 0, 0, -q, 0, 1 - q ^ 2, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]

-- The normalized Markov-trace evaluations for the trefoil, equations 35 and 41.
-- After simplifying equations 28 to 32, one weight denominator remains.
theorem main : ∀ s : ℚ,
    let q := s ^ 2
    let H₂ := Matrix.diagonal ![1, q, q, q ^ 2]
    let H₃ := Matrix.diagonal ![1, q, q ^ 2, q, q ^ 2, q ^ 3, q ^ 2, q ^ 3, q ^ 4]
    q * Matrix.trace (H₂ * fundamentalGenerator s ^ 3) / (1 + q) =
        q + q ^ 3 - q ^ 4 ∧
      q ^ 2 * Matrix.trace (H₃ * adjointGenerator s ^ 3) / (1 + q + q ^ 2) =
        q ^ 2 * (1 + q ^ 3 - q ^ 5 + q ^ 6 - q ^ 7 - q ^ 8 + q ^ 9) := by
  sorry

end OMA.S_arxiv_2502_18575
