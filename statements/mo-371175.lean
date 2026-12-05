import Mathlib

open Matrix

namespace OMA.S_mo_371175

-- Source https://mathoverflow.net/questions/371175 (王秋野).
-- Read u_i v_i in the source as u_i v_j, as required by the two indices
-- and the separated product in the question. The factors may be rectangular.
theorem main :
    ∀ (m n p q : ℕ) (C : Fin m → Fin n → Matrix (Fin p) (Fin q) ℝ),
      ∃ (k : ℕ) (A : Fin m → Matrix (Fin p) (Fin k) ℝ)
        (B : Fin n → Matrix (Fin k) (Fin q) ℝ),
        ∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
          (∑ i, ∑ j, (u i * v j) • C i j) =
            (∑ i, u i • A i) * (∑ j, v j • B j) := by sorry

end OMA.S_mo_371175
