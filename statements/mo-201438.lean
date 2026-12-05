import Mathlib

/-!
For any idempotent real matrix P, the squared Frobenius deviation from a
scalar mean has a deterministic trace formula. In the symmetric rank-p
projection setting of the question, taking t = p/n and trace P = p gives
trace((P-tI)²) = p - p²/n, independent of the sampled projection.

Source: https://mathoverflow.net/questions/201438
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_201438

theorem main : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
    P * P = P →
    Matrix.trace ((P - t • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (P - t • (1 : Matrix (Fin n) (Fin n) ℝ))) =
      (1 - 2 * t) * Matrix.trace P + t ^ 2 * n := by sorry

end OMA.S_mo_201438