import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
Juan, MathOverflow 355622 (2020), https://mathoverflow.net/questions/355622.
This is the author's displayed strict lower bound for the explicitly specified
case of one row per block, not a formula for the optimal rank in general.
Full rank means the smaller of the two dimensions. The off-block entries
of `W` vanish, and `W` can be chosen after `H`. The real formulation includes
the motivating real Gaussian model: the question imposes no probability law
or almost-sure qualifier, and no standing inequality between `m = n` and `k`.
Formalization: AndrewG179.
-/
namespace OMA.S_mo_355622

theorem main : ∀ (n l k : ℕ), 0 < n → 0 < l → 0 < k →
    ∀ H : Matrix (Fin n × Fin l) (Fin k) ℝ, H.rank = min (n * l) k →
    ∀ W : Matrix (Fin n) (Fin n × Fin l) ℝ, W.rank = n →
    (∀ i j : Fin n, ∀ u : Fin l, i ≠ j → W i (j, u) = 0) →
    (n : ℝ) * ((k : ℝ) - l) / k < ((W * H).rank : ℝ) := by sorry

end OMA.S_mo_355622
