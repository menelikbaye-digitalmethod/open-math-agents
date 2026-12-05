import Mathlib

/-!
# First asymptotic correction for square-lattice self-avoiding walks

Source: https://mathoverflow.net/questions/434972/436431#436431
Credit: @sjortiz

This states the first correction of the Guttmann–Conway expansion quoted
in the author's follow-up. With μ = 1 / x_c, it says that the normalized
count c_n / (μ^n n^(11/32)) equals a₁ + a₂/n + o(1/n).
-/

namespace OMA.S_mo_434972

open Filter
open scoped BigOperators Topology

def direction : Fin 4 → ℤ × ℤ :=
  ![(1, 0), (-1, 0), (0, 1), (0, -1)]

/-- The position after the first i steps, starting at the origin. -/
def position {n : ℕ} (steps : Fin n → Fin 4) (i : Fin (n + 1)) : ℤ × ℤ :=
  ∑ j : Fin n, if j.val < i.val then direction (steps j) else 0

/-- An n-step walk is self-avoiding when all n + 1 positions are distinct. -/
noncomputable def walkCount (n : ℕ) : ℕ :=
  Nat.card {steps : Fin n → Fin 4 // Function.Injective (position steps)}

theorem main :
    ∃ μ a₁ a₂ : ℝ, 0 < μ ∧ 0 < a₁ ∧
      Tendsto
        (fun n : ℕ =>
          let scale := μ ^ n * Real.rpow (n : ℝ) (11 / 32 : ℝ)
          (n : ℝ) * ((walkCount n : ℝ) / scale - a₁))
        atTop (𝓝 a₂) := by
  sorry

end OMA.S_mo_434972
