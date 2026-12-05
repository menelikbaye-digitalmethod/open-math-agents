import Mathlib

namespace OMA.S_mo_224014

noncomputable def F (n : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range n, (1 - PowerSeries.X ^ (i+1) : PowerSeries ℂ)⁻¹

def partitions : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n+1, d => partitions n d + if n+1 ≤ d then partitions (n+1) (d-(n+1)) else 0
termination_by n d => n + d

noncomputable def hadamard (a b : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun d => PowerSeries.coeff d a * PowerSeries.coeff d b

def D (m : ℕ) := ∑ j ∈ Finset.range m, (j + 1)
noncomputable def den (n : ℕ) (x : ℂ) := ∏ i ∈ Finset.range n, (1-x^(i+1))
noncomputable def cleared (n m : ℕ) (r z : ℂ) :=
  den n (r*z) * ∏ j ∈ Finset.range m, (z^(j+1) - r^(j+1))

theorem main : ∀ n m : ℕ,
    (∀ d : ℕ, PowerSeries.coeff d (hadamard (F n) (F m)) =
      (partitions n d : ℂ) * (partitions m d : ℂ)) ∧
    (0 < m → ∀ r : ℝ, 0 < r → r < 1 →
      (∀ z : ℂ, z ≠ 0 →
        1 / (z * den n (r*z) * den m (r/z)) =
          z^(D m - 1) / cleared n m r z) ∧
      (cleared n m r 0 ≠ 0) ∧
      (∀ z : ℂ, cleared n m r z = 0 ↔
        (∃ j < m, ∃ ζ : ℂ, ζ^(j+1) = 1 ∧ z = r*ζ ∧ ‖z‖ = r) ∨
        (∃ i < n, ∃ ζ : ℂ, ζ^(i+1) = 1 ∧ z = ζ/r ∧ ‖z‖ = 1/r))) := by
  sorry

end OMA.S_mo_224014
