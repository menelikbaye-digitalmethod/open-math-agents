import Mathlib

/-!
# Volume Inequality in Hamming Ball with Total Variation Constraint

Source: https://mathoverflow.net/questions/491521
Credit: @sarrazola

For every binary vector `y ∈ {0,1}^n`, every `0 ≤ k ≤ n - 1` and every `0 ≤ d < n / 2`,

  #{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, y) ≤ d} ≤ #{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, 1) ≤ d},

where `∇x = (x₂ - x₁, x₃ - x₂, …, xₙ - xₙ₋₁)` is the first-order difference, `‖·‖₀` counts the
nonzero entries, `H` is the Hamming distance and `1` is the all-ones vector.

Binary vectors are functions `Fin n → Fin 2` (coordinate `i` is `x i`, indices start at `0`).
`‖∇x‖₀` is the number of indices `i` with `i + 1 < n` and `x i ≠ x (i + 1)` (`jumps x` below).
Since `d` is a natural number, `d < n / 2` is written `2 * d < n`.
-/

namespace OMA.S_mo_491521

/-- `‖∇x‖₀`: the number of positions `i` (with `i + 1 < n`) where `x (i + 1) - x i ≠ 0`. -/
def jumps {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j)).card

/-- `#{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, y) ≤ d}`. -/
def volume (n k d : ℕ) (y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d)).card

theorem main : ∀ (n k d : ℕ) (y : Fin n → Fin 2), k ≤ n - 1 → 2 * d < n →
    volume n k d y ≤ volume n k d (fun _ => 1) := by
  sorry

end OMA.S_mo_491521
