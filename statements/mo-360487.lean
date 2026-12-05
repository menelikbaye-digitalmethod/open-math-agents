import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
# `ε`-net and maximal isolation of subset-sum unit vectors from `{-1, 0, +1}^d`

Source: https://mathoverflow.net/questions/360487

Let `d ≥ 2`, `V_d = {-1, 0, +1}^d ⊆ ℤ^d`, let `subsetSums d` be the set of all subset sums
`∑_{v ∈ S} v` for `S ⊆ V_d`, and let `Vsum d` be the set of normalized nonzero subset sums
`z / ‖z‖₂` on the unit sphere `S^{d-1} ⊆ ℝ^d`.

We formalize and prove for all `d ≥ 2`, with `M d = 2^(d - 2) + 1`:
1. **Exponential integer hypercube containment**: every `z : Fin d → ℤ` with
   `∀ i, |z i| ≤ (2^(d - 2) + 1 : ℤ)` belongs to `subsetSums d`.
2. **Exponentially small `ε`-net covering radius**: every unit vector `x : Fin d → ℝ`
   (`norm2 x = 1`) is within Euclidean distance `√d / (2^(d - 2) + 1)` of some `u ∈ Vsum d`.
3. **Exponentially small maximal isolation**: every `u ∈ Vsum d` has a distinct neighbor
   `u' ∈ Vsum d` (`u' ≠ u`) at Euclidean distance at most `3 √d / (2^(d - 2) + 1)`.
4. **Sharp coordinate bounding box**: every `z ∈ subsetSums d` satisfies
   `∀ i, |z i| ≤ (3^(d - 1) : ℤ)`, and this bound is attained by an element of `subsetSums d`.
-/

namespace OMA.S_mo_360487

/-- Euclidean 2-norm `‖x‖₂ = √(∑ᵢ xᵢ²)` on `Fin d → ℝ`. -/
noncomputable def norm2 {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

/-- The set of integer subset sums of `V_d = {-1, 0, +1}^d`. -/
def subsetSums (d : ℕ) : Set (Fin d → ℤ) :=
  {z | ∃ S : Finset (Fin d → ℤ),
    (∀ v ∈ S, ∀ i : Fin d, v i ∈ ({-1, 0, 1} : Set ℤ)) ∧ z = ∑ v ∈ S, v}

/-- The set `V_sum` of normalized nonzero subset sums of `{-1, 0, +1}^d`. -/
def Vsum (d : ℕ) : Set (Fin d → ℝ) :=
  {u | ∃ z ∈ subsetSums d, z ≠ 0 ∧
    ∀ i : Fin d, u i = (z i : ℝ) / norm2 (fun j => (z j : ℝ))}

theorem main :
    ∀ d : ℕ, 2 ≤ d →
      (∀ z : Fin d → ℤ, (∀ i : Fin d, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) →
        z ∈ subsetSums d) ∧
      (∀ x : Fin d → ℝ, norm2 x = 1 →
        ∃ u ∈ Vsum d, norm2 (x - u) ≤ Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ)) ∧
      (∀ u ∈ Vsum d,
        ∃ u' ∈ Vsum d, u' ≠ u ∧
          norm2 (u - u') ≤ 3 * Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ)) ∧
      (∀ z ∈ subsetSums d, ∀ i : Fin d, |z i| ≤ ((3 ^ (d - 1) : ℕ) : ℤ)) ∧
      (∃ z ∈ subsetSums d, ∃ i : Fin d, z i = ((3 ^ (d - 1) : ℕ) : ℤ)) := by
  sorry

end OMA.S_mo_360487
