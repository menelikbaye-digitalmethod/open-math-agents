import Mathlib

/-! Source: https://mathoverflow.net/questions/478609 -/

namespace OMA.S_mo_478609

open Set

/-- The grid metric inherited from the unit interval. -/
noncomputable def gridDist (N i j : ℕ) : ℝ :=
  |(i : ℝ) - j| / N

/-- Walks in the radius graph, whose edge lengths are rounded up in units of the packing scale. -/
inductive Walk (k N : ℕ) (δ : ℝ) : ℕ → ℕ → ℝ → Prop
  | nil (i : ℕ) (hi : i ≤ N) : Walk k N δ i i 0
  | step {i j l : ℕ} {w : ℝ} (hi : i ≤ N) (hj : j ≤ N) (hij : i ≠ j)
      (close : gridDist N i j ≤ k * δ) (rest : Walk k N δ j l w) :
      Walk k N δ i l ((⌈gridDist N i j / δ⌉₊ : ℝ) * δ + w)

/-- For every fixed neighbor radius multiplier at least two, maximal packings of the unit interval can retain a fixed excess in graph diameter. -/
theorem main : ∀ (k : ℕ), 2 ≤ k →
    ∃ d : ℝ, 1 < d ∧ ∀ (N : ℕ), 0 < N →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (N : ℝ) ∧
        (∀ i j : ℕ, i ≤ N → j ≤ N → i ≠ j → δ < gridDist N i j) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ∃ i : ℕ, i ≤ N ∧ dist x ((i : ℝ) / N) < δ) ∧
        Walk k N δ 0 N d ∧
        ∀ w, Walk k N δ 0 N w → d ≤ w := by sorry

end OMA.S_mo_478609
