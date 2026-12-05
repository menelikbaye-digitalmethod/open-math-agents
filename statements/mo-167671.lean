import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace OMA.S_mo_167671

/-- The closed square in `ℝ²` with base vertex `p` and edge vectors `(u.1, u.2)` and
`(-u.2, u.1)` (so its side length `s ≥ 0` satisfies `u.1 ^ 2 + u.2 ^ 2 = s ^ 2`). -/
def RotSquare (p u : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { q | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
    q = (p.1 + a * u.1 - b * u.2, p.2 + a * u.2 + b * u.1) }

/-- A subset of `ℝ²` is bounded if it is contained in some square. -/
def IsSquareBounded (C : Set (ℝ × ℝ)) : Prop :=
  ∃ p u : ℝ × ℝ, C ⊆ RotSquare p u

/-- Side length of the smallest square containing `C`. -/
noncomputable def minOutSide (C : Set (ℝ × ℝ)) : ℝ :=
  sInf { s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ C ⊆ RotSquare p u }

/-- Side length of the largest square contained in `C`. -/
noncomputable def maxInSide (C : Set (ℝ × ℝ)) : ℝ :=
  sSup { s : ℝ | 0 ≤ s ∧ ∃ p u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = s ^ 2 ∧ RotSquare p u ⊆ C }

/-- A planar shape is `R`-fat if it is bounded and its smallest containing square has side length
at most `R` times the side length of its largest contained square. -/
def IsRFat (R : ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  IsSquareBounded C ∧ minOutSide C ≤ R * maxInSide C

/-- Question from MathOverflow 167671: does there exist `R ≥ 1` such that for every `k ≥ 1`,
every bounded convex shape `C ⊆ ℝ²` with positive inradius (`0 < maxInSide C`) and slimness factor
`minOutSide C / maxInSide C = k * R` can be exactly covered by `⌈k⌉` convex `R`-fat shapes? -/
theorem main :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ k : ℝ, 1 ≤ k →
        ∀ C : Set (ℝ × ℝ),
          Convex ℝ C → IsSquareBounded C → 0 < maxInSide C →
          minOutSide C / maxInSide C = k * R →
          ∃ F : Fin (Nat.ceil k) → Set (ℝ × ℝ),
            (∀ i, Convex ℝ (F i) ∧ IsRFat R (F i)) ∧
            (⋃ i, F i) = C := by
  sorry

end OMA.S_mo_167671
