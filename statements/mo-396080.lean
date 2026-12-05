import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Truncation norms on the disk versus the bidisk
Left to Solve: https://lefttosolve.com/p/mo-396080
Original question: https://mathoverflow.net/questions/396080
-/

open scoped BigOperators

namespace OMA.S_mo_396080

def disk : Set ℂ := {z | ‖z‖ < 1}
def bidisk : Set (ℂ × ℂ) := disk ×ˢ disk

/-- Coefficients of a holomorphic function in the closed H∞ unit ball. -/
def Admissible (c : ℕ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f disk ∧
    ∀ z ∈ disk, ‖f z‖ ≤ 1 ∧ HasSum (fun n => c n * z^n) (f z)

def Admissible₂ (c : ℕ × ℕ → ℂ) : Prop :=
  ∃ f : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f bidisk ∧
    ∀ p ∈ bidisk, ‖f p‖ ≤ 1 ∧
      HasSum (fun mn : ℕ × ℕ => c mn * p.1^mn.1 * p.2^mn.2) (f p)

noncomputable def trunc (x : ℝ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), c n * z^n

/-- When both weights are at least 1, the triangle lies inside the
enumerated finite square. The boundary inequality is non-strict. -/
noncomputable def trunc₂ (a b x : ℝ) (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ) : ℂ := by
  classical
  let R := Finset.range (⌊x⌋₊ + 1)
  exact ∑ mn ∈ (R ×ˢ R).filter (fun mn => a*mn.1 + b*mn.2 ≤ x),
    c mn * p.1^mn.1 * p.2^mn.2

noncomputable def truncNorm (x : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (c : ℕ → ℂ) (z : ℂ),
    Admissible c ∧ z ∈ disk ∧ r = ‖trunc x c z‖}

noncomputable def truncNorm₂ (a b x : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ),
    Admissible₂ c ∧ p ∈ bidisk ∧ r = ‖trunc₂ a b x c p‖}

/-- The affirmative answer proposed in the source. -/
theorem main : ∃ (a b x : ℝ), 1 ≤ a ∧ 1 ≤ b ∧ 0 < x ∧
    truncNorm x < truncNorm₂ a b x := by
  sorry

end OMA.S_mo_396080

