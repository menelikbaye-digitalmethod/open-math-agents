import OMAStatements.S_mo_244828

namespace OMA.R_mo_244828_R1
open OMA.S_mo_244828 Filter
open scoped Matrix Topology

/-- For every realized environment, fair terminal marks distinguish extinction
from a nonzero particle row by averaging its parity character. -/
def H1 : Prop := ∀ (t : ℕ) (h : History t),
  (if transfer h 0 = 0 then (1:ℝ) else 0) =
    (∑ b : Site t → Bit, signBit ((transfer h *ᵥ b) 0)) / Fintype.card (Site t → Bit)

def H2 : Prop := ∀ p : ℝ, 0 < p → ∃ n : ℕ, 1 < returnMean p n

/-- Use a supercritical block of return descendants to force an eventual
return with probability one. -/
def H3 : Prop := ∀ p : ℝ, 0 < p → p < 1 → (∃ n : ℕ, 1 < returnMean p n) →
  Tendsto (fun n => avoid p n 0) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_244828.main := by
  intro ortho block recurrence p hp hlt
  refine ⟨?_, ?_, recurrence p hp hlt (block p hp)⟩
  · intro t
    unfold extinctBy dualMean
    exact Finset.sum_congr rfl fun h _ => congrArg (historyWeight p h * ·) (ortho t h)
  · intro l r
    have bits : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases bits l with rfl | rfl <;> rcases bits r with rfl | rfl <;>
      simp +decide [Fin.sum_univ_three, weight, backwardBit,
        show (1 : Bit) ≠ 0 by decide, show (0 : Bit) ≠ 1 by decide,
        show (1 : Bit) + 1 = 0 by decide] <;> ring

end OMA.R_mo_244828_R1
