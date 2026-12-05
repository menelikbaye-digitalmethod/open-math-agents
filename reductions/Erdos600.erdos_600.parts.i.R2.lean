import FormalConjectures.ErdosProblems.«600»

/-! Reduction of Erdős Problem 600(i) by induction on the triangle-load parameter.  The first
consecutive threshold gap `r = 2` is the base input; the remaining input is a uniform
triangle-load lifting principle.  This is complementary to the direct graph-amplification
reduction R1. -/

namespace OMA.R_Erdos600_erdos_600_parts_i_R2

open Filter
open scoped Topology

/-- Base case `r = 2`: the gap between the first two consecutive triangle-load thresholds
tends to infinity. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n 3 : ℝ) - (Erdos600.eFunction n 2 : ℝ))
    atTop atTop

/-- Triangle-load lifting: divergence of the threshold gap at parameter `r` can be lifted to
parameter `r + 1`. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n (r + 1) : ℝ) -
      (Erdos600.eFunction n r : ℝ)) atTop atTop) →
    Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n ((r + 1) + 1) : ℝ) -
      (Erdos600.eFunction n (r + 1) : ℝ)) atTop atTop

theorem main : H1 → H2 → type_of% @Erdos600.erdos_600.parts.i := by
  intro hbase hstep r hr
  have hall : ∀ j : ℕ,
      Tendsto (fun n : ℕ ↦ (Erdos600.eFunction n ((2 + j) + 1) : ℝ) -
        (Erdos600.eFunction n (2 + j) : ℝ)) atTop atTop := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => exact hstep (2 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, r = 2 + j := ⟨r - 2, by omega⟩
  exact hall j

end OMA.R_Erdos600_erdos_600_parts_i_R2
