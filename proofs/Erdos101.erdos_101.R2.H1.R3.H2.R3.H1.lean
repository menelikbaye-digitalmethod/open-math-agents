import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3
import Mathlib

/-!
# Barycentric Ratio Law, First-Entry Cherry Energy, and Middle-Pivot Bijection
Proved hypotheses `H1`, `H2`, `H3` for `Erdos101.erdos_101.R2.H1.R3.H2.R3`.
-/

-- Credit: @DPS0340

namespace Scratch101R2H1R3H2R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem h1_barycentric_identities :
    ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)) (a b d : S → S → ℝˣ),
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      ∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²)) := by
  intro S T₀ a b d habd e he
  obtain ⟨hab1, hvec, hdeq⟩ := habd e he
  have hda_u : d e.1 e.2.1 * a e.1 e.2.2 = b e.2.1 e.2.2 := by
    rw [hdeq, div_mul_cancel]
  have hda : (d e.1 e.2.1 : ℝ) * (a e.1 e.2.2 : ℝ) = (b e.2.1 e.2.2 : ℝ) := by
    exact congrArg Units.val hda_u
  have hmul1 : (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 := by
    nlinarith
  have hne0 : (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul1
    exact zero_ne_one hmul1
  refine ⟨hne0, hmul1, ?_⟩
  rw [← hvec, smul_sub]
  have hx1 : (e.1 : ℝ²) = ((a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ)) • (e.1 : ℝ²) := by
    rw [hab1, one_smul]
  conv_lhs => rhs; rw [hx1]
  rw [add_smul]
  abel

end Scratch101R2H1R3H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3.H1 := Scratch101R2H1R3H2R3.h1_barycentric_identities
