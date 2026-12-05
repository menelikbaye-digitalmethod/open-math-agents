import Mathlib

/-!
Source: https://mathoverflow.net/questions/429379

The question asks whether the weakly mixing maps can form a dense Gδ among
the measure-preserving C¹ diffeomorphisms of the circle. The asker leaves the
choice of topology open, so the statement asks whether any topology works.
The circle is ℝ/ℤ with normalized length measure. A circle diffeomorphism
is described by its homeomorphism and a C¹ lift to the real line with C¹
inverse. Its lift commutes with integer translations up to the orientation
sign. Preservation of length is imposed on the lift: lifting intervals of
length less than one identifies their Lebesgue lengths with their arc lengths.
Weak mixing means ergodicity of the diagonal action on two copies.
Anthony Quas answered the mathematical question in the MathOverflow comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_429379

open MeasureTheory

abbrev Circle := AddCircle (1 : ℝ)

def admissible (f : Circle ≃ₜ Circle) : Prop :=
  ∃ F : ℝ ≃ₜ ℝ, ContDiff ℝ 1 F ∧ ContDiff ℝ 1 F.symm ∧
    MeasurePreserving F volume volume ∧
    ((∀ x, F (x + 1) = F x + 1) ∨ (∀ x, F (x + 1) = F x - 1)) ∧
    ∀ x : ℝ, f (x : Circle) = (F x : Circle)

abbrev Diffs := {f : Circle ≃ₜ Circle // admissible f}

def weaklyMixing (f : Diffs) : Prop :=
  Ergodic (Prod.map f.val f.val) ((volume : Measure Circle).prod volume)

theorem main : ∃ T : TopologicalSpace Diffs,
    @Dense Diffs T {f | weaklyMixing f} ∧ @IsGδ Diffs T {f | weaklyMixing f} := by
  sorry

end OMA.S_mo_429379
