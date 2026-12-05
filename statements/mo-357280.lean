import Mathlib

/-!
# Space contained in the Interpolation of L∞ and the Wiener Algebra
Source: https://mathoverflow.net/questions/357280

Take X_p to be the full L∞(ℝᵈ) domain. The extra Wiener algebra endpoint is not needed: the same sequence-valued operator is bounded into ℓᵖ, with no increase in operator norm.
-/
namespace OMA.S_mo_357280
open MeasureTheory
open scoped ENNReal
noncomputable abbrev Domain (d : ℕ) := Lp ℂ ⊤ (volume : Measure (EuclideanSpace ℝ (Fin d)))
noncomputable abbrev SeqSpace (q : ℝ≥0∞) := lp (fun _ : ℕ => ℂ) q

theorem main : ∀ (d : ℕ) (_ : 0 < d) (p : ℝ≥0∞) (hp : 2 < p) (_ : p < ⊤),
    letI : Fact (1 ≤ p) := ⟨le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp.le⟩
    ∀ T : Domain d →L[ℂ] SeqSpace 2, ∃ S : Domain d →L[ℂ] SeqSpace p,
      (∀ f n, S f n = T f n) ∧ ‖S‖ ≤ ‖T‖ := by sorry

end OMA.S_mo_357280
