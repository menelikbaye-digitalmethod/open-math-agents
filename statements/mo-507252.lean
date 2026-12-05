import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Correlation in convex corners

Source: https://mathoverflow.net/questions/507252 (Rimsky Korsakov)
Credit: @OriRune

Downward closure is taken in the coordinatewise order on the nonnegative
orthant. The ratio is posed for corners of finite, positive full volume.
The measures of the sections are intrinsic product Lebesgue measures.
-/

namespace OMA.S_mo_507252

open MeasureTheory

def IsCorner {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  Convex ℝ K ∧ (∀ x ∈ K, 0 ≤ x) ∧
    ∀ x ∈ K, ∀ y : Fin d → ℝ, 0 ≤ y → y ≤ x → y ∈ K

def fillZeros {d : ℕ} (I : Finset (Fin d)) (x : {i : Fin d // i ∉ I} → ℝ) :
    Fin d → ℝ :=
  fun i => if hi : i ∈ I then 0 else x ⟨i, hi⟩

def coordSection {d : ℕ} (I : Finset (Fin d)) (K : Set (Fin d → ℝ)) :
    Set ({i : Fin d // i ∉ I} → ℝ) :=
  {x | fillZeros I x ∈ K}

noncomputable def sectionVolume {d : ℕ} (I : Finset (Fin d))
    (K : Set (Fin d → ℝ)) : ℝ :=
  (volume (coordSection I K)).toReal

theorem main :
    ∀ d : ℕ, ∀ K : Set (Fin d → ℝ), IsCorner K →
      0 < volume K → volume K < ⊤ →
      ∀ i j : Fin d, i ≠ j →
        let r := (volume K).toReal * sectionVolume {i, j} K /
          (sectionVolume {i} K * sectionVolume {j} K)
        (1 : ℝ) / 2 ≤ r ∧ r ≤ 2 := by
  sorry

end OMA.S_mo_507252
