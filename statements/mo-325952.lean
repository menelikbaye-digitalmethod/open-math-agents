import Mathlib

/-!
Source: https://mathoverflow.net/questions/325952
Credit: @joaonevess

The question asks “What are good lower (and perhaps upper) bounds
for $\gamma_n(A_c)$ ?” The update asks “Under which minimal / reasonable
conditions do we have $\gamma_n(A_c) \ge \gamma_n(H_c)$ ?” when the
Borel set and the comparison half-space have the same Gaussian mass.

The standard Gaussian is defined by the product of the real standard
normal densities with respect to Lebesgue measure. The translation
A_c is the image under x ↦ c + x. A lower comparison half-space is
H = {x ∣ −c ⋅ x ≤ β}, with outward normal −c when c is nonzero. The
upper comparison uses the complement of that half-space. The
suggestion of mass at least one half in the post is illustrative.

The answer using Neyman–Pearson gives both bounds, with either measure
comparison implying the translated comparison in the same direction.
Its shifted random variable has shift −c because the question shifts
the set by c. In particular a half-space of matching Gaussian mass
with the indicated orientation gives a lower bound in the update.
The proof compares the translated density ratio to its threshold on
the two set differences.
-/

namespace OMA.S_mo_325952

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def dot {n : ℕ} (c x : Vec n) : ℝ := ∑ i, c i * x i

noncomputable def density (n : ℕ) (x : Vec n) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (x i)

noncomputable def gaussian (n : ℕ) : Measure (Vec n) :=
  volume.withDensity (fun x => ENNReal.ofReal (density n x))

def shiftSet {n : ℕ} (c : Vec n) (A : Set (Vec n)) : Set (Vec n) :=
  (fun x => c + x) '' A

def lowerHalfspace {n : ℕ} (c : Vec n) (β : ℝ) : Set (Vec n) :=
  {x | -dot c x ≤ β}

theorem main : ∀ (n : ℕ) (A : Set (Vec n)), MeasurableSet A →
    ∀ (c : Vec n) (β : ℝ),
      let H := lowerHalfspace c β
      let γ := gaussian n
      (γ H ≤ γ A → γ (shiftSet c H) ≤ γ (shiftSet c A)) ∧
      (γ A ≤ γ Hᶜ → γ (shiftSet c A) ≤ γ (shiftSet c Hᶜ)) := by
  sorry

end OMA.S_mo_325952
