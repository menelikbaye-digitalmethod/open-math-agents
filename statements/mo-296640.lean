import Mathlib
open MeasureTheory

/-!
Continuous probability-density extension at every nonempty face centroid
Source: https://mathoverflow.net/questions/296640
Credit: @jaredwilder

READING CHOICES:
- n ranges over all positive integers, including n=1, as explicitly stated.
- Input is a probability mass function on ALL subsets of Fin n, including empty.
- The target simplex is Mathlib stdSimplex R (Fin n).
- A nonempty face I has centroid the image of stdSimplex.barycenter on I.
- The output density must be continuous, nonnegative, and agree at each centroid.
- Normalization means integral=1 relative to intrinsic (n-1)-dimensional
  Hausdorff measure on the simplex, a canonical simplex volume convention.
- If n=1 the simplex is a singleton. A mass function concentrated at the
  empty subset forces the only prescribed point value to be zero, contradicting
  normalization. This uses all source quantifiers, not a weakened n>=2 case.
-/
namespace OMA.S_mo_296640
abbrev Δ (n : ℕ) := stdSimplex ℝ (Fin n)

noncomputable def center (n : ℕ) (I : Finset (Fin n)) (hI : I.Nonempty) : Δ n := by
  classical
  letI : Nonempty (↥I) := Finset.Nonempty.to_subtype hI
  exact stdSimplex.map (S := ℝ) Subtype.val (stdSimplex.barycenter (X := ↥I))



def IsDistribution (n : ℕ) (f : Finset (Fin n) → ℝ) : Prop :=
  (∀ I, 0 ≤ f I) ∧ (∑ I : Finset (Fin n), f I) = 1

noncomputable def simplexVolume (n : ℕ) : Measure (Δ n) :=
  Measure.hausdorffMeasure (((n - 1 : ℕ) : ℝ))

def HasExtension (n : ℕ) (f : Finset (Fin n) → ℝ) : Prop :=
  ∃ g : Δ n → ℝ,
    Continuous g ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂simplexVolume n) = 1 ∧
      ∀ (I : Finset (Fin n)) (hI : I.Nonempty), g (center n I hI) = f I

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ f : Finset (Fin n) → ℝ,
      IsDistribution n f → HasExtension n f := by
  sorry


end OMA.S_mo_296640
