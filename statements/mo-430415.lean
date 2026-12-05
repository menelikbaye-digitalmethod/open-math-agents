import Mathlib

/-! Source: https://mathoverflow.net/questions/430415 -/

namespace OMA.S_mo_430415
open scoped ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 4)

def Test (f : Space → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

noncomputable def normalizedCylinder {m : ℕ} (Z : (Space → ℝ) → ℂ)
    (f : Fin m → Space → ℝ) (t : Fin m → ℝ) : ℂ :=
  Z (fun x => ∑ j, t j * f j x) / Z 0

/-- Can a normalized generating functional realize arbitrary kernels?
The assertion is tested even on the subclass of sequences of Dirac
distributions, with the order-zero kernel equal to one. On a finite
family of test functions, the equality is evaluated on the indicated
directions of the cylinder. -/
theorem main : ∀ a : (n : ℕ) → Fin n → Space,
    ∃ Z : (Space → ℝ) → ℂ, Z 0 ≠ 0 ∧
      ∀ (m : ℕ) (f : Fin m → Space → ℝ), (∀ j, Test (f j)) →
        ContDiffAt ℝ ∞ (normalizedCylinder Z f) 0 ∧
        ∀ (n : ℕ) (v : Fin n → Fin m → ℝ),
          iteratedFDeriv ℝ n (normalizedCylinder Z f) 0 v =
            ∏ i, ((∑ j, v i j * f j (a n i) : ℝ) : ℂ) := by sorry

end OMA.S_mo_430415
