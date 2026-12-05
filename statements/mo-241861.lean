import Mathlib

open MeasureTheory

namespace OMA.S_mo_241861

/-- The Euclidean space in which the tubes lie. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A frame sends the coordinate vector at `i` to the chosen unit direction. -/
noncomputable def direction {n : ℕ} (i : Fin n) (frame : Space n ≃ₗᵢ[ℝ] Space n) : Space n :=
  frame (EuclideanSpace.single i 1)

/-- The tube is a centered rectangular box of length `N` and transverse widths one. -/
def tube {n : ℕ} (i : Fin n) (N : ℝ) (frame : Space n ≃ₗᵢ[ℝ] Space n) :
    Set (Space n) :=
  {x | ∀ j : Fin n, |frame.symm x j| ≤ if j = i then N / 2 else 1 / 2}

/-- MathOverflow 241861 (https://mathoverflow.net/questions/241861) asks for
Carbery's endpoint bound for a bush of tubes (https://arxiv.org/abs/1507.02515, p. 4).
The dimension is `d + 1 ≥ 2`. Directions use the Euclidean distance between the
chosen unit vectors, and maximality says that every unit vector is within
distance strictly less than `1 / N` of a chosen vector. The constant inside the
`1 / p` power absorbs the `p`-th power of the implicit constant in the question. -/
theorem main : ∀ d : ℕ, 1 ≤ d →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℝ), 2 ≤ N →
      ∀ (m : ℕ) (frame : Fin m → (Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))),
      (∀ a b : Fin m, a ≠ b →
        1 / N ≤ dist (direction 0 (frame a)) (direction 0 (frame b))) →
      (∀ u : Space (d + 1), ‖u‖ = 1 →
        ∃ a : Fin m, dist u (direction 0 (frame a)) < 1 / N) →
      ∀ c : Fin m → ℂ,
        let p : ℝ := (d + 1 : ℕ) / (d : ℝ)
        eLpNorm (fun x => ∑ a, (tube 0 N (frame a)).indicator (fun _ => c a) x)
            (ENNReal.ofReal p) volume ≤
          (ENNReal.ofReal (C * N * Real.log N) *
            ∑ a, ‖c a‖ₑ ^ p) ^ (1 / p) := by sorry

end OMA.S_mo_241861
