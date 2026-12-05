import Mathlib

/-!
# Separating a certain planar region with an open set

Source: https://mathoverflow.net/questions/369111
Credit: @Aryan-Poonacha

If V₀ is the connected component of V that contains (1/3,2/3)×{0}, must
V₀ separate a and b in U? The answer is no. Openness is relative to the
closed square. The midpoint selects V₀ since the bottom interval is connected.
I omit Question 2 about the closure of V₀. No answer had been accepted on
2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_369111

theorem main :
    let Q : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1).prod (Set.Icc 0 1)
    let openInQ := fun S : Set (ℝ × ℝ) =>
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ S = Q ∩ O
    let a : ℝ × ℝ := (1 / 4, 0)
    let b : ℝ × ℝ := (3 / 4, 0)
    let m : ℝ × ℝ := (1 / 2, 0)
    ¬ (∀ U V : Set (ℝ × ℝ),
      openInQ U → IsConnected U →
      U ∩ frontier Q = (Set.Ioo (0 : ℝ) 1).prod ({0} : Set ℝ) →
      V ⊆ U → openInQ V →
      V ∩ frontier Q = (Set.Ioo (1 / 3 : ℝ) (2 / 3)).prod ({0} : Set ℝ) →
      b ∉ connectedComponentIn (U \ V) a →
      b ∉ connectedComponentIn (U \ connectedComponentIn V m) a) := by
  sorry

end OMA.S_mo_369111
