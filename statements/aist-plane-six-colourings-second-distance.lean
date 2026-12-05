import Mathlib

/-!
# Six-colourings of the plane with a second forbidden distance

Source: https://arxiv.org/abs/2404.05509 (Mundinger, Pokutta, Spiegel and Zimmer,
Extending the Continuum of Six-Colorings, 2024); question collected by Marcello Pichini's
AI Science Tracker.

The problem, as stated in the catalogue: let `D` be the set of real `d > 0` for which the
Euclidean plane can be coloured with six colours so that no two points at distance 1 get
the same colour among colours 1–5 and no two points at distance `d` both get colour 6.
Determine `D`. Such colourings were previously known only for `√2 − 1 ≤ d ≤ 1/√5` (Hoffman
and Soifer; Soifer). Mundinger, Pokutta, Spiegel and Zimmer showed `[0.354, 0.657] ⊆ D`, by
two constructions (`0.354 ≤ d ≤ 0.553` and `0.418 ≤ d ≤ 0.657`). Note that `1 ∈ D` holds
exactly when the plane can be 6-coloured with no monochromatic unit distance (the
Hadwiger–Nelson problem, catalogued separately).

Modelling choices:
* The problem asks to determine `D`, and the source gives no conjectured answer. Statement
  files here cannot carry an answer placeholder, so, as in the merged statement
  `aist-difference-bases-constant`, `main` records the current state of knowledge the
  catalogue gives: `[0.354, 0.657] ⊆ D`. The earlier range `[√2 − 1, 1/√5]`
  (about `[0.4142, 0.4472]`) lies inside it, so it adds nothing to `main`. Determining `D`
  itself is not expressible without a conjectured answer.
* The plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean distance. Colours are `Fin 6`;
  the catalogue's colours 1–5 are `0, …, 4` and its colour 6 is `5` (`sixth` below).
* A colouring is admissible for `d` when two points at distance 1 sharing a colour must
  both have colour 6, and no two points at distance `d` both have colour 6. Points at
  distance `d` in colours 1–5, and points at distance 1 in colour 6, are unconstrained,
  exactly as in the catalogue.
* The endpoints are written as the exact rationals `354/1000` and `657/1000`, the decimals
  printed in the source abstract (`0.354 ≤ d ≤ 0.657`).
-/

namespace OMA.S_aist_plane_six_colourings_second_distance

/-- The catalogue's colour 6, the colour with the second forbidden distance. -/
def sixth : Fin 6 := 5

/-- A colouring of the plane with six colours is admissible for the distance `d` when two
points at distance 1 can share a colour only if that colour is colour 6, and no two
points at distance `d` both get colour 6. -/
def Admissible (d : ℝ) (c : EuclideanSpace ℝ (Fin 2) → Fin 6) : Prop :=
  (∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = 1 → c x = c y → c x = sixth) ∧
  (∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = d → ¬ (c x = sixth ∧ c y = sixth))

/-- `D`: the distances `d > 0` for which an admissible six-colouring of the plane exists. -/
def D : Set ℝ :=
  {d : ℝ | 0 < d ∧ ∃ c : EuclideanSpace ℝ (Fin 2) → Fin 6, Admissible d c}

/-- The current state of knowledge recorded by the catalogue: every distance `d` with
`0.354 ≤ d ≤ 0.657` admits such a colouring (Mundinger, Pokutta, Spiegel and Zimmer). -/
theorem main : Set.Icc ((354 : ℝ) / 1000) (657 / 1000) ⊆ D := by
  sorry

end OMA.S_aist_plane_six_colourings_second_distance
