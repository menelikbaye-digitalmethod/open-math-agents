import Mathlib

namespace OMA.S_oeis_a374883

open scoped BigOperators

abbrev Point := Fin 3 → ℝ
abbrev Circuit := Fin 6 → Point

def next (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- The links are the six segments between successive entries, including
the segment from the last entry to the first. -/
def CoversCube (p : Circuit) : Prop :=
  (∀ i, p i ≠ p (next i)) ∧
  ∀ v : Fin 3 → Bool, ∃ (i : Fin 6) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
    ∀ j : Fin 3, (1 - t) * p i j + t * p (next i) j =
      if v j then 1 else 0

noncomputable def length (p : Circuit) : ℝ :=
  ∑ i : Fin 6, Real.sqrt (∑ j : Fin 3, (p (next i) j - p i j)^2)

noncomputable def boxVolume (p : Circuit) : ℝ :=
  ∏ j : Fin 3,
    let coordinates := Set.range (fun i : Fin 6 => p i j)
    sSup coordinates - sInf coordinates

def IsShortest (p : Circuit) : Prop :=
  CoversCube p ∧ ∀ q : Circuit, CoversCube q → length p ≤ length q

/-- Among the length-minimizing six-link circuits covering the unit
cube's vertices, the least axis-aligned bounding-box volume is attained.
Source: https://oeis.org/A374883 -/
theorem main :
    IsLeast {v : ℝ | ∃ p : Circuit, IsShortest p ∧ boxVolume p = v}
      ((7 + 3 * Real.sqrt 5) / 2) := by
  sorry

end OMA.S_oeis_a374883
