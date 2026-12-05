import Mathlib

/-!
# A decomposition into cubes meeting the boundary

Source: https://mathoverflow.net/questions/511007

In this variant of a Whitney decomposition, the closed cubes themselves
must meet the boundary. We use cubes parallel to the coordinate axes,
with a common positive side length in every coordinate of each cube.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_511007

/-- The closed coordinate cube with lower corner `a` and side length `s`. -/
def cube {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (a i + s)}

/-- Every nonempty bounded open set has the requested boundary-touching decomposition. -/
theorem main :
    ∀ (n : ℕ) (_hn : 0 < n) (Ω : Set (Fin n → ℝ)),
      IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
        ∃ cubes : Set (Set (Fin n → ℝ)),
          Ω ⊆ ⋃₀ cubes ∧
          (∀ Q ∈ cubes, (∃ (a : Fin n → ℝ) (s : ℝ), 0 < s ∧ Q = cube a s) ∧
            interior Q ⊆ Ω ∧ (Q ∩ frontier Ω).Nonempty) ∧
          cubes.Pairwise (fun Q R => Disjoint (interior Q) (interior R)) := by
  sorry

end OMA.S_mo_511007
