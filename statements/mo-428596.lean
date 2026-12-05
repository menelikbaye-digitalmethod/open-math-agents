import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Groups of non-orientable genus 1 and 2

Source: https://mathoverflow.net/questions/428596 (2022).
Credit: @yhay81

The question asks whether infinitely many finite groups have non-orientable genus `1` (or `2`),
the non-orientable genus of a group being the least non-orientable genus of its connected Cayley
graphs. Among its examples it states that the quaternion group has non-orientable genus `2`, and
in a comment the asker explains: "any minimal Cayley graph of the Quaternion group is isomorphic
to `K_{4,4}`, which has non-orientable genus `2`".

The graph isomorphism is stated here for every minimal generating set. In `Q₈` (Mathlib's
`QuaternionGroup 2`), a generating set that is minimal under inclusion consists of two elements
`x, y` of order `4` with `y ≠ x, x⁻¹`; the Cayley graph `Cay(Q₈, {x, x⁻¹, y, y⁻¹})` (vertices
`Q₈`, `g ∼ h` iff `g⁻¹ h ∈ {x, x⁻¹, y, y⁻¹}`) is isomorphic to the complete bipartite graph
`K_{4,4}`.

Not stated here: the genus of `K_{4,4}`, and the questions (infinitely many groups of
non-orientable genus `1` or `2`).
-/

namespace OMA.S_mo_428596

/-- The Cayley graph of `G` for the inverse-closed set `{x, x⁻¹, y, y⁻¹}`. -/
def cayley {G : Type} [Group G] (x y : G) : SimpleGraph G :=
  SimpleGraph.fromRel fun g h => g⁻¹ * h = x ∨ g⁻¹ * h = x⁻¹ ∨ g⁻¹ * h = y ∨ g⁻¹ * h = y⁻¹

/-- Every minimal Cayley graph of the quaternion group `Q₈` is `K_{4,4}`. -/
theorem main :
    ∀ x y : QuaternionGroup 2, orderOf x = 4 → orderOf y = 4 → y ≠ x → y ≠ x⁻¹ →
      Nonempty (cayley x y ≃g completeBipartiteGraph (Fin 4) (Fin 4)) := by
  sorry

end OMA.S_mo_428596
