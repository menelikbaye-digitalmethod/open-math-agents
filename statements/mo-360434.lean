import Mathlib

/-!
# The expected size of a subtree of any labelled rooted tree

Source: https://mathoverflow.net/questions/360434
Credit: @mythintios

The finite label set is `Fin n`. A rooted tree is a tree and a marked root.
The sampling space also marks the vertex whose descendant subtree is measured.
The root and the marked vertex may coincide. Each subtree includes its own root.
The formula follows from the distance law in Moon, *Counting Labelled Trees*,
Theorems 6.1 and 7.8. The shift of the mean depth by one also gives this formula
from Meir and Moon, *On the Altitude of Nodes in Random Trees*, §5.
-/

open scoped BigOperators

namespace OMA.S_mo_360434

abbrev LabelledTree (n : ℕ) := {G : SimpleGraph (Fin n) // G.IsTree}

noncomputable def pathTo {n : ℕ} (T : LabelledTree n) (r w : Fin n) : T.val.Walk r w :=
  (T.property.existsUnique_path r w).exists.choose

noncomputable def subtreeSize {n : ℕ} (T : LabelledTree n) (r v : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter (fun w => v ∈ (pathTo T r w).support)).card

noncomputable def expectedSubtreeSize (n : ℕ) : ℚ := by
  classical
  letI := Fintype.ofFinite (LabelledTree n)
  exact (∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, (subtreeSize T r v : ℚ)) /
    ((Fintype.card (LabelledTree n) : ℚ) * n * n)

noncomputable def candidate (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (1 - ((i + 1 : ℕ) : ℚ) / n)

theorem main : ∀ n : ℕ, 1 ≤ n → expectedSubtreeSize n = candidate n := by
  sorry

end OMA.S_mo_360434
