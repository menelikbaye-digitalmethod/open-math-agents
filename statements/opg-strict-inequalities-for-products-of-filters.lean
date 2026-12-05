import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Porton's strict inequalities for products of filters

Open Problem Garden: https://www.openproblemgarden.org/op/strict_inequalities_for_products_of_filters
Porton, General Topology as Ordered Semigroup Actions, §25.1, Definitions 1359 and 1361
and Conjecture 1365: https://math.portonvictor.org/binaries/volume-1.pdf#page=290

The two infima below are taken in the reverse-inclusion order on filters.
The last product in the chain is the ordinary filter product.
-/

namespace OMA.S_opg_strict_inequalities_for_products_of_filters

open Filter Set

variable {α β : Type*}

/-- A set meshes with a filter when it meets each member. -/
def Meshes (F : Filter α) (s : Set α) : Prop :=
  ∀ u ∈ F, ∃ a ∈ s, a ∈ u

/-- A relation meets every rectangle with sides meshing with the two filters. -/
def MeetsRectangles (F : Filter α) (G : Filter β) (r : Set (α × β)) : Prop :=
  ∀ s t, Meshes F s → Meshes G t → (s ×ˢ t ∩ r).Nonempty

/-- The second product, obtained by taking the infimum of the covering principal reloids. -/
noncomputable def second (F : Filter α) (G : Filter β) : Filter (α × β) :=
  ⨅ r : {r : Set (α × β) // MeetsRectangles F G r}, Filter.principal r.val

/-- The left oblique product uses a principal filter on some member of the right filter. -/
noncomputable def oblique (F : Filter α) (G : Filter β) : Filter (α × β) :=
  ⨅ r : {r : Set (α × β) // ∃ t ∈ G, MeetsRectangles F (Filter.principal t) r},
    Filter.principal r.val

def BothStrict (F : Filter α) (G : Filter β) : Prop :=
  second F G < oblique F G ∧ oblique F G < F ×ˢ G

/-- Both strict inequalities hold for some pair of filters and, more specifically,
for the positive one-sided neighborhood filter of zero in each coordinate. -/
theorem main :
    (∃ (α β : Type) (F : Filter α) (G : Filter β), BothStrict F G) ∧
    (let P := nhdsWithin (0 : ℝ) (Ioi 0); BothStrict P P) := by
  sorry

end OMA.S_opg_strict_inequalities_for_products_of_filters
