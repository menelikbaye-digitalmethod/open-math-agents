import Mathlib

/-!
# Does each weakly feathered topological group admit an injective homomorphism into a feathered topological group?

Source: https://mathoverflow.net/questions/277243

Definitions from the question. As usual in this area (Arhangel'skii-Tkachenko), topological
groups are Hausdorff, and the compact sets below are non-empty:
* `G` is ω-narrow if for each non-empty open `U ⊆ G` there is a countable `C ⊆ G` with
  `G = C U = U C`;
* `G` is feathered if it contains a non-empty compact set `K` with a countable
  neighbourhood base in `G` (countably many open sets containing `K` such that every open
  set containing `K` contains one of them);
* `G` is weakly feathered if it contains a non-empty compact `G_δ`-set.

Problem: does each weakly feathered ω-narrow topological group admit a continuous
injective homomorphism into a feathered topological group? This statement records the
affirmative answer.
-/

namespace OMA.S_mo_277243

/-- `G` is ω-narrow. -/
def IsOmegaNarrow (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, IsOpen U → U.Nonempty → ∃ C : Set G, C.Countable ∧
    (∀ g : G, ∃ c ∈ C, ∃ u ∈ U, g = c * u) ∧ (∀ g : G, ∃ c ∈ C, ∃ u ∈ U, g = u * c)

/-- `G` is feathered: some non-empty compact set has a countable neighbourhood base. -/
def IsFeathered (G : Type) [TopologicalSpace G] : Prop :=
  ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ ∃ W : ℕ → Set G,
    (∀ n, IsOpen (W n) ∧ K ⊆ W n) ∧ ∀ V : Set G, IsOpen V → K ⊆ V → ∃ n, W n ⊆ V

/-- `G` is weakly feathered: it contains a non-empty compact `G_δ`-set. -/
def IsWeaklyFeathered (G : Type) [TopologicalSpace G] : Prop :=
  ∃ K : Set G, K.Nonempty ∧ IsCompact K ∧ IsGδ K

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
    IsOmegaNarrow G → IsWeaklyFeathered G →
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : T2Space H), IsFeathered H ∧ ∃ f : G →* H, Continuous f ∧ Function.Injective f := by
  sorry

end OMA.S_mo_277243
