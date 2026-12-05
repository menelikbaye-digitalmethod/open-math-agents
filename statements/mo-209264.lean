import Mathlib

/-!
# Graphs with no homomorphism and no minor relation

Source: https://mathoverflow.net/questions/209264
Credit: @GarnetCullet

The source asks for an example of two simple undirected graphs `G`, `H` such that there is no
graph homomorphism between them (in either direction), `H` is not a minor of `G`, and `G` is not
a minor of `H`. (The source's comments confirm that both directions are meant.)

The source defines minors as follows. Disjoint sets `S, T ⊆ V(G)` are *connected to each other*
if some `s ∈ S`, `t ∈ T` are adjacent. `H` is a minor of `G` if there are a family of pairwise
disjoint connected subsets of `V(G)` and a bijection `φ` from `V(H)` onto that family such that
`φ v` and `φ w` are connected to each other whenever `v w` is an edge of `H`.

Choices made here:

* `IsMinor G H` ("`H` is a minor of `G`") is that definition, with `φ : W → Set V`. "Connected
  subset" is read as: the induced subgraph on it is connected (in particular nonempty). Pairwise
  disjoint nonempty sets are distinct, so `φ` is automatically a bijection onto its image.
* The graphs are required to be finite, the usual setting for graph minors; this only makes the
  existence claim stronger.
-/

namespace OMA.S_mo_209264

/-- `IsMinor G H`: `H` is a minor of `G`, in the sense of the source. -/
def IsMinor {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ φ : W → Set V, (∀ w, (G.induce (φ w)).Connected) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → Disjoint (φ w₁) (φ w₂)) ∧
    ∀ w₁ w₂, H.Adj w₁ w₂ → ∃ s ∈ φ w₁, ∃ t ∈ φ w₂, G.Adj s t

theorem main :
    ∃ (V W : Type), Finite V ∧ Finite W ∧ ∃ (G : SimpleGraph V) (H : SimpleGraph W),
      IsEmpty (G →g H) ∧ IsEmpty (H →g G) ∧ ¬ IsMinor G H ∧ ¬ IsMinor H G := by
  sorry

end OMA.S_mo_209264
