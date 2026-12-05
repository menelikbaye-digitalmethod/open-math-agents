import Mathlib

/-!
# Atomic parts of lexicographic products of vertex-transitive graphs

Source: https://mathoverflow.net/questions/227141
Credit: @Andyi955

Let `H₁` and `H₂` be finite connected vertex-transitive simple graphs such that `H₁` is not
complete and `|V(H₂)| ≥ 2`. The lexicographic product `G = H₁ ∘ H₂` has vertex set
`V(H₁) × V(H₂)`, where `(x₁, x₂)` and `(y₁, y₂)` are adjacent whenever `x₁` and `y₁` are
adjacent in `H₁`, or `x₁ = y₁` and `x₂` and `y₂` are adjacent in `H₂`.

A vertex cutset of `G` is a subset `C ⊆ V(G)` whose removal disconnects `G` (so `G - C` has
at least two connected components). A minimum cutset is a cutset of smallest cardinality.
A part of `G` is the vertex set of a connected component of `G - C` for some minimum cutset
`C`, and an atomic part is a part of smallest cardinality.

MathOverflow #227141 asks about Watkins (1970, Connectivity of Transitive Graphs, JCT, p. 28),
which remarks that the atomic parts of `G = H₁ ∘ H₂` are all isomorphic to `H₂`. The author
notes that this holds under the additional hypothesis `κ(H₁) = δ(H₁)` and asks whether the
result holds without that extra assumption.

## Encoding

* `lexProd H₁ H₂ : SimpleGraph (V₁ × V₂)` is the lexicographic product `H₁ ∘ H₂`.
* `IsVertexTransitive G` states that for all `u v`, some automorphism `f : G ≃g G` maps
  `u` to `v`.
* `IsCutset G C` states `¬ (G.induce (C : Set V)ᶜ).Preconnected`, i.e., `G - C` has at
  least two connected components.
* `IsMinCutset G C` states that `C` is a cutset of minimum cardinality.
* `IsPart G A` states that `A` is the vertex set (in `V`) of a connected component of
  `G - C` for some minimum cutset `C`.
* `IsAtomicPart G A` states that `A` is a part of `G` of minimum cardinality (`Nat.card A`).
* `main` formalizes the claim that every atomic part of `H₁ ∘ H₂` induces a subgraph
  isomorphic to `H₂`.
-/

namespace OMA.S_mo_227141

/-- The lexicographic product `H₁ ∘ H₂` of two simple graphs `H₁` and `H₂`. -/
def lexProd {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) where
  Adj x y := H₁.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H₂.Adj x.2 y.2)
  symm := ⟨by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ (h | ⟨rfl, h⟩)
    · exact Or.inl (H₁.symm.symm _ _ h)
    · exact Or.inr ⟨rfl, H₂.symm.symm _ _ h⟩⟩
  loopless := ⟨by
    rintro ⟨x₁, x₂⟩ (h | ⟨_, h⟩)
    · exact H₁.loopless.irrefl x₁ h
    · exact H₂.loopless.irrefl x₂ h⟩

/-- A simple graph is vertex-transitive if its automorphism group acts transitively on
vertices. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ f : G ≃g G, f u = v

/-- A finite vertex cutset of `G`: a set `C` of vertices such that `G - C` is disconnected
(has at least two connected components). -/
def IsCutset {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  ¬ (G.induce (C : Set V)ᶜ).Preconnected

/-- A minimum vertex cutset of `G`: a cutset of minimum cardinality. -/
def IsMinCutset {V : Type*} (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsCutset G C ∧ ∀ C' : Finset V, IsCutset G C' → C.card ≤ C'.card

/-- A part of `G`: the vertex set of a connected component of `G - C` for some minimum
cutset `C`. -/
def IsPart {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∃ (C : Finset V) (K : (G.induce (C : Set V)ᶜ).ConnectedComponent),
    IsMinCutset G C ∧ A = Subtype.val '' K.supp

/-- An atomic part of `G`: a part of `G` of minimum cardinality. -/
def IsAtomicPart {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  IsPart G A ∧ ∀ B : Set V, IsPart G B → Nat.card A ≤ Nat.card B

/-- **MathOverflow #227141**: If `H₁` and `H₂` are finite connected vertex-transitive simple
graphs with `H₁` not complete and `|V(H₂)| ≥ 2`, then every atomic part of the lexicographic
product `H₁ ∘ H₂` induces a subgraph isomorphic to `H₂`. -/
theorem main :
    ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂]
      (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
      H₁.Connected →
      H₂.Connected →
      IsVertexTransitive H₁ →
      IsVertexTransitive H₂ →
      H₁ ≠ ⊤ →
      2 ≤ Fintype.card V₂ →
      ∀ A : Set (V₁ × V₂),
        IsAtomicPart (lexProd H₁ H₂) A →
        Nonempty ((lexProd H₁ H₂).induce A ≃g H₂) := by
  sorry

end OMA.S_mo_227141
