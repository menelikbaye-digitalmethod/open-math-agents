import Mathlib

/-!
# Campbell's list of irreducible group-graph reciprocal pairs

Source: https://arxiv.org/abs/2005.13566 (Kirsty Campbell, Group-Graph Reciprocal Pairs)

## The problem (as the source states it)

For a simple graph `Γ` on `n` vertices and a group `G ≤ Aut(Γ)` of permutations of its vertices,
the orbital chromatic polynomial `P_{Γ,G}(x)` counts the `G`-orbits of proper colourings of `Γ`
with `x` colours, and the cycle polynomial of Cameron and Semeraro is
`F_G(x) = (1/|G|) ∑_{g ∈ G} x^{c(g)}`, where `c(g)` is the number of cycles of `g`
(fixed points included). The pair `(Γ, G)` is *reciprocal* when `P_{Γ,G}(x) = (-1)^n F_G(-x)`.

A reciprocal pair is *irreducible* if there is no non-trivial decomposition
`Γ = Γ₁ ∪ ⋯ ∪ Γₘ` with subgroups `Gᵢ ≤ G`, `Gᵢ ≤ Aut(Γᵢ)`, such that either
(1) `G = G₁ × ⋯ × Gₘ` with each `(Γᵢ, Gᵢ)` reciprocal, or
(2) all `Γᵢ` are isomorphic, all `Gᵢ` are isomorphic and `G = G₀ ≀ H`.

Conjecture (page 3): if `(Γ, G)` is an irreducible reciprocal pair, then one of the following
holds:
1. `Γ` is a null graph and `G` has no odd permutations, or `Γ = Kₙ` and `G = Sₙ`;
2. `Γ` is a 4-cycle and `G ≅ Aut(Γ)`;
3. `Γ` is a `k`-star (a `k`-clique together with further vertices adjacent exactly to the
   clique) and `G` is the group of Theorem 1.

## Formalization notes

* Vertices are a finite type `V`; `G` is a subgroup of `Equiv.Perm V` acting by automorphisms.
* By Burnside's lemma, `|G| · P_{Γ,G}(c)` is the total number of pairs `(g, f)` with `g ∈ G` and
  `f` a proper `c`-colouring fixed by `g`. `IsReciprocal` multiplies both sides of the source
  identity by `|G|` and asks for equality at every positive integer `c`, which is equivalent to
  the polynomial identity. The number of cycles of `g` is the number of `SameCycle` classes.
* `Reducible` is generous: a vertex labelling `part` with at least two parts and no edge between
  parts, together with either subgroups of `G` supported on single parts that generate `G`
  (they then commute and `G` is their internal direct product; reciprocity of the pieces is not
  required) or pairwise isomorphic induced pieces (no condition on `G`). This covers both
  clauses of the source, so `IsIrreducible` here implies the source's irreducibility.
* In clause 3 the group is left unconstrained. Clauses 1 and 2 keep their group conditions.
* Because of the last two points the formal statement is implied by the source conjecture.
-/

namespace OMA.S_arxiv_2005_13566

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `g` is an automorphism of `Γ`. -/
def IsAut (Γ : SimpleGraph V) (g : Equiv.Perm V) : Prop :=
  ∀ u v, Γ.Adj (g u) (g v) ↔ Γ.Adj u v

/-- `|G|` times the cycle polynomial: `∑_{g ∈ G} X ^ (number of cycles of g)`. -/
noncomputable def cyclePoly (G : Subgroup (Equiv.Perm V)) [Fintype G] : Polynomial ℤ := by
  classical
  exact ∑ g : G, Polynomial.X ^
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (g : Equiv.Perm V)))

/-- Proper colourings of `Γ` with colours `Fin c` that are fixed by `g`. -/
noncomputable def fixedColourings (Γ : SimpleGraph V) (g : Equiv.Perm V) (c : ℕ) :
    Finset (V → Fin c) := by
  classical
  exact Finset.univ.filter fun f =>
    (∀ u v, Γ.Adj u v → f u ≠ f v) ∧ (∀ v, f (g v) = f v)

/-- `(Γ, G)` is a reciprocal pair: `|G| P_{Γ,G}(c) = (-1)^n |G| F_G(-c)` for all `c > 0`. -/
def IsReciprocal (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) [Fintype G] : Prop :=
  ∀ c : ℕ, 0 < c →
    ((∑ g : G, (fixedColourings Γ g c).card : ℕ) : ℤ) =
      (-1) ^ Fintype.card V * (cyclePoly G).eval (-(c : ℤ))

/-- A non-trivial decomposition of `(Γ, G)` in the sense of either clause of the source. -/
def Reducible (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∃ part : V → Fin m,
    Function.Surjective part ∧
    (∀ u v, Γ.Adj u v → part u = part v) ∧
    ((∃ Gi : Fin m → Subgroup (Equiv.Perm V),
      (∀ i, Gi i ≤ G) ∧
      (∀ i g, g ∈ Gi i → ∀ v, part v ≠ i → g v = v) ∧
      Subgroup.closure (⋃ i, (Gi i : Set (Equiv.Perm V))) = G) ∨
    (∀ i j : Fin m,
      Nonempty ((Γ.induce {v | part v = i}) ≃g (Γ.induce {v | part v = j}))))

/-- `(Γ, G)` admits no non-trivial decomposition. -/
def IsIrreducible (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) : Prop :=
  ¬ Reducible Γ G

/-- The pairs on Campbell's list (clause 3 without its condition on the group). -/
def Listed (Γ : SimpleGraph V) (G : Subgroup (Equiv.Perm V)) : Prop :=
  ((∀ u v, ¬ Γ.Adj u v) ∧ ∀ g ∈ G, Equiv.Perm.sign g = 1) ∨
  ((∀ u v, u ≠ v → Γ.Adj u v) ∧ G = ⊤) ∨
  (Nonempty (Γ ≃g SimpleGraph.cycleGraph 4) ∧ ∀ g : Equiv.Perm V, g ∈ G ↔ IsAut Γ g) ∨
  (∃ k : ℕ, 1 ≤ k ∧ k < Fintype.card V ∧ ∃ K : Finset V,
    K.card = k ∧ ∀ u v, Γ.Adj u v ↔ u ≠ v ∧ (u ∈ K ∨ v ∈ K))

/-- Campbell's conjecture: every irreducible reciprocal pair is on the list. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (G : Subgroup (Equiv.Perm V)) [Fintype G],
    (∀ g ∈ G, IsAut Γ g) → IsReciprocal Γ G → IsIrreducible Γ G → Listed Γ G := by
  sorry

end OMA.S_arxiv_2005_13566
