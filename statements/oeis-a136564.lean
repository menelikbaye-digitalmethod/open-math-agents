import Mathlib

/-!
# Stabilization for directed multigraphs without isolated vertices

Source: https://oeis.org/A136564 and https://oeis.org/A144047
Credit: @sarveshkapre

The directed multigraphs are unlabeled and may have loops and parallel
arcs. They are represented canonically by the multiset of their weak
component isomorphism classes. An arc indexing represents multiplicities.
A component has at least one arc, excluding isolated vertices while
retaining single vertices incident to loops.
-/

open scoped BigOperators

namespace OMA.S_oeis_a136564

/-- Forget the orientation, multiplicity and loops, retaining weak connectivity. -/
def skeleton {m v : ℕ} (a : Fin m → Fin v × Fin v) : SimpleGraph (Fin v) where
  Adj i j := i ≠ j ∧ ∃ k, a k = (i,j) ∨ a k = (j,i)
  symm := ⟨by
    intro i j
    rintro ⟨hne,k,h⟩
    exact ⟨hne.symm,k,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure RawComponent where
  v : ℕ
  m : ℕ
  arc : Fin m → Fin v × Fin v
  connected : (skeleton arc).Connected
  positive : 0 < m

def Iso (A B : RawComponent) : Prop :=
  ∃ ev : Fin A.v ≃ Fin B.v, ∃ em : Fin A.m ≃ Fin B.m,
    ∀ i, Prod.map ev ev (A.arc i) = B.arc (em i)

def componentSetoid : Setoid RawComponent where
  r := Iso
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨Equiv.refl _, Equiv.refl _, fun i => by simp [Prod.map]⟩
    · intro a b
      rintro ⟨ev,em,h⟩
      refine ⟨ev.symm,em.symm,fun i => ?_⟩
      have hh := congrArg (Prod.map ev.symm ev.symm) (h (em.symm i))
      simpa [Prod.map] using hh.symm
    · intro a b c
      rintro ⟨ev,em,h⟩ ⟨ev',em',h'⟩
      refine ⟨ev.trans ev', em.trans em', fun i => ?_⟩
      have hh := congrArg (Prod.map ev' ev') (h i)
      exact hh.trans (h' _)

/-- Relabeling both endpoints and arc indices gives the same weak component. -/
abbrev Component := Quotient componentSetoid

def numVertices : Component → ℕ :=
  Quotient.lift RawComponent.v (by rintro _ _ ⟨ev,_,_⟩; simpa using Fintype.card_congr ev)

def numArcs : Component → ℕ :=
  Quotient.lift RawComponent.m (by rintro _ _ ⟨_,em,_⟩; simpa using Fintype.card_congr em)

/-- A directed multigraph up to isomorphism, given by its multiset of weak
components. All multiplicities and directions are retained in each class. -/
abbrev Digraph := Multiset Component

def arcs (g : Digraph) : ℕ := (g.map numArcs).sum

def vertices (g : Digraph) : ℕ := (g.map numVertices).sum

/-- The number of isomorphism classes with n arcs and v nonisolated vertices. -/
noncomputable def graphCount (n v : ℕ) : ℕ :=
  Nat.card {g : Digraph // arcs g = n ∧ vertices g = v}

/-- The reference values are explicitly specified by A144047. -/
noncomputable def a144047 (k : ℕ) : ℕ :=
  if k = 0 then 1 else graphCount (2*k) (3*k)

theorem main : ∀ n k : ℕ, 0 < n → 2*k ≤ n →
    graphCount n (2*n-k) = a144047 k := by
  sorry

end OMA.S_oeis_a136564
