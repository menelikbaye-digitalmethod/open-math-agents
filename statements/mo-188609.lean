import Mathlib

/-!
# Cores of infinite graphs

Source: https://mathoverflow.net/questions/188609

Question (MathOverflow 188609). Let `κ` be a cardinal and `Grph(κ)` the set of graphs `G = (V, E)`
with `V ⊆ κ`. Preorder `Grph(κ)` by `G → H` if there is a graph homomorphism `G → H`, and call the
classes of `G ↔ H` (homomorphisms both ways) hom-equivalence classes. For finite `κ`:
1. every hom-equivalence class contains a unique (up to isomorphism) element of smallest
   cardinality, its core;
2. if `G` is a core of a hom-equivalence class, every homomorphism `G → G` is an isomorphism.
Do these statements stay valid in `Grph(κ)` for infinite `κ`?

`main` states the answer: no, neither statement holds for all infinite `κ`.

Conventions: the cardinal `κ` is represented by a type `K` (of cardinality `κ`), a graph of
`Grph(κ)` is a vertex set `V : Set K` with a `SimpleGraph V`, homomorphisms and isomorphisms are
Mathlib's `→g` and `≃g`, and the cardinality of a graph is that of its vertex set.
-/

namespace OMA.S_mo_188609

/-- A graph whose vertex set is a subset of `K`. -/
structure Gr (K : Type) where
  V : Set K
  G : SimpleGraph V

/-- Homomorphism equivalence: homomorphisms in both directions. -/
def HomEquiv {K : Type} (A B : Gr K) : Prop :=
  Nonempty (A.G →g B.G) ∧ Nonempty (B.G →g A.G)

/-- `C` has the smallest cardinality in the hom-equivalence class of `A`. -/
def IsSmallest {K : Type} (C A : Gr K) : Prop :=
  HomEquiv C A ∧ ∀ D : Gr K, HomEquiv D A → Cardinal.mk C.V ≤ Cardinal.mk D.V

/-- Statement 1 in `Grph(K)`: each class has an element of smallest cardinality, unique up to
isomorphism among the elements of that cardinality. -/
def Statement1 (K : Type) : Prop :=
  ∀ A : Gr K, ∃ C : Gr K, IsSmallest C A ∧
    ∀ D : Gr K, IsSmallest D A → Nonempty (D.G ≃g C.G)

/-- Statement 2 in `Grph(K)`: every endomorphism of a core is an isomorphism. -/
def Statement2 (K : Type) : Prop :=
  ∀ C : Gr K, IsSmallest C C → ∀ f : C.G →g C.G, Function.Bijective f

/-- Neither statement holds for every infinite `κ`. -/
theorem main :
    (¬ ∀ (K : Type) [Infinite K], Statement1 K) ∧ (¬ ∀ (K : Type) [Infinite K], Statement2 K) := by
  sorry

end OMA.S_mo_188609
