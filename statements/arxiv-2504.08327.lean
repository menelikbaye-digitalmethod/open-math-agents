import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.NatCard

namespace OMA.S_arxiv_2504_08327

def reverseDarts {V : Type} (H : SimpleGraph V) : Equiv.Perm H.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

/-- A cyclic order of darts at each vertex, with all components of genus zero.
Isolated vertices have no facial dart orbit, so they contribute separately. -/
def HasPlanarRotation {V : Type} (H : SimpleGraph V) (rot : Equiv.Perm H.Dart) : Prop :=
  (∀ e, (rot e).fst = e.fst) ∧
  (∀ e f, e.fst = f.fst → rot.SameCycle e f) ∧
  Nat.card V + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ((reverseDarts H).trans rot))) +
      Nat.card {v : V // H.neighborSet v = ∅} =
    Nat.card H.edgeSet + 2 * Nat.card H.ConnectedComponent

/-- The vertex none replaces the crossing of the two diagonals.
Its four incident darts appear in cyclic order 0, 1, 2, 3. -/
def HasOneCrossing {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin 4 ↪ Fin n) : Prop :=
  G.Adj (v 0) (v 2) ∧ G.Adj (v 1) (v 3) ∧
  ∃ H : SimpleGraph (Option (Fin n)),
    (∀ a b, H.Adj (some a) (some b) ↔
      G.Adj a b ∧ s(a, b) ≠ s(v 0, v 2) ∧ s(a, b) ≠ s(v 1, v 3)) ∧
    (∀ a, H.Adj none (some a) ↔ ∃ i, v i = a) ∧
    ∃ rot : Equiv.Perm H.Dart, HasPlanarRotation H rot ∧
      ∃ e : Fin 4 → H.Dart,
        (∀ i, (e i).fst = none ∧ (e i).snd = some (v i)) ∧
        ∀ i, rot (e i) = e (i + 1)

def NoSeparatingTriangles {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card = 3 → G.IsClique (S : Set (Fin n)) →
    (G.induce (S : Set (Fin n))ᶜ).Connected

/-- Dvořák, Lidický and Mohar, Conjecture 2, using a planar rotation
system of the graph obtained by making the crossing a vertex. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), NoSeparatingTriangles G →
      ∀ v : Fin 4 ↪ Fin n, HasOneCrossing G v →
        (∀ w : Fin n, (∀ i, v i ≠ w) → 5 ≤ Nat.card (G.neighborSet w)) →
        ∃ c : Fin n → Fin 4, ∀ a b, G.Adj a b → c a ≠ c b := by
  sorry

end OMA.S_arxiv_2504_08327
