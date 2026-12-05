import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2008_00573

abbrev Flag (e : ℕ) := Fin (4 * e)

/-- Flags lie in the same orbit under the selected involutions. -/
def SameOrbit {e : ℕ} (move : Fin 3 → Flag e → Flag e) (indices : Finset (Fin 3))
    (a b : Flag e) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ i ∈ indices, move i x = y) a b

/-- The flag model of a connected cellular map on a closed surface.
Moves 0, 1, 2 change the vertex, edge, or face, respectively.
The commuting 0 and 2 moves have four distinct flags in each edge orbit. -/
structure FlagMap (e : ℕ) where
  move : Fin 3 → Flag e → Flag e
  involutive : ∀ i, Function.Involutive (move i)
  noFixedPoint : ∀ i a, move i a ≠ a
  commute : ∀ a, move 0 (move 2 a) = move 2 (move 0 a)
  edgeOrbitSizeFour : ∀ a, move 0 (move 2 a) ≠ a
  connected : ∀ a b, SameOrbit move Finset.univ a b

/-- The number of flags at a vertex or face is twice its degree. The
vertex and face labels identify exactly the corresponding orbits. -/
def HasDegrees {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t : Fin m → ℕ) : Prop :=
  ∃ (vertex : Flag e → Fin n) (face : Flag e → Fin m),
    (∀ a b, vertex a = vertex b ↔ SameOrbit M.move {1, 2} a b) ∧
    (∀ a b, face a = face b ↔ SameOrbit M.move {0, 1} a b) ∧
    (∀ i, {a | vertex a = i}.ncard = 2 * d i) ∧
    ∀ j, {a | face a = j}.ncard = 2 * t j

/-- A surface is orientable exactly when its flag graph is bipartite. -/
def IsOrientable {e : ℕ} (M : FlagMap e) : Prop :=
  ∃ side : Flag e → Bool, ∀ i a, side (M.move i a) ≠ side a

/-- Conjecture 2 of Boros, Gurvich, Milanič and Vičič, which implies
Conjecture 1 by forgetting nonorientability. We use the even-sum condition
in Equation (1) and the Euler characteristic condition `n + m ≤ e`.
Source: https://arxiv.org/html/2008.00573
Flag convention: https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/19-surface-maps.html -/
theorem main :
    ∀ (e n m : ℕ), 0 < n → 0 < m →
      ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
        (∀ i, 0 < d i) → (∀ j, 0 < t j) →
        (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
          ∃ M : FlagMap e, HasDegrees M d t ∧ ¬ IsOrientable M := by
  sorry

end OMA.S_arxiv_2008_00573
