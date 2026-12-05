import Mathlib

/-!
# Counting coherent relabellings of a graph deck
Joseph Zambrano, MathOverflow 467929 (2024), https://mathoverflow.net/q/467929,
CC BY-SA 4.0. Formalization: @AndrewG179.
`A i` is the adjacency relation of the i-th padded vertex-deleted card; the
formula in fact applies to arbitrary lists of adjacency relations. We use ordered
vertex pairs, including nonedges and the diagonal. `u i` is the inverse of the
permutation matrix's labelling map, so ranges independently over all permutations.
An edge count of 0 or n−2 means exactly that the averaged entry is 0 or 1.
The closed sum chooses an incidence mask for each potential edge, then counts
independent single-card matches; it need not enumerate coherent permutation tuples.
No equivalence with the graph reconstruction conjecture is assumed.
-/
namespace OMA.S_mo_467929
open Finset
abbrev Vertex (n : ℕ) := Fin n
abbrev EdgePos (n : ℕ) := Vertex n × Vertex n
abbrev Lab (n : ℕ) := Equiv.Perm (Vertex n)

def allowed (n : ℕ) (m : Finset (Vertex n)) : Prop := m.card = 0 ∨ m.card = n - 2
instance (n : ℕ) (m : Finset (Vertex n)) : Decidable (allowed n m) := by unfold allowed; infer_instance
abbrev Mask (n : ℕ) := {m : Finset (Vertex n) // allowed n m}

def entry {n} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) (p : Lab n) (e : EdgePos n) : Bool := A i (p e.1) (p e.2)

def column {n} (A : Vertex n → Vertex n → Vertex n → Bool) (u : Vertex n → Lab n) (e : EdgePos n) : Finset (Vertex n) := univ.filter fun i => entry A i (u i) e

def countCoherent {n} (A : Vertex n → Vertex n → Vertex n → Bool) : ℕ :=
  (univ.filter fun u : Vertex n → Lab n => ∀ e, allowed n (column A u e)).card

def matchCard {n} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) (t : EdgePos n → Mask n) : ℕ :=
  (univ.filter fun p : Lab n => ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)).card

def automs {n} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) : ℕ :=
  (univ.filter fun p : Lab n => ∀ x y, A i (p x) (p y) = A i x y).card

abbrev Coherent {n} (A : Vertex n → Vertex n → Vertex n → Bool) :=
  {u : Vertex n → Lab n // ∀ e, allowed n (column A u e)}

abbrev Fiberwise {n} (A : Vertex n → Vertex n → Vertex n → Bool) :=
  Σ t : EdgePos n → Mask n, ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)}

theorem main : ∀ (n : ℕ), 3 ≤ n → ∀ A : Vertex n → Vertex n → Vertex n → Bool,
    Nonempty (Coherent A ≃ Fiberwise A) ∧
    countCoherent A = (∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t) ∧
    (∏ i : Vertex n, automs A i) ∣ countCoherent A := by
  sorry
end OMA.S_mo_467929
