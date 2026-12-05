import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Basic

/-!
# Asymmetric graphs stable under 3-dimensional Weisfeiler–Leman

Source: https://mathoverflow.net/questions/336798
Credit: @liquidk

David Roberson asks whether there is a nontrivial finite asymmetric graph
whose partition of ordered triples into initial isomorphism types is already
stable. The order bound excludes the empty and one-vertex examples. The
source also asks a weaker question about diagonal triples at stabilization.
-/

namespace OMA.S_mo_336798

abbrev Triple (n : ℕ) := Fin 3 → Fin n

/-- The equality and adjacency tables of an ordered triple, including repeats. -/
def initialColor {n : ℕ} (G : SimpleGraph (Fin n)) (t : Triple n) :
    Fin 3 → Fin 3 → Prop × Prop :=
  fun i j => (t i = t j, G.Adj (t i) (t j))

/-- For each vertex v, record together the three colors obtained by replacing
one coordinate of t by v. Multiplicity counts how many vertices give each record. -/
def replacementColors {n : ℕ} (G : SimpleGraph (Fin n)) (t : Triple n) :
    Multiset (Fin 3 → Fin 3 → Fin 3 → Prop × Prop) :=
  (Finset.univ : Finset (Fin n)).val.map fun v i =>
    initialColor G (Function.update t i v)

/-- One refinement preserves every initial color class. Since each refined
color retains its old color, this is exactly stability of the initial partition. -/
def Stable3WL {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b : Triple n, initialColor G a = initialColor G b →
    replacementColors G a = replacementColors G b

theorem main : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ n ∧ (∀ (f : G ≃g G) (v : Fin n), f v = v) ∧ Stable3WL G := by
  sorry

end OMA.S_mo_336798
