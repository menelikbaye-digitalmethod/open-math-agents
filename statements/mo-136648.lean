import Mathlib

/-!
# Counting trees and graphs with specified root-distance counts

Source: https://mathoverflow.net/questions/136648
Credit: @Katsurado

The three counts are given by finite sums over adjacency relations. For trees
the root is distinguished and isomorphisms preserve it. In the last question
the graph has no distinguished vertex and the prescribed profile need only
occur at one vertex. The source calls the length of the profile the diameter,
so the diameter test below uses the whole graph. A final level can have size
zero when the chosen root is not an endpoint of a diameter.
-/

namespace OMA.S_mo_136648

abbrev Vertex {k : ℕ} (d : Fin k → ℕ) := Unit ⊕ (Σ i : Fin k, Fin (d i))

abbrev Graph {k : ℕ} (d : Fin k → ℕ) := SimpleGraph (Vertex d)

def root {k : ℕ} (d : Fin k → ℕ) : Vertex d := Sum.inl ()

def level {k : ℕ} {d : Fin k → ℕ} : Vertex d → ℕ
  | .inl _ => 0
  | .inr p => p.1.val + 1

def profile {k : ℕ} (d : Fin k → ℕ) (G : Graph d) (r : Vertex d) : Prop :=
  ∀ i : Fin k, {v : Vertex d | G.dist r v = i.val + 1}.ncard = d i

def graphConditions {k : ℕ} {d : Fin k → ℕ} (trees : Bool) (cap : Option ℕ)
    (G : Graph d) : Prop :=
  G.Connected ∧ G.diam = k ∧ (trees = true → G.IsTree) ∧
    ∀ c, cap = some c → ∀ v, (G.neighborSet v).ncard ≤ c

/-- The root label is fixed only for the first two counts. -/
def isoClass {k : ℕ} (d : Fin k → ℕ) (rooted : Bool) (G : Graph d) : Set (Graph d) :=
  {J | ∃ e : G ≃g J, rooted = true → e (root d) = root d}

noncomputable def classCount {k : ℕ} (d : Fin k → ℕ) (rooted trees : Bool)
    (cap : Option ℕ) : ℕ :=
  (isoClass d rooted '' {G : Graph d | graphConditions trees cap G ∧
    ∃ r : Vertex d, (rooted = true → r = root d) ∧ profile d G r}).ncard

/-- A local rule for generating adjacency relations with the fixed label layers.
Every vertex in a positive layer has a predecessor. An edge cannot skip a layer. -/
def fixedLayers {k : ℕ} (d : Fin k → ℕ) (G : Graph d) : Prop :=
  (∀ u v : Vertex d, G.Adj u v → level (d := d) u ≤ level (d := d) v + 1) ∧
  (∀ v : Vertex d, v ≠ root d → ∃ u : Vertex d, G.Adj v u ∧ level (d := d) u + 1 = level (d := d) v)

noncomputable def automorphisms {k : ℕ} (d : Fin k → ℕ) (rooted : Bool) (G : Graph d) : ℕ :=
  {p : Equiv.Perm (Vertex d) | (rooted = true → p (root d) = root d) ∧
    ∀ u v, G.Adj (p u) (p v) ↔ G.Adj u v}.ncard

/-- Each unrooted labeled graph is weighted by the reciprocal of the number
of eligible roots. The factorials count relabelings within fixed layers. -/
noncomputable def labeledSum {k : ℕ} (d : Fin k → ℕ) (rooted trees : Bool)
    (cap : Option ℕ) : ℚ := by
  classical
  exact (∑ G : Graph d, if graphConditions trees cap G ∧ fixedLayers d G then
      (automorphisms d rooted G : ℚ) /
        (if rooted = true then 1 else ({v : Vertex d | profile d G v}.ncard : ℚ))
    else 0) / (∏ i : Fin k, ((d i).factorial : ℚ))

theorem main : ∀ (k : ℕ) (d : Fin k → ℕ) (c : ℕ),
    (classCount d true true none : ℚ) = labeledSum d true true none ∧
    (classCount d true true (some c) : ℚ) = labeledSum d true true (some c) ∧
    (classCount d false false none : ℚ) = labeledSum d false false none := by
  sorry

end OMA.S_mo_136648
