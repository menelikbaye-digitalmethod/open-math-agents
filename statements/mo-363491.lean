import Mathlib

/-!
# Genus of the graph complement

Source: https://mathoverflow.net/questions/363491

The question: a simple graph `G` on `n` vertices has (minimum, orientable) genus `g`.
What is the genus of its complement?  The asker guesses a formula of the shape
`genus (K_n) - g`, i.e. that the genus of `Gᶜ` is determined by `n` and `g`.

We formalize the question as: *is the genus of `Gᶜ` a function of `n` and of the genus of
`G`*, i.e. does there exist `f : ℕ → ℕ → ℕ` with `genus Gᶜ = f n (genus G)` for every
simple graph `G` on `Fin n`?  (The asker's guess is the special case
`f n g = genus (⊤ : SimpleGraph (Fin n)) - g`.)

## Definition of the genus

Mathlib has no topological graph embeddings, so we use the standard combinatorial
description of orientable embeddings (Heffter–Edmonds–Ringel rotation principle):

* A *rotation system* of `G` is a permutation `rot` of the darts (oriented edges) of `G`
  that fixes the tail vertex of every dart and acts as a single cycle on the set of darts
  leaving each vertex `v` (a cyclic ordering of the neighbours of `v`).
* The *face permutation* is `rot ∘ rev`, where `rev` reverses a dart; its orbits are the
  faces of the corresponding cellular embedding.  An isolated vertex forms its own sphere
  component with one face, so we add one face for every isolated vertex.
* For a connected graph, the cellular embedding given by a rotation system lies on the
  orientable surface of genus `g` with `V - E + F = 2 - 2 g`, every cellular orientable
  embedding arises this way, and minimum genus embeddings are cellular.  For a graph with
  `c` connected components the genus is the sum of the genera of its components
  (Battle–Harary–Kodama–Youngs), and rotation systems of `G` are exactly tuples of rotation
  systems of its components.  Hence
  `genus G = min over rotation systems of (2 c + E - V - F) / 2`,
  which we write without truncated subtraction as the least `g` such that some rotation
  system satisfies `V + F + 2 g = 2 c + E`.
-/

namespace OMA.S_mo_363491

open SimpleGraph

variable {V : Type*}

/-- Reversal of darts, as a permutation of the darts of `G`. -/
def dartRev (G : SimpleGraph V) : Equiv.Perm G.Dart :=
  Function.Involutive.toPerm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_involutive

/-- A rotation system of `G`: a permutation of the darts preserving the tail vertex and
acting as a single cycle on the darts leaving each vertex. -/
structure RotationSystem (G : SimpleGraph V) where
  /-- the rotation permutation of the darts -/
  rot : Equiv.Perm G.Dart
  /-- the rotation preserves the tail vertex of each dart -/
  fst_rot : ∀ d : G.Dart, (rot d).fst = d.fst
  /-- at each vertex the rotation is a single cyclic permutation of the outgoing darts -/
  isCycleOn : ∀ v : V, rot.IsCycleOn {d : G.Dart | d.fst = v}

/-- The face permutation `rot ∘ rev` of a rotation system. -/
def RotationSystem.facePerm {G : SimpleGraph V} (ρ : RotationSystem G) :
    Equiv.Perm G.Dart :=
  ρ.rot * dartRev G

/-- Number of faces of the embedding determined by a rotation system: the number of orbits
of the face permutation, plus one face for each isolated vertex. -/
noncomputable def RotationSystem.numFaces {G : SimpleGraph V} (ρ : RotationSystem G) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid ρ.facePerm)) +
    Nat.card {v : V // ∀ w : V, ¬ G.Adj v w}

/-- The (minimum orientable) genus of a finite simple graph: the least `g` such that some
rotation system satisfies Euler's relation `V + F + 2 g = 2 c + E`, where `c` is the number
of connected components. -/
noncomputable def genus (G : SimpleGraph V) : ℕ :=
  sInf {g : ℕ | ∃ ρ : RotationSystem G,
    Nat.card V + ρ.numFaces + 2 * g = 2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet}

/-- Is the genus of the complement of a graph `G` on `n` vertices determined by `n` and the
genus of `G` (as in the guess `genus Gᶜ = genus K_n - genus G`)? -/
theorem main : ∃ f : ℕ → ℕ → ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    genus Gᶜ = f n (genus G) := by
  sorry

end OMA.S_mo_363491
