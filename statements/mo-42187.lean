import Mathlib

/-!
# Minimum spanning-tree 3-connected graphs are planar

Source: https://mathoverflow.net/questions/42187
Credit: @max-otc

Claim (direction expected by the asker): for every n, any 3-connected graph on n vertices
that has the minimum number of spanning trees among all 3-connected graphs on n vertices is planar.
Conventions: vertex set is Fin n. 3-connected means at least 4 vertices and removing any
at most 2 vertices leaves a connected graph. Planarity is expressed through Wagner's theorem:
no K5 minor and no K3,3 minor (minor given by connected disjoint branch sets).
Not stated here: nothing; the claim is the single precise question.
-/

namespace OMA.S_mo_42187

/-- 3-connected: at least 4 vertices, and deleting any set of at most 2 vertices leaves a connected graph. -/
def IsThreeConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ∀ S : Finset (Fin n), S.card ≤ 2 → (G.induce ((S : Set (Fin n))ᶜ)).Connected

/-- Number of spanning trees of G: spanning subgraphs of G that are trees. -/
noncomputable def spanTreeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Set.ncard {H : SimpleGraph (Fin n) | H ≤ G ∧ H.IsTree}

/-- The complete bipartite graph K3,3 on Fin 6, with parts {0,1,2} and {3,4,5}. -/
def K33 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun a b => a.val < 3 ∧ 3 ≤ b.val)

/-- H is a minor of G: disjoint nonempty connected branch sets, with adjacent vertices of H joined by an edge. -/
def HasMinor {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W → Set V, (∀ w, (f w).Nonempty ∧ (G.induce (f w)).Connected) ∧
    (∀ w w', w ≠ w' → Disjoint (f w) (f w')) ∧
    ∀ w w', H.Adj w w' → ∃ a ∈ f w, ∃ b ∈ f w', G.Adj a b

/-- Planarity via Wagner's theorem: no K5 minor and no K3,3 minor. -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ HasMinor G (⊤ : SimpleGraph (Fin 5)) ∧
  ¬ HasMinor G K33

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsThreeConnected G →
    (∀ H : SimpleGraph (Fin n), IsThreeConnected H → spanTreeCount G ≤ spanTreeCount H) →
    IsPlanar G := by
  sorry

end OMA.S_mo_42187
