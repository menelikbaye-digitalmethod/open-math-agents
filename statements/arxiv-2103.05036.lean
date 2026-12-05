import Mathlib

/-!
# Expected number of faces of random 2-cell embeddings is O(n)

Source: https://arxiv.org/abs/2103.05036
Credit: @max-otc

Claim: there is a constant C such that for every connected simple graph G on n vertices, the expected number of faces of a uniformly random rotation system (a random cyclic order of the neighbours at each vertex) is at most C * n.
Conventions: vertices are Fin n. A rotation at v is a permutation of Fin n that is a single cycle with support equal to the neighbours of v, or the identity when deg v ≤ 1.
Faces are the orbits of the dart map (u,v) ↦ (v, ρ_v u). Each orbit is counted once, at its element minimising u*n+v.
Connectedness is assumed because 2-cell embeddings need it.
-/

namespace OMA.S_arxiv_2103_05036

open Classical

/-- A rotation system on G: at each vertex a cyclic permutation of its neighbours
(identity if the degree is at most 1). -/
def IsRotation {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ v, (ρ v = 1 ∧ (Finset.univ.filter (fun w => G.Adj v w)).card ≤ 1) ∨
    ((ρ v).IsCycle ∧ (ρ v).support = Finset.univ.filter (fun w => G.Adj v w))

/-- The dart map (u,v) ↦ (v, ρ_v u). -/
def dartMap {n : ℕ} (ρ : Fin n → Equiv.Perm (Fin n)) (d : Fin n × Fin n) : Fin n × Fin n :=
  (d.2, ρ d.2 d.1)

/-- Number of faces: darts that are the minimum (by u*n+v) of their orbit. -/
noncomputable def faces {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun d : Fin n × Fin n =>
    G.Adj d.1 d.2 ∧ ∀ k : ℕ,
      d.1.val * n + d.2.val ≤
        ((dartMap ρ)^[k] d).1.val * n + ((dartMap ρ)^[k] d).2.val)).card

/-- Expected number of faces over uniformly random rotation systems. -/
noncomputable def expFaces {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (∑ ρ ∈ Finset.univ.filter (fun ρ : Fin n → Equiv.Perm (Fin n) => IsRotation G ρ),
      (faces G ρ : ℝ)) /
    ((Finset.univ.filter (fun ρ : Fin n → Equiv.Perm (Fin n) => IsRotation G ρ)).card : ℝ)

theorem main : ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    expFaces G ≤ C * n := by
  sorry

end OMA.S_arxiv_2103_05036
