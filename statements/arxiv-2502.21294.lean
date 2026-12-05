import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2502_21294

universe u

abbrev Faces {n : ℕ} (G : SimpleGraph (Fin n)) (size : ℕ) :=
  {s : Finset (Fin n) // s.card = size ∧ G.IsClique (s : Set (Fin n))}

noncomputable def boundaryMatrix (K : Type u) [Field K] {n : ℕ}
    (G : SimpleGraph (Fin n)) (size : ℕ) : Matrix (Faces G size) (Faces G (size + 1)) K := by
  classical
  exact fun a b =>
    if a.val ⊆ b.val then
      ∑ v ∈ b.val.filter (fun v => v ∉ a.val),
        (-1 : K) ^ (b.val.filter (fun w => w < v)).card
    else 0

noncomputable def reducedBetti (K : Type u) [Field K] {n : ℕ}
    (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  letI := Fintype.ofFinite (Faces G k)
  letI := Fintype.ofFinite (Faces G (k + 1))
  letI := Fintype.ofFinite (Faces G (k + 1 + 1))
  exact Nat.card (Faces G (k + 1)) -
    (boundaryMatrix K G k).rank - (boundaryMatrix K G (k + 1)).rank

/-- Theorem 10 gives the sharp upper bound for flag Betti numbers. -/
theorem main :
    ∀ (K : Type u) [Field K] (n : ℕ), 0 < n →
      ∀ (G : SimpleGraph (Fin n)) (k : ℕ),
        let classes := k + 1
        let largeClasses := n % classes
        reducedBetti K G k ≤
          ((n + k) / classes - 1) ^ largeClasses *
          (n / classes - 1) ^ (classes - largeClasses) := by
  sorry

end OMA.S_arxiv_2502_21294
