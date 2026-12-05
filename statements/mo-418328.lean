import Mathlib

/-!
# Lindström–Gessel–Viennot by exterior powers

Source: https://mathoverflow.net/questions/418328/lindstr%C3%B6m-gessel-viennot-from-properties-of-the-altk-functor
Credit: @romechenko

Number the vertices in topological order. Factor the path matrix into
one row update per vertex, in increasing order. Applying the exterior
power to these factors gives the product whose entries enumerate the
vertex-disjoint path families in the question. Zero entries of the
adjacency matrix represent missing edges, and contribute zero weight.
-/

namespace OMA.S_mo_418328

open scoped BigOperators

abbrev KSubset (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

noncomputable def compound {R : Type*} [CommRing R] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Matrix (KSubset n k) (KSubset n k) R :=
  Matrix.of fun s t =>
    (M.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

def rowFactor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.of (fun u v => if u = i then A u v else 0)

/-- In a topological order a path is determined by its vertex set.
Its edges join consecutive vertices in that set. -/
noncomputable def pathWeight {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) : R := by
  classical
  exact ∏ e ∈ (s ×ˢ s).filter (fun e =>
    e.1 < e.2 ∧ ¬ ∃ v ∈ s, e.1 < v ∧ v < e.2), A e.1 e.2

noncomputable def disjointPathSum {R : Type*} [CommRing R] {n k : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (s t : KSubset n k) : R := by
  classical
  exact ∑ σ : Equiv.Perm (Fin k), ((σ.sign : ℤ) : R) *
    ∑ P : Fin k → Finset (Fin n),
      if (∀ i, IsLeast (↑(P i) : Set (Fin n)) (s.1.orderEmbOfFin s.2 i) ∧
          IsGreatest (↑(P i) : Set (Fin n)) (t.1.orderEmbOfFin t.2 (σ i))) ∧
          (∀ i j, i ≠ j → Disjoint (P i) (P j)) then
        ∏ i, pathWeight A (P i)
      else 0

theorem main :
    ∀ (R : Type) [CommRing R] (n k : ℕ) (A : Matrix (Fin n) (Fin n) R),
      (∀ i j, j ≤ i → A i j = 0) →
      let factors := (List.ofFn (fun i => compound (k := k) (rowFactor A i))).prod
      compound (k := k) ((1 - A)⁻¹) = factors ∧
        ∀ s t, factors s t = disjointPathSum A s t := by
  sorry

end OMA.S_mo_418328
