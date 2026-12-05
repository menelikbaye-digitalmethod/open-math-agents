import Mathlib

/-!
# Completely regular codes of strength one in the Johnson graph

Source: https://arxiv.org/html/2210.11184v2 (Theorem 8(3) and Section 5)
Credit: @leyanpan

The remaining existence case asks for a code in J(n,4) of strength exactly one,
covering radius two, and quotient spectrum θ₀(n,4), θ₂(n,4), θ₃(n,4).
-/

namespace OMA.S_arxiv_2210_11184

/-- The vertices of the Johnson graph J(n,4). -/
def Vertex (n : ℕ) := {x : Finset (Fin n) // x.card = 4}

noncomputable instance (n : ℕ) : Fintype (Vertex n) := by
  classical
  unfold Vertex
  infer_instance

/-- The graph distance in J(n,4). -/
def johnsonDist {n : ℕ} (x y : Vertex n) : ℕ :=
  4 - (x.val ∩ y.val).card

/-- All t-subsets of the ground set are contained in the same number of codewords. -/
noncomputable def IsDesign {n : ℕ} (C : Finset (Vertex n)) (t : ℕ) : Prop := by
  classical
  exact ∃ count : ℕ, ∀ S : Finset (Fin n), S.card = t →
    (C.filter fun x => S ⊆ x.val).card = count

/-- A surjective distance partition into three layers, indexed by distance from the code. -/
def IsDistancePartition {n : ℕ} (C : Finset (Vertex n))
    (layer : Vertex n → Fin 3) : Prop :=
  Function.Surjective layer ∧
    ∀ x, (∃ y ∈ C, johnsonDist x y = (layer x).val) ∧
      ∀ y ∈ C, (layer x).val ≤ johnsonDist x y

/-- Each vertex in layer i has M i j neighbors in layer j. -/
noncomputable def HasQuotient {n : ℕ} (layer : Vertex n → Fin 3)
    (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop := by
  classical
  exact ∀ (x : Vertex n) (j : Fin 3),
    M (layer x) j =
      ((Finset.univ.filter fun y => johnsonDist x y = 1 ∧ layer y = j).card : ℤ)

/-- The r-th eigenvalue of J(n,4), with indices in descending order for n ≥ 8. -/
def theta (n r : ℕ) : ℤ :=
  ((n : ℤ) - 4 - r) * (4 - (r : ℤ)) - r

theorem main :
    ∃ (n : ℕ) (C : Finset (Vertex n)) (layer : Vertex n → Fin 3)
      (M : Matrix (Fin 3) (Fin 3) ℤ),
      8 ≤ n ∧ IsDesign C 1 ∧ ¬ IsDesign C 2 ∧
        IsDistancePartition C layer ∧ HasQuotient layer M ∧
        M.charpoly =
          (Polynomial.X - Polynomial.C (theta n 0)) *
          (Polynomial.X - Polynomial.C (theta n 2)) *
          (Polynomial.X - Polynomial.C (theta n 3)) := by
  sorry

end OMA.S_arxiv_2210_11184
