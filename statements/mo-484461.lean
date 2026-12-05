import Mathlib

/-!
# Coxeter polynomial of bouncing Dyck paths

Source: https://mathoverflow.net/questions/484461 (AlgebraicPhantom).
The recurrence is due to Gjergji Zaimi, https://mathoverflow.net/a/311511.
The Cartan and Coxeter conventions are those of https://mathoverflow.net/q/303487.
Formalization credit: @by14.
-/

namespace OMA.S_mo_484461

/-- A positive block length a contributes the entries a+1, a, ..., 2.
The path has one terminal entry 1 after all the blocks. -/
def series (blocks : List ℕ) : List ℕ :=
  blocks.flatMap (fun a => (List.range a).reverse.map (fun i => i + 2)) ++ [1]

/-- The ones in row i start at the diagonal and occupy cᵢ consecutive columns. -/
def cartan (c : List ℕ) : Matrix (Fin c.length) (Fin c.length) ℤ :=
  fun i j => if i.val ≤ j.val ∧ j.val < i.val + c.get i then 1 else 0

noncomputable def coxeter (c : List ℕ) : Matrix (Fin c.length) (Fin c.length) ℤ :=
  -((cartan c)⁻¹ * (cartan c).transpose)

/-- Deleting the first series entry defines the smaller path.
For the singleton path the smaller matrix has size zero. -/
theorem main : ∀ blocks : List ℕ, (∀ a ∈ blocks, 0 < a) →
    (coxeter (series blocks)).charpoly =
      1 + Polynomial.X * (coxeter (series blocks).tail).charpoly := by
  sorry

end OMA.S_mo_484461
