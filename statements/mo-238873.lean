import Mathlib

/-!
# Hermitian squares in the group algebra of a free abelian group

Source: https://mathoverflow.net/questions/238873
Credit: @t1c1

Let A be a real symmetric n x n matrix and G the free abelian group on a_1, ..., a_n, with the
involution (sum c_g g)^* = sum c_g g⁻¹ on the real group algebra. The asker asks whether
sum_{i,j} A_ij a_i^* a_j being a sum of hermitian squares h_1^* h_1 + ... + h_N^* h_N forces
A = B^T B + D with B real n x n and D diagonal of trace zero. `main` states that implication.
G is `Multiplicative (Fin n → ℤ)`, a_i is the i-th basis vector, RG is `MonoidAlgebra ℝ G`.
-/

namespace OMA.S_mo_238873

open Matrix

/-- The free abelian group on `n` generators, written multiplicatively (a copy of `ℤ^n`). -/
abbrev FreeAb (n : ℕ) := Multiplicative (Fin n → ℤ)

/-- The generator `a_i` of the free abelian group, as an element of the real group algebra. -/
noncomputable def gen {n : ℕ} (i : Fin n) : MonoidAlgebra ℝ (FreeAb n) :=
  MonoidAlgebra.of ℝ (FreeAb n) (Multiplicative.ofAdd (Pi.single i 1))

/-- The involution of the real group algebra: `(∑ c_g g)^* = ∑ c_g g⁻¹`. -/
noncomputable def invol {n : ℕ} (f : MonoidAlgebra ℝ (FreeAb n)) :
    MonoidAlgebra ℝ (FreeAb n) :=
  MonoidAlgebra.mapDomain (fun g => g⁻¹) f

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    (∃ (N : ℕ) (h : Fin N → MonoidAlgebra ℝ (FreeAb n)),
      ∑ i, ∑ j, A i j • (invol (gen i) * gen j) = ∑ k, invol (h k) * h k) →
    ∃ B D : Matrix (Fin n) (Fin n) ℝ, D.IsDiag ∧ D.trace = 0 ∧ A = Bᵀ * B + D := by
  sorry

end OMA.S_mo_238873
