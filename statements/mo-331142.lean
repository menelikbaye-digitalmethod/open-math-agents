import Mathlib

/-!
# A solvable group in the intersection closure of reductive groups

MathOverflow 331142 asks, in part, whether any solvable groups belong to the
smallest class of linear algebraic groups containing the reductive groups and
closed under intersection in a common ambient group from the class.
https://mathoverflow.net/questions/331142

Over an algebraically closed field, the additive group is the intersection
inside SL₃ of two closed copies of SL₂. The first copy acts on the first and
third coordinate and fixes the second. The other is conjugate to it by an
upper unitriangular matrix. The maps below give the polynomial coordinates
of both the SL₂ embedding and the additive root subgroup.
-/

namespace OMA.S_mo_331142

open Matrix
open scoped MatrixGroups

def block {k : Type*} [Field k] (A : SL(2, k)) : SL(3, k) :=
  ⟨!![A 0 0, 0, A 0 1; 0, 1, 0; A 1 0, 0, A 1 1], by
    have h : (A : Matrix (Fin 2) (Fin 2) k).det = 1 := A.prop
    rw [Matrix.det_fin_two] at h
    simpa [Matrix.det_fin_three] using h⟩

def upper (k : Type*) [Field k] : SL(3, k) :=
  ⟨!![1, 1, 0; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def root {k : Type*} [Field k] (x : k) : SL(3, k) :=
  ⟨!![1, 0, x; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k],
      ∃ (i : SL(2, k) →* SL(3, k)) (u : Multiplicative k →* SL(3, k)),
        (∀ A, i A = block A) ∧
        (∀ x : k, u (Multiplicative.ofAdd x) = root x) ∧
        Function.Injective i ∧ Function.Injective u ∧
        ∀ M : SL(3, k),
          ((∃ A, i A = M) ∧ (∃ B, upper k * i B * (upper k)⁻¹ = M)) ↔
            ∃ x, u x = M := by
  sorry

end OMA.S_mo_331142
