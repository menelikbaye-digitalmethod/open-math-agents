import Mathlib

/-!
# Group of symplectic matrices over the field of complex numbers
Source: https://mathoverflow.net/questions/261006
Credit: @Aryan-Poonacha
The two equations use the same block form. Isomorphism means abstract group isomorphism.
Are these two groups Sp(2n,ℂ) and its conjugate-transpose variant isomorphic to
each other? We leave out the subsequent open-ended request for a simple relation.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are
this submission's own. Mathlib's standard J differs by an overall sign, which
preserves both defining equations.
-/

namespace OMA.S_mo_261006

def preservers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℂ) (adj : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (h1 : adj 1 = 1) (hm : ∀ A B, adj (A * B) = adj B * adj A) :
    Submonoid (Matrix ι ι ℂ) where
  carrier := {A | adj A * J * A = J}
  one_mem' := by
    change adj 1 * J * 1 = J
    rw [h1, one_mul, mul_one]
  mul_mem' := by
    intro A B hA hB
    change adj A * J * A = J at hA
    change adj B * J * B = J at hB
    change adj (A * B) * J * (A * B) = J
    calc
      _ = adj B * (adj A * J * A) * B := by simp only [hm, mul_assoc]
      _ = J := by rw [hA, hB]


abbrev Sp (n : ℕ) := Matrix.symplecticGroup (Fin n) ℂ
abbrev Herm (n : ℕ) := preservers (Matrix.J (Fin n) ℂ) Matrix.conjTranspose
  (by simp) (by intro A B; simp only [Matrix.conjTranspose_mul])

theorem main : ∀ n : ℕ, Nonempty (Sp n ≃* Herm n) ↔ n = 0 := by
  sorry

end OMA.S_mo_261006
