import Mathlib
/-! # Solving solutions to systems of polynomial equations over ℤ
https://mathoverflow.net/questions/311947

Output-size obstruction to explicitly listing all bounded solutions. Three independent quadrics in three variables already require linearly many output tuples in q.
-/
namespace OMA.S_mo_311947
open MvPolynomial
noncomputable def F (N : ℕ) (i : Fin 3) : MvPolynomial (Fin 3) ℤ := X i * (C (N : ℤ) * (X 1 - X 0))
def point (k : ℕ) (i : Fin 3) : ℤ := if i = 2 then k+1 else 1
noncomputable def height (p : MvPolynomial (Fin 3) ℤ) := p.support.sup (fun m => (p.coeff m).natAbs)
theorem main : ∀ N : ℕ, 0 < N → (∀ i, (F N i).IsHomogeneous 2) ∧ LinearIndependent ℤ (F N) ∧ (Finset.univ.sup (fun i => height (F N i)) = N) ∧ Function.Injective point ∧ ∀ k < N, point k 0 = 1 ∧ (∀ i, point k i ≠ 0 ∧ (point k i).natAbs < Nat.choose (2+2) 2 * N) ∧ ∀ i, eval (point k) (F N i) = 0 := by sorry
end OMA.S_mo_311947
