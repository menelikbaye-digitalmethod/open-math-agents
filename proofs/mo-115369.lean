import OMAStatements.S_mo_115369

/-!
The matrix-unit commutators also hold for a scalar diagonal matrix of products.
In characteristic two, the squares of `X = e₀₁ + e₁₃` and `Y = e₀₂ + e₂₃`
both equal `e₀₃`, whereas their mixed products vanish. Thus the diagonal
correction leaves the nonzero term `(e₀₃ + 1)e₀₃ = e₀₃`.
The second matrix factor makes every mixed commutator of the two families nonzero
without changing any product in the corrected determinant.
-/

namespace CapelliCounterexample

open OMA.S_mo_115369

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)
private abbrev R := M 4 × M 3

private def e {n : ℕ} (i j : Fin n) : M n :=
  fun r c => if r = i ∧ c = j then 1 else 0

private def x : M 4 := e 0 1 + e 1 3
private def y : M 4 := e 0 2 + e 2 3
private def a (i : Fin 2) : R := (if i = 0 then x else y, e 0 1)
private def b (j : Fin 2) : R := (if j = 0 then x else y, e 2 0)

private theorem aa : ∀ i k : Fin 2, a i * a k = a k * a i := by decide
private theorem bb : ∀ j l : Fin 2, b j * b l = b l * b j := by decide
private theorem matrixUnits : ∀ i j k l : Fin 2,
    (a i * b j) * (a k * b l) - (a k * b l) * (a i * b j) =
      (if j = k then a i * b l else 0) - (if l = i then a k * b j else 0) := by decide

private theorem mixedComm : ∀ i j : Fin 2, a i * b j ≠ b j * a i := by decide

private def corrected (i j : Fin 2) : R :=
  a i * b j + if i = j then (((2 - 1 - i.val : ℕ)) : R) else 0

private theorem correctedNotZero : coldet corrected ≠ 0 := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hU : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({τ} : Finset _) := by decide
  have hr : List.finRange 2 = [0, 1] := by decide
  have ht : τ.sign = -1 := Equiv.Perm.sign_swap (by decide)
  unfold coldet
  rw [hU, Finset.sum_insert hne, Finset.sum_singleton, hr, ht, Equiv.Perm.sign_one]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.Perm.one_apply, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul]
  rw [show τ 0 = 1 by decide, show τ 1 = 0 by decide, ← sub_eq_add_neg]
  decide

end CapelliCounterexample

open CapelliCounterexample in
/-- The two families satisfy the proposed commutator relations with `n = 2`, but the
column determinant after correcting the diagonal is nonzero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115369.main) := by
  intro h
  exact correctedNotZero (h 2 (by decide) R a b aa bb matrixUnits)
