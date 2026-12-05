import OMAStatements.S_mo_352017

/-!
In the basis 1, x, x² of ℤ[x]/(x³ − x − 1), products with total exponent
below three remain monomials. The other two products are x³ = 1 + x and
x⁴ = x + x². Negation on the basis indices modulo three exchanges x and x².

The coefficient of x in x² is zero, while the coefficient of x² in x⁴ is
one. The proposed identity therefore fails at the triple (x, x, x).
-/

private def coeff (i j k : Fin 3) : ℕ :=
  match i.val + j.val with
  | 3 => if k = 2 then 0 else 1
  | 4 => if k = 0 then 0 else 1
  | d => if k.val = d then 1 else 0

open OMA.S_mo_352017 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352017.main) := by
  intro h
  have concrete := h 2 coeff Neg.neg
  revert concrete
  unfold Neutral Assoc OMA.S_mo_352017.Invertible
  decide
