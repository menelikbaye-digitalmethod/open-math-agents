import Mathlib

/-!
# No common roots of a complex polynomial and its derivative (Q1)

Source: https://mathoverflow.net/questions/362060

Thomas Kojar asks for a necessary and sufficient condition for each root of
$w^{n-m}\prod_i(w-v_i)-z^n$ to have nonzero derivative, at a nonzero contour
point $z$.

Formalization notes:
* The indices `Fin m` enumerate the source parameters, with repetitions and
  zero values allowed. The assumptions are exactly `0 < m` and `m < n`.
* Write $A(X)=\prod_i(X-v_i)$ and $P(X)=X^{n-m}A(X)$. The polynomial
  `criticalPart` is the factor of $P'$ after removing $X^{n-m-1}$.
* The criterion is to evaluate a single monic polynomial of degree $m$ at
  $z^n$. Its factors are $T-P(w)$ for each root $w$ of `criticalPart`,
  counted with multiplicity.
* The equivalence is pointwise for each nonzero $z$, so it applies to all
  points of any contour around zero that avoids zero.
-/

open Polynomial

namespace OMA.S_mo_362060

noncomputable def factors (m : ℕ) (v : Fin m → ℂ) : Polynomial ℂ :=
  ∏ i, (X - C (v i))

noncomputable def basePoly (n m : ℕ) (v : Fin m → ℂ) : Polynomial ℂ :=
  X ^ (n - m) * factors m v

noncomputable def shiftedPoly (n m : ℕ) (v : Fin m → ℂ) (z : ℂ) : Polynomial ℂ :=
  basePoly n m v - C (z ^ n)

noncomputable def criticalPart (n m : ℕ) (v : Fin m → ℂ) : Polynomial ℂ :=
  C ((n - m : ℕ) : ℂ) * factors m v + X * (factors m v).derivative

noncomputable def criticalValues (n m : ℕ) (v : Fin m → ℂ) : Polynomial ℂ :=
  ((criticalPart n m v).roots.map fun w => X - C ((basePoly n m v).eval w)).prod

theorem main :
    ∀ (n m : ℕ) (v : Fin m → ℂ), 0 < m → m < n →
      (criticalValues n m v).Monic ∧ (criticalValues n m v).natDegree = m ∧
        ∀ z : ℂ, z ≠ 0 →
          ((∀ w : ℂ, (shiftedPoly n m v z).IsRoot w →
            ¬ (shiftedPoly n m v z).derivative.IsRoot w) ↔
            (criticalValues n m v).eval (z ^ n) ≠ 0) := by
  sorry

end OMA.S_mo_362060
