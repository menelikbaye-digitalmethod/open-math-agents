import Mathlib
/-!
# A Cauchy condition forcing Macdonald's kernel and a homogeneous deformation
Source: https://mathoverflow.net/questions/383355
Credit: @RGerhardt-Pressmind.

For 0<q,t<1, (1-tz)C(qz)=(1-z)C(z), C(0)=1, forces the indicated
series coefficient by coefficient. Its logarithm gives the usual Macdonald
power-sum weights. Without the difference equation, change only homogeneous
degree two, replacing q by Q=q(1+t)/(1+q). For p_(1,1),p_(2) diagonal
with norms squared 2g1²,2g2, the monomial m_(1,1)=(p_(1,1)-p_(2))/2.
Orthogonalising p_(2) against it gives exactly the coefficient below.
Thus there is a second unitriangular orthogonal basis which retains both
specializations q=t and q=0. Other homogeneous degrees keep their usual form.
-/
namespace OMA.S_mo_383355
open Finset
noncomputable def coeff (q t : ℝ) (n : ℕ) :=
  ∏ i ∈ range n, (1-t*q^i)/(1-q^(i+1))
noncomputable def g (q t : ℝ) (r : ℕ) := (1-q^r)/(1-t^r)
noncomputable def mix (q t : ℝ) := (1-t)*(1+q)/(1-q*t)
noncomputable def twist (q t : ℝ) := q*(1+t)/(1+q)
theorem main : ∀ q t : ℝ, 0 < q → q < 1 → 0 < t → t < 1 →
    (∀ a : ℕ → ℝ, a 0 = 1 →
      (∀ n, (1-q^(n+1))*a (n+1) = (1-t*q^n)*a n) → a = coeff q t) ∧
    2*g q t 2/((g q t 1)^2+g q t 2) = mix q t ∧
    0 < twist q t ∧ twist q t < 1 ∧ twist q q = q ∧ twist 0 t = 0 ∧
    (mix (twist q t) t = mix q t ↔ q=t) := by
  sorry
end OMA.S_mo_383355
