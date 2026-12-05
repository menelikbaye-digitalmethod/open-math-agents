import Mathlib

/-!
# A sum of Ramanujan sums

Source: https://mathoverflow.net/questions/253624 (tomos).
Credit: @MattGaiser

The source asks whether the sum depends only on the gcd of the positive modulus q
and the determinant of the integer matrix A. We state that yes/no claim uniformly over all positive moduli and square matrix sizes.
The Ramanujan sum is expressed by its standard divisor formula
c_q(n) = sum_{d | gcd(q,n)} d * mu(q/d). Vectors indexed by Fin q represent the
source range 1,...,q by adding one. Divisibility expresses congruence to zero.
-/

namespace OMA.S_mo_253624

noncomputable def ramanujan (q : ℕ) (n : ℤ) : ℤ :=
  ∑ d ∈ (Nat.gcd q n.natAbs).divisors,
    (d : ℤ) * ArithmeticFunction.moebius (q / d)

noncomputable def weightedSum (r q : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) : ℤ :=
  ∑ x : Fin r → Fin q,
    if ∀ i, (q : ℤ) ∣ ∑ j, A i j * ((x j).val + 1 : ℤ) then
      ∏ j, ramanujan q ((x j).val + 1 : ℤ)
    else 0

theorem main :
    ∀ (r q q' : ℕ), 0 < q → 0 < q' → ∀ A B : Matrix (Fin r) (Fin r) ℤ,
      Nat.gcd q A.det.natAbs = Nat.gcd q' B.det.natAbs →
      weightedSum r q A = weightedSum r q' B := by
  sorry

end OMA.S_mo_253624
