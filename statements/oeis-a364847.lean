import Mathlib

/-!
# A364847: conjugacy classes of SL(2, Z_n) under GL(2, Z_n), conjectured divisor-sum formula

Source: https://oeis.org/A364847

Credit: @max-otc

Claim: for all n ≥ 1, a(n) = Sum_{d|n} d * A060594(n/d), where a(n) is the number of
orbits of SL(2, Z/n) under conjugation by GL(2, Z/n), and A060594(m) is the number of
solutions of x^2 = 1 in Z/m.
Conventions: offset 1; orbits are counted as the set of distinct conjugation-orbit sets
inside the set of matrices of determinant 1 over ZMod n.
-/

namespace OMA.S_oeis_a364847

/-- The conjugation orbit of a matrix `A` under `GL(2, ZMod n)`, intersected with det = 1
(conjugation preserves det, so this is just the orbit). -/
def orbitOf (n : ℕ) (A : Matrix (Fin 2) (Fin 2) (ZMod n)) :
    Set (Matrix (Fin 2) (Fin 2) (ZMod n)) :=
  {B | ∃ P : Matrix.GeneralLinearGroup (Fin 2) (ZMod n),
    B = ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) * A *
      (P : Matrix (Fin 2) (Fin 2) (ZMod n))}

/-- A364847: number of conjugacy classes of SL(2, Z_n) up to conjugacy in GL(2, Z_n). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Set (Matrix (Fin 2) (Fin 2) (ZMod n)) |
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod n), A.det = 1 ∧ S = orbitOf n A}

/-- A060594: number of square roots of unity modulo n. -/
noncomputable def s (n : ℕ) : ℕ := Set.ncard {x : ZMod n | x ^ 2 = 1}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = ∑ d ∈ n.divisors, d * s (n / d) := by
  sorry

end OMA.S_oeis_a364847
