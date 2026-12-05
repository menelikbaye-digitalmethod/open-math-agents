import Mathlib

/-!
# Surjectivity of a bilinear map A^m × A^n → A over a polynomial ring

Source: https://mathoverflow.net/questions/481863

Credit: @max-otc

Claim (as asked): for a field k and A = k[x_1,...,x_d], if the entries of an m×n matrix M over A
generate the unit ideal, then there exist a ∈ A^m and b ∈ A^n with a M b = 1.
Stated for all fields k (in Type), all d, m, n.
The product a M b is written as dotProduct a (M.mulVec b).
-/

namespace OMA.S_mo_481863

theorem main : ∀ (k : Type) [Field k] (d m n : ℕ)
    (M : Matrix (Fin m) (Fin n) (MvPolynomial (Fin d) k)),
    Ideal.span (Set.range (fun p : Fin m × Fin n => M p.1 p.2)) = ⊤ →
    ∃ (a : Fin m → MvPolynomial (Fin d) k) (b : Fin n → MvPolynomial (Fin d) k),
      dotProduct a (M.mulVec b) = 1 := by
  sorry

end OMA.S_mo_481863
