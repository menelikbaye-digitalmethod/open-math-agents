import Mathlib

/-!
# Ample divisor of degree two on the blow-up of the plane at nine points

Source: https://mathoverflow.net/questions/426388
Credit: @t1c1

Let S be the blow-up of the projective plane at nine points in general position. The asker asks
whether S has an ample divisor L with L^2 = 2, testing L = a h - (b_1 e_1 + ... + b_9 e_9) by
L^2 = 2 and L.E > 0 for every (-1)-curve E. `main` states that such a class exists. A class is
the pair (a, b) with a an integer and b : Fin 9 → ℤ, and the intersection form is
a a' - sum b_i b'_i. Since K = -3 h + e_1 + ... + e_9, every (-1)-curve E = (a', b') has
E.E = -1 and E.K = -1, that is 3 a' - sum b'_i = 1, and every class with these two numbers is
effective on S by Riemann-Roch, so an ample L of degree two would satisfy `main`.
-/

namespace OMA.S_mo_426388

/-- The intersection number of the classes `a h - sum b_i e_i` and `a' h - sum b'_i e_i`. -/
def inter (a : ℤ) (b : Fin 9 → ℤ) (a' : ℤ) (b' : Fin 9 → ℤ) : ℤ :=
  a * a' - ∑ i, b i * b' i

theorem main : ∃ (a : ℤ) (b : Fin 9 → ℤ), inter a b a b = 2 ∧
    ∀ (a' : ℤ) (b' : Fin 9 → ℤ), inter a' b' a' b' = -1 → 3 * a' - ∑ i, b' i = 1 →
      0 < inter a b a' b' := by
  sorry

end OMA.S_mo_426388
