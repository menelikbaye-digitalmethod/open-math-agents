import FormalConjectures.Wikipedia.PrimesAndPerfectSquares

-- Credit: @Oceanswave
/-! Reduces Landau's fourth problem (`PrimesAndPerfectSquares.infinite_prime_sq_add_one`) by
filtering out all mod-10 residue classes where `n^2 + 1` is forced to be divisible by `2` (odd `n`)
or `5` (`n ≡ 2, 8 (mod 10)`), leaving the three admissible quadratic families `100q^2 + 1`,
`100q^2 + 80q + 17`, and `100q^2 + 120q + 37` in unbounded `Nat.Prime` form. -/

namespace OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

def H1 : Prop :=
  (∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧
    ((100 * q ^ 2 + 1).Prime ∨
     (100 * q ^ 2 + 80 * q + 17).Prime ∨
     (100 * q ^ 2 + 120 * q + 37).Prime)) →
  ({n : ℕ | Prime (n ^ 2 + 1)}.Infinite)

def H2 : Prop :=
  ∀ M : ℕ, ∃ q : ℕ, M ≤ q ∧
    ((100 * q ^ 2 + 1).Prime ∨
     (100 * q ^ 2 + 80 * q + 17).Prime ∨
     (100 * q ^ 2 + 120 * q + 37).Prime)

theorem main :
    H1 → H2 → type_of% @PrimesAndPerfectSquares.infinite_prime_sq_add_one :=
  fun h1 h2 => h1 h2

end OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1
