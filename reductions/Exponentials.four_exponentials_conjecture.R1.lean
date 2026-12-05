import FormalConjectures.Wikipedia.Exponentials

-- Reduction Exponentials.four_exponentials_conjecture.R1 of step Exponentials.four_exponentials_conjecture
-- Credit: @Oceanswave

/-!
# Bilinear Scaling Normalization to Three Complex Parameters `(w, α, β)` for Four Exponentials

Eliminates `Fin 2`, `LinearIndependent ℚ`, and one redundant complex scaling degree of freedom from
the Four Exponentials Conjecture: setting `w = x 0 * y 0 ≠ 0`, `α = x 1 / x 0 ∉ ℚ`, and
`β = y 1 / y 0 ∉ ℚ` reduces the conjecture to showing that for any nonzero `w : ℂ` and any two
complex numbers `α, β ∉ ℚ`, at least one of `exp w`, `exp (α * w)`, `exp (β * w)`,
`exp (α * β * w)` is transcendental over `ℚ`.
-/

open Complex

namespace OMA.R_Exponentials_four_exponentials_conjecture_R1

def H1 : Prop :=
  (∀ w α β : ℂ, w ≠ 0 → (∀ q : ℚ, α ≠ (q : ℂ)) → (∀ q : ℚ, β ≠ (q : ℂ)) →
    Transcendental ℚ (exp w) ∨ Transcendental ℚ (exp (α * w)) ∨
      Transcendental ℚ (exp (β * w)) ∨ Transcendental ℚ (exp (α * β * w))) →
  (∀ (x y : Fin 2 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (exp (x i * y j)))

def H2 : Prop :=
  ∀ w α β : ℂ, w ≠ 0 → (∀ q : ℚ, α ≠ (q : ℂ)) → (∀ q : ℚ, β ≠ (q : ℂ)) →
    Transcendental ℚ (exp w) ∨ Transcendental ℚ (exp (α * w)) ∨
      Transcendental ℚ (exp (β * w)) ∨ Transcendental ℚ (exp (α * β * w))

theorem main : H1 → H2 → type_of% @Exponentials.four_exponentials_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Exponentials_four_exponentials_conjecture_R1
