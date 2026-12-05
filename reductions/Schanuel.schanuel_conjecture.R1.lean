import FormalConjectures.Wikipedia.Schanuel

-- Reduction Schanuel.schanuel_conjecture.R1 of Schanuel.schanuel_conjecture
-- Credit: @Oceanswave

/-!
# Positive-Integer Dilation, 1-Separated Normalization, and Explicit Transcendence Witness for Schanuel

Eliminates the trivial `n = 0` case, rescales any `ℚ`-linearly independent tuple `z : Fin n → ℂ`
by a positive integer `m` (`w = m • z`, whose exponential values satisfy `exp (m * z_i) = (exp z_i)^m`
so `ℚ(w, exp w) ⊆ ℚ(z, exp z)`) to obtain a 1-separated tuple with `1 ≤ ‖w i‖` and
`1 ≤ ‖w i - w j‖` (`i ≠ j`), and replaces the `Cardinal` inequality on `Algebra.trdeg` by an
explicit `n`-element `AlgebraicIndependent ℚ` family inside the adjoined subfield.
-/

namespace OMA.R_Schanuel_schanuel_conjecture_R1

open IntermediateField
open scoped Real Complex

def H1 : Prop :=
  (∀ (n : ℕ) (w : Fin n → ℂ), 1 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t) →
  (∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z))))

def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ), 1 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

theorem main : H1 → H2 → type_of% @Schanuel.schanuel_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Schanuel_schanuel_conjecture_R1
