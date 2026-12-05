import FormalConjectures.Millennium.PvsNP

-- Reduction ComplexityTheory.P_ne_NP.R1 of ComplexityTheory.P_ne_NP
-- Credit: @Oceanswave

/-!
# Fixed-Length Monomial Verifier Reduction of `ComplexityTheory.P_ne_NP`

Reduces the complexity-class separation `P ≠ NP` to exhibiting a polynomial-time verifier
`R : (List Bool × List Bool) → Bool` accepting witnesses of exact monomial length
`x.length ^ d + d` whose induced decision problem `L : List Bool → Bool` is not polynomial-time
decidable, eliminating both set inequality and arbitrary `Polynomial ℕ` bounds.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1

open ComplexityTheory

def H1 : Prop :=
  (∃ (d : ℕ) (R : (List Bool × List Bool) → Bool) (L : List Bool → Bool),
    IsPolyTime R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ¬ IsPolyTime L) →
  (P ≠ NP)

def H2 : Prop :=
  ∃ (d : ℕ) (R : (List Bool × List Bool) → Bool) (L : List Bool → Bool),
    IsPolyTime R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ¬ IsPolyTime L

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_ne_NP_R1
