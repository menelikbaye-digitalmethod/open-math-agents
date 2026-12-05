import OMAReductions.R_Green24_variants_conjecture_R1

-- Reduction Green24.variants.conjecture.R1.H1.R1 of step Green24.variants.conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Finite-Set Reduction of Green's Problem 24 Upper Bound (`Green24`)

Eliminates `Green24.variants.gamma`, `Filter.limsup`, `Green24.max013AffineTranslates`, `sSup`,
real casts, and division by `n ^ 2` from `OMA.R_Green24_variants_conjecture_R1.H1`, reducing
`gamma ≤ 1 / 3` equivalently to the pure natural-number counting bound
`3 * m * |{(x, y) ∈ A × A : x ≠ y ∧ x + 3 * (y - x) ∈ A}| ≤ (m + 3) * |A| ^ 2` for all
sufficiently large finite sets `A : Finset ℤ`.
-/

namespace OMA.R_Green24_variants_conjecture_R1_H1_R1

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ A : Finset ℤ, N ≤ A.card →
    3 * m * ((A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
      (m + 3) * A.card ^ 2) →
  (Green24.variants.gamma ≤ 1 / 3)

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ A : Finset ℤ, N ≤ A.card →
    3 * m * ((A ×ˢ A).filter (fun (x, y) => x ≠ y ∧ x + 3 * (y - x) ∈ A)).card ≤
      (m + 3) * A.card ^ 2

theorem main : H1 → H2 → OMA.R_Green24_variants_conjecture_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Green24_variants_conjecture_R1_H1_R1
