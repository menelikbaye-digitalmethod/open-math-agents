import Mathlib

/-!
# Simplification of the multiple-cover edge factor

Yannik Schuler, *Gromov-Witten invariants and membrane indices of fivefolds
via the topological vertex*, Lemma 3.6. https://arxiv.org/abs/2603.24256

The two pairs of opposite fiber weights are matched across an edge by
one of the two configurations in equations (5) and (6). For generic
weights the gamma product for a partition of the covering degree reduces
to an explicit sign and an inverse monomial in the weights and parts.
-/

namespace OMA.S_arxiv_2603_24256

open Complex
open scoped BigOperators Real

noncomputable def edgeFactor {n : ℕ} (parts : Fin n → ℕ) (e a b c d : ℂ) : ℂ :=
  (∏ i, (parts i : ℂ))⁻¹ *
    ∏ i, let t := (parts i : ℂ) / e
      t ^ 4 * ((Gamma (t * c) * Gamma (-(t * c))) * (Gamma (t * d) * Gamma (-(t * d)))) /
        ((Gamma (t * a + 1) * Gamma (-(t * a) + 1)) *
         (Gamma (t * b + 1) * Gamma (-(t * b) + 1)))

theorem main : ∀ {n : ℕ} (parts : Fin n → ℕ) (e a b c d : ℂ)
    (p q f g : ℤ),
    (∀ i, 0 < parts i) → e ≠ 0 →
    ((a = (-1 : ℂ) ^ p * c + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * d + (g : ℂ) * e) ∨
     (a = (-1 : ℂ) ^ p * d + (f : ℂ) * e ∧ b = (-1 : ℂ) ^ q * c + (g : ℂ) * e)) →
    (∀ i x, x ∈ ({a, b, c, d} : Set ℂ) →
      sin (π * ((parts i : ℂ) / e * x)) ≠ 0) →
    edgeFactor parts e a b c d =
      (-1 : ℂ) ^ ((p + q) * (n : ℤ) + (f + g) * (∑ i, (parts i : ℤ))) *
        (a * b * c * d) ^ (-(n : ℤ)) / ∏ i, (parts i : ℂ) := by
  sorry

end OMA.S_arxiv_2603_24256
