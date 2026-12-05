import Mathlib

/-!
# Exact zero divisors in a truncated polynomial extension

Ayden Eddings and Adela Vraciu, *Rings for which general linear forms
are exact zero divisors*, Example 3.3. https://arxiv.org/abs/2407.16000

Write the coefficient ring in the example as the quotient in the other
variables. Its distinguished linear form a satisfies a^d = 0. In the
truncated polynomial extension, X + a and the alternating geometric
factor each generate the annihilator of the other. We prove this over
any nontrivial commutative coefficient ring with a^d = 0.
-/

namespace OMA.S_arxiv_2407_16000

open Polynomial

noncomputable def geometricFactor {R : Type} [CommRing R] (a : R) (d : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range d, X ^ i * C (-a) ^ (d - 1 - i)

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R], ∀ (a : R) (d : ℕ),
    2 ≤ d → a ^ d = 0 →
    let q := Ideal.Quotient.mk (Ideal.span ({(X : Polynomial R) ^ d} : Set (Polynomial R)))
    let L := q (X + C a)
    let Q := q (geometricFactor a d)
    L ≠ 0 ∧ Q ≠ 0 ∧ (∀ u, L * u = 0 ↔ Q ∣ u) ∧ (∀ u, Q * u = 0 ↔ L ∣ u) := by
  sorry

end OMA.S_arxiv_2407_16000
