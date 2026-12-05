import Mathlib

/-!
# Relation lattices among generators of (ℤ/n)ˣ determine multiples of φ(n)

Source: https://mathoverflow.net/questions/512051

The question collects many multiplicative relations `∏ᵢ rᵢ ^ vᵢ = 1` among fixed elements
`r₁, …, r_N` of `(ℤ/nℤ)ˣ` and asks whether such a relation lattice lets one deduce `φ(n)` (or its
divisors), e.g. through the Smith normal form. `main` gives the answer: if the `rᵢ` generate
`(ℤ/nℤ)ˣ` and the rows of a nonsingular integer matrix `M` are relations, then `φ(n)` divides
`det M`, because `[ℤᴺ : ker] = φ(n)` divides `[ℤᴺ : row lattice] = |det M|`. So gcds of determinants
of independent full-rank relation matrices are multiples of `φ(n)`.
-/

namespace OMA.S_mo_512051

theorem main : ∀ (n N : ℕ) [NeZero n] (r : Fin N → (ZMod n)ˣ) (M : Matrix (Fin N) (Fin N) ℤ),
    (∀ g : (ZMod n)ˣ, ∃ e : Fin N → ℤ, ∏ i, r i ^ e i = g) →
    (∀ j, ∏ i, r i ^ M j i = 1) →
    M.det ≠ 0 →
    (n.totient : ℤ) ∣ M.det := by
  sorry

end OMA.S_mo_512051
