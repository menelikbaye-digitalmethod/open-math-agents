import Mathlib

/-!
# Darboux basis for a skew integral form on a full-rank lattice in `ℂ^n` with `ℂ`-linearly independent first `n` vectors

Source: https://mathoverflow.net/questions/440226
Credit: @Andyi955

Any skew-symmetric integral bilinear form `ω` on a full-rank lattice `Λ ⊂ ℂ^n`
(rank `2n` over `ℤ`) admits a Darboux `ℤ`-basis `λ_1, ..., λ_n, μ_1, ..., μ_n` in which
the matrix of `ω` has block form `[[0, Δ], [-Δ, 0]]` with `Δ = diag(δ_1, ..., δ_n)` and
`δ_1 ∣ δ_2 ∣ ... ∣ δ_n`.

MathOverflow #440226 asks whether one can always choose such a Darboux `ℤ`-basis of `Λ`
so that the first `n` basis vectors `λ_1, ..., λ_n` form a `ℂ`-basis of `ℂ^n`
(equivalently, are `ℂ`-linearly independent).

## Encoding

* We represent `ℂ^n` as `Fin n → ℂ` (for any `n : ℕ`) with its standard real and complex
  normed space structures.
* A full-rank lattice `Λ ⊂ ℂ^n` is a discrete `ℤ`-submodule `Λ : Submodule ℤ (Fin n → ℂ)`
  satisfying Mathlib's `IsZLattice ℝ Λ` (i.e., `Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤`).
* A skew integral bilinear form on `Λ` is `ω : LinearMap.BilinForm ℤ Λ` satisfying
  `∀ x y, ω x y = -ω y x` (equivalently alternating over `ℤ`).
* A Darboux `ℤ`-basis is indexed by `Fin n ⊕ Fin n`, where `b (Sum.inl i)` corresponds to
  `λ_i` and `b (Sum.inr i)` corresponds to `μ_i`, with elementary divisors `δ : Fin n → ℤ`
  satisfying `∀ i, 0 ≤ δ i` and `∀ i j : Fin n, i ≤ j → δ i ∣ δ j` (equivalently
  `δ_1 ∣ δ_2 ∣ ... ∣ δ_n`), together with the symplectic relations
  `ω (λ_i, λ_j) = 0`, `ω (μ_i, μ_j) = 0`, and `ω (λ_i, μ_j) = if i = j then δ i else 0`.
  (Skew-symmetry then gives `ω (μ_i, λ_j) = -(if i = j then δ i else 0)`.)
* Requiring `LinearIndependent ℂ (fun i => (b (Sum.inl i) : Fin n → ℂ))` is equivalent
  (since `dim_ℂ (Fin n → ℂ) = n`) to `(λ_1, ..., λ_n)` being a `ℂ`-basis of `ℂ^n`.
-/

namespace OMA.S_mo_440226

/-- **MathOverflow #440226**: For every `n : ℕ`, every full-rank lattice `Λ ⊂ ℂ^n`
(`IsZLattice ℝ Λ`), and every skew-symmetric bilinear form `ω : LinearMap.BilinForm ℤ Λ`,
there exist a `ℤ`-basis `b : Module.Basis (Fin n ⊕ Fin n) ℤ Λ` and nonnegative integers
`δ : Fin n → ℤ` with `δ i ∣ δ j` for `i ≤ j` such that `ω` has Darboux matrix
`[[0, diag δ], [-diag δ, 0]]` in the basis `b` and the first `n` vectors
`(b (Sum.inl i) : Fin n → ℂ)` are `ℂ`-linearly independent (hence form a `ℂ`-basis of `ℂ^n`). -/
theorem main :
    ∀ (n : ℕ) (Λ : Submodule ℤ (Fin n → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
      (ω : LinearMap.BilinForm ℤ Λ),
      (∀ x y, ω x y = -ω y x) →
      ∃ (b : Module.Basis (Fin n ⊕ Fin n) ℤ Λ) (δ : Fin n → ℤ),
        (∀ i, 0 ≤ δ i) ∧
        (∀ i j : Fin n, i ≤ j → δ i ∣ δ j) ∧
        (∀ i j : Fin n, ω (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
        (∀ i j : Fin n, ω (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
        (∀ i j : Fin n, ω (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then δ i else 0) ∧
        LinearIndependent ℂ (fun i : Fin n => (b (Sum.inl i) : Fin n → ℂ)) := by
  sorry

end OMA.S_mo_440226
