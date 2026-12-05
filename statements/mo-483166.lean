import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Finite.Basic

/-!
# What axioms are needed to show that the range of a finitely additive diffuse measure on ℕ is not closed?

Source: https://mathoverflow.net/questions/483166
Credit: @yhay81

The source discusses Example 11.4.1 of the book *Theory of Charges*: `μ₀` is a finitely
additive probability measure on all subsets of `ℕ` with `μ₀(A) = 0` for finite `A` (a diffuse
measure), `μₙ` is the point mass at `n` for `n ≥ 1`, and `μ = ∑_{n ≥ 0} 2^{-(n+1)} μₙ`. The
book claims that `μ` does not take the value `1/2`; the source says this fails in general,
and then asserts: "if we assume that `μ₀` is a non-principal ultrafilter (that is, a 0-1
valued diffuse measure), then the claim in the example holds: `μ` does not take the value
`1/2`." That assertion is stated here.

`μ₀` is a function on `Set ℕ` that is finitely additive on disjoint sets, has `μ₀(ℕ) = 1`,
vanishes on finite sets and takes only the values `0` and `1`. Then
`μ(A) = μ₀(A)/2 + ∑_{m ≥ 1, m ∈ A} 2^{-(m+1)}`, written with `m = n + 1`.

Not stated here: that a diffuse `μ₀` with `μ(A) = 1/2` for some `A` exists (the source uses
the Hahn–Banach theorem), and the source's questions about which choice principles are needed.
-/

namespace OMA.S_mo_483166

/-- The measure `μ = μ₀/2 + ∑_{m ≥ 1} 2^{-(m+1)} δ_m` of a set `A ⊆ ℕ`. -/
noncomputable def mu (μ₀ : Set ℕ → ℝ) (A : Set ℕ) : ℝ :=
  μ₀ A / 2 + ∑' n : ℕ, A.indicator (fun m => (1 / 2 : ℝ) ^ (m + 1)) (n + 1)

/-- If `μ₀` is a 0-1 valued diffuse finitely additive probability measure on `ℕ`, then `μ`
never takes the value `1/2`. -/
theorem main :
    ∀ μ₀ : Set ℕ → ℝ,
      (∀ A B, Disjoint A B → μ₀ (A ∪ B) = μ₀ A + μ₀ B) → μ₀ Set.univ = 1 →
      (∀ A, A.Finite → μ₀ A = 0) → (∀ A, μ₀ A = 0 ∨ μ₀ A = 1) →
        ∀ A, mu μ₀ A ≠ 1 / 2 := by
  sorry

end OMA.S_mo_483166
