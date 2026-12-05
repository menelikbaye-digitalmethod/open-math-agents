import Mathlib

/-!
# The k-rank numerical range of T + T*: the easy inclusion

Source: https://mathoverflow.net/questions/316946
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For a bounded operator `T` on a complex Hilbert space and `k ∈ ℕ`, the question defines the
`k`-rank numerical range `Λ_k(T)` as the set of `λ ∈ ℂ` for which there is an orthonormal family
`f_1, ..., f_k` with `⟨T f_j, f_r⟩ = λ δ_{j,r}`, and asks whether
`Λ_k(T + T*) = {λ + conj λ : λ ∈ Λ_k(T)}`. It remarks that the inclusion
`{λ + conj λ : λ ∈ Λ_k(T)} ⊆ Λ_k(T + T*)` "is easy to see".

What is formalized: this easy inclusion, for every complex Hilbert space `H`, every bounded
`T : H →L[ℂ] H` and every finite `k`. Here `Λ_k` is the set of `λ` such that some orthonormal
family `f : Fin k → H` satisfies `⟪f r, T (f j)⟫ = λ * δ_{j,r}` (Mathlib's inner product is linear
in the second slot, so this is the question's `⟨T f_j, f_r⟩`), and `T*` is `ContinuousLinearMap.adjoint`.
The question does not assume `H` is separable, which plays no role in this inclusion.
What is NOT formalized: the reverse inclusion, which is the actual open question; the case
`k = ∞` is also not covered.
-/

namespace OMA.S_mo_316946

open scoped InnerProductSpace ComplexConjugate

/-- The `k`-rank numerical range `Λ_k(T)`. -/
def Lambda {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (k : ℕ)
    (T : H →L[ℂ] H) : Set ℂ :=
  {lam | ∃ f : Fin k → H, Orthonormal ℂ f ∧
    ∀ j r : Fin k, ⟪f r, T (f j)⟫_ℂ = if j = r then lam else 0}

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (k : ℕ),
    (fun lam : ℂ => lam + conj lam) '' Lambda k T ⊆ Lambda k (T + ContinuousLinearMap.adjoint T) := by
  sorry

end OMA.S_mo_316946
