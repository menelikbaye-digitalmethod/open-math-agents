import Mathlib

/-!
# Equivalence classes of Hermitian elements in a central simple algebra with an involution of second kind

Source: https://mathoverflow.net/questions/384989
Credit: @bry789123-star

Setting of the post: `k₀` is a field of characteristic 0, `k / k₀` a quadratic extension, `τ` the
nontrivial element of `Gal(k/k₀)`, `A = M₃(k)` with the involution `σ x = (τ x)ᵀ`, Hermitian
means `σ h = h`, and `g ∈ A^×` acts by `h ↦ g h σ(g)`. The post states that then any Hermitian
matrix is equivalent to a diagonal matrix `diag(λ₁, λ₂, λ₃)` with `λᵢ ∈ k₀`; that is what is
stated here (`τ` is taken to be any `k₀`-automorphism of `k` other than the identity). The
post's actual question (parametrising the orbits when `A` is a division algebra) is not stated.
-/

namespace OMA.S_mo_384989

theorem main : ∀ (k₀ k : Type) [Field k₀] [CharZero k₀] [Field k] [Algebra k₀ k],
    Module.finrank k₀ k = 2 →
    ∀ τ : k ≃ₐ[k₀] k, τ ≠ AlgEquiv.refl →
    ∀ h : Matrix (Fin 3) (Fin 3) k, (h.map τ).transpose = h →
    ∃ g : Matrix (Fin 3) (Fin 3) k, IsUnit g ∧
      ∃ μ : Fin 3 → k₀,
        g * h * (g.map τ).transpose = Matrix.diagonal (fun i => algebraMap k₀ k (μ i)) := by
  sorry

end OMA.S_mo_384989
