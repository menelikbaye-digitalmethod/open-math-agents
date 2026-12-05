import Mathlib

/-!
# MathOverflow 420421: A dimension problem related to an abelian simple extension of a field

Source: https://mathoverflow.net/questions/420421

Let `K = F(α)` be a finite abelian Galois extension of a field `F`, and let `σ : Kˣ → Kˣ` be
any map. Let `V` be the `F`-subspace of `K × K` spanned by the pairs `(k * σ k, σ k)` for
`k ∈ Kˣ`. The question asks whether `dim_F V ≥ dim_F K` always holds.

Formalization: `F` and `K` are fields of `Type`, with `[Algebra F K]`, `[FiniteDimensional F K]`,
`[IsGalois F K]`, `[IsMulCommutative (K ≃ₐ[F] K)]`, a simple generator `α : K` satisfying
`Algebra.adjoin F {α} = ⊤`, and an arbitrary map `σ : Kˣ → Kˣ`. The span `V` is formed inside
`K × K` over `F`, and the conclusion is `Module.finrank F K ≤ Module.finrank F V`.
-/

namespace OMA.S_mo_420421

/-- For any finite abelian simple extension `K = F(α)` and any map `σ : Kˣ → Kˣ`, the `F`-span
of `{(k * σ k, σ k) | k ∈ Kˣ}` in `K × K` has dimension at least `Module.finrank F K`. -/
theorem main :
    ∀ (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
      [IsGalois F K] [IsMulCommutative (K ≃ₐ[F] K)]
      (α : K) (hgen : Algebra.adjoin F {α} = ⊤) (σ : Kˣ → Kˣ),
      Module.finrank F K ≤
        Module.finrank F (Submodule.span F (Set.range fun k : Kˣ => (((k * σ k : Kˣ) : K), (σ k : K)))) := by
  sorry

end OMA.S_mo_420421
