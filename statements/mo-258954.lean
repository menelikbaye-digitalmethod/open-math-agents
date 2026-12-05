import Mathlib

/-!
# MathOverflow 258954: ℤ-linear independence of arguments of units in non-CM number fields

Source: https://mathoverflow.net/questions/258954
Credit: @YevhenDiachenko0

Let `K` be a non-CM number field with `r₁` real and `2 r₂ > 0` complex embeddings, and
`r = r₁ + r₂ - 1 ≥ 1`. Let `ε_1, ..., ε_r` be multiplicatively independent units of `𝓞 K`, and
write `x^(k)` for the image of `x` under the `k`-th complex embedding, one embedding being
chosen from each pair of conjugate complex embeddings. The question: is it possible to choose
`K` and the `ε_j` so that there is `((m_j); (n_k)) ∈ ℤ^(r + r₂) \ {0}` with
`2 π m_j - ∑_k n_k arg(ε_j^(k) / |ε_j^(k)|) = 0` for all `j`?

Conventions. `IsCMField` is Mathlib's notion (totally complex and quadratic over the maximal
totally real subfield), `Units.rank K` is the number of infinite places minus one, that is
`r₁ + r₂ - 1`, and `nrComplexPlaces K` is `r₂`. The complex embeddings are indexed by the
complex places `w` of `K`; a choice of one embedding from each conjugate pair is a map `σ` with
`InfinitePlace.mk (σ w) = w`, and the statement asks for the relation for every such choice
(the post fixes one choice; a different choice only changes signs of the `n_k` and the `m_j`).
`arg` is the principal argument `Complex.arg` with values in `(-π, π]`. Independence of the
units means that `∏_j ε_j ^ a_j = 1` with integers `a_j` forces `a = 0`.
-/

namespace OMA.S_mo_258954

open NumberField

open scoped Classical in
theorem main : ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    ¬ IsCMField K ∧ 0 < InfinitePlace.nrComplexPlaces K ∧ 1 ≤ Units.rank K ∧
    ∃ ε : Fin (Units.rank K) → (𝓞 K)ˣ,
      (∀ a : Fin (Units.rank K) → ℤ, ∏ j, ε j ^ a j = 1 → a = 0) ∧
      ∀ σ : {w : InfinitePlace K // w.IsComplex} → (K →+* ℂ),
        (∀ w, InfinitePlace.mk (σ w) = w.1) →
        ∃ (m : Fin (Units.rank K) → ℤ) (nn : {w : InfinitePlace K // w.IsComplex} → ℤ),
          (m ≠ 0 ∨ nn ≠ 0) ∧
          ∀ j, 2 * Real.pi * m j -
            ∑ w, nn w * Complex.arg (σ w ((ε j : 𝓞 K) : K) / ((‖σ w ((ε j : 𝓞 K) : K)‖ : ℝ) : ℂ)) = 0 := by
  sorry

end OMA.S_mo_258954
