import Mathlib

/-!
# Complemented subspaces and Riesz–Thorin interpolation

Claim (MathOverflow question mo-104683): fix `K > 1`. Let `a_i, b_i : ℕ → ℝ` (`i ∈ ℕ`) each be
a difference `χ_S - χ_T` of indicators of finite sets `S, T ⊆ ℕ` of cardinality `< K`. Assume
that for every `n`, the number of indices `i` with `a_i n ≠ 0` or `b_i n ≠ 0` is `< K`. Let
`A_p` and `B_p` be the closures in `ℓ^p(ℕ)` of the spans of `{a_i}` and `{b_i}`. Assume
`A_2 = (B_2)ᗮ` in `ℓ²(ℕ)`. Then there is some `p ∈ [1, ∞]` with `p ≠ 2` such that
`A_p + B_p = ℓ^p(ℕ)`. (The source asks whether such a `p` exists, and `p` may depend on `K`.)

Source: https://mathoverflow.net/questions/104683
-- Credit: @max-otc
-/

open scoped ENNReal

namespace OMA.S_mo_104683

/-- Closure in `ℓ^p(ℕ)` of the span of the finitely supported sequences `v i`, `i ∈ ℕ`. -/
noncomputable def spanClosure (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : ℕ → ℕ → ℝ) :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) p) :=
  (Submodule.span ℝ
    {f : lp (fun _ : ℕ => ℝ) p | ∃ i, ∀ n, (f : ℕ → ℝ) n = v i n}).topologicalClosure

theorem main : ∀ K : ℝ, 1 < K →
    ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)), p ≠ 2 ∧
      ∀ a b : ℕ → ℕ → ℝ,
        (∀ v ∈ ({a, b} : Set (ℕ → ℕ → ℝ)), ∀ i, ∃ S T : Finset ℕ,
          (S.card : ℝ) < K ∧ (T.card : ℝ) < K ∧
          v i = fun n => (S : Set ℕ).indicator (fun _ => (1 : ℝ)) n
                        - (T : Set ℕ).indicator (fun _ => (1 : ℝ)) n) →
        (∀ n, {i | a i n ≠ 0 ∨ b i n ≠ 0}.Finite ∧
              ((({i | a i n ≠ 0 ∨ b i n ≠ 0} : Set ℕ).ncard : ℝ) < K)) →
        spanClosure 2 a = (spanClosure 2 b)ᗮ →
        spanClosure p a ⊔ spanClosure p b = ⊤ := by
  sorry

end OMA.S_mo_104683
