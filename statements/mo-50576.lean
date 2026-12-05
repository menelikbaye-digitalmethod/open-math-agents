import Mathlib

/-!
# MathOverflow 50576: generalized Lidskii-Wielandt inequality of Thompson and Freede

Source: https://mathoverflow.net/questions/50576
Credit: Sudharsan Rajendiran

Let `A`, `B` be `n × n` Hermitian matrices with singular values `α₁ ≥ … ≥ αₙ`, `β₁ ≥ … ≥ βₙ`,
`γ₁ ≥ … ≥ γₙ` of `A`, `B`, `A + B`. Thompson and Freede (1971) proved that for integers
`1 ≤ i₁ < … < iₘ ≤ n`, `1 ≤ j₁ < … < jₘ ≤ n` with `iₘ + jₘ ≤ m + n`,
`∑ₛ γ_{iₛ + jₛ - s} ≤ ∑ₛ α_{iₛ} + ∑ₛ β_{jₛ}`. With `γ̂ᵢ = max(γᵢ, αᵢ)` and `α̂ᵢ = min(γᵢ, αᵢ)`,
the asker asks whether `∑ₛ γ̂_{iₛ + jₛ - s} ≤ ∑ₛ α̂_{iₛ} + ∑ₛ β_{jₛ}` still holds, noting that it
holds in a simpler case. We state the affirmative answer (a random numerical search for
`n ≤ 4` found no counterexample).

Conventions: singular values are the square roots of the eigenvalues of `Mᴴ * M`, listed in
decreasing order and indexed from `1` (`sv M i` for `1 ≤ i ≤ n`). The index sequences are
strictly increasing maps `I J : Fin m → ℕ` with values in `[1, n]`, where `s : Fin m` stands for
the 1-based index `s + 1`. The condition `iₘ + jₘ ≤ m + n` is written as
`I s + J s ≤ (s + 1) + n` for all `s`, which is equivalent for strictly increasing sequences.
-/

namespace OMA.S_mo_50576

/-- The `i`-th largest singular value (1-based) of a complex square matrix. -/
noncomputable def sv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : ℕ) : ℝ :=
  ((Finset.univ.val.map (fun k =>
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues k))).sort
    (· ≥ ·)).getD (i - 1) 0

theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian → B.IsHermitian →
      ∀ (m : ℕ) (I J : Fin m → ℕ), StrictMono I → StrictMono J →
        (∀ s, 1 ≤ I s ∧ I s ≤ n) → (∀ s, 1 ≤ J s ∧ J s ≤ n) →
        (∀ s : Fin m, I s + J s ≤ (s.val + 1) + n) →
        ∑ s : Fin m, max (sv (A + B) (I s + J s - (s.val + 1))) (sv A (I s + J s - (s.val + 1))) ≤
          ∑ s : Fin m, min (sv (A + B) (I s)) (sv A (I s)) + ∑ s : Fin m, sv B (J s) := by
  sorry

end OMA.S_mo_50576
