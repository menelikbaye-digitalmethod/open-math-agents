import Mathlib

/-!
# A no-fixed-prime-divisor lemma for three affine linear forms

Source: https://arxiv.org/abs/1911.08742, the Lemma labelled `lem:tao` in the section
on Green-Tao-Ziegler's theorems on simultaneously prime values of polynomials (Kwang-Seob Kim
and Joachim König, "On Galois extensions with prescribed decomposition groups").

The lemma: let `f₁ = a₁ X + b₁`, `f₂ = a₂ Y + b₂` and `f₃ = a₃ f₁(X) + b₃ f₂(Y)` with integers
`aᵢ, bᵢ` such that (i) `a₁, a₂, a₃, b₃ ≠ 0`, (ii) `gcd(a₁, b₁) = gcd(a₂, b₂) = gcd(a₃, b₃) = 1`,
(iii) exactly one of `a₃` and `b₃` is even. Then the hypotheses of the Green-Tao theorem stated
just before it hold for `f₁, f₂, f₃`. The statement below is its condition a), as the paper
words it: for every prime `p` there exist integers `x, y` such that none of `f₁(x)`, `f₂(y)`,
`f₃(x, y)` is divisible by `p`.

Conventions: `(a, b) = 1` is `Int.gcd a b = 1`; primes are natural primes `p`, cast to `ℤ`;
"exactly one is even" is `(Even a₃ ∧ ¬ Even b₃) ∨ (¬ Even a₃ ∧ Even b₃)`.

Credit: @yhay81

Not stated: condition b) of the Green-Tao theorem (pairwise affine independence of the forms),
which the lemma also asserts; the paper's applications of the lemma.
-/

namespace OMA.S_arxiv_1911_08742

theorem main : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ,
    a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → b₃ ≠ 0 →
    Int.gcd a₁ b₁ = 1 → Int.gcd a₂ b₂ = 1 → Int.gcd a₃ b₃ = 1 →
    ((Even a₃ ∧ ¬ Even b₃) ∨ (¬ Even a₃ ∧ Even b₃)) →
    ∀ p : ℕ, p.Prime → ∃ x y : ℤ,
      ¬ (p : ℤ) ∣ a₁ * x + b₁ ∧ ¬ (p : ℤ) ∣ a₂ * y + b₂ ∧
        ¬ (p : ℤ) ∣ a₃ * (a₁ * x + b₁) + b₃ * (a₂ * y + b₂) := by
  sorry

end OMA.S_arxiv_1911_08742
