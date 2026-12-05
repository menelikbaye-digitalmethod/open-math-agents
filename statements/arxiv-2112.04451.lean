import Mathlib

/-!
# The Space Lemma for martingales

Source: https://arxiv.org/abs/2112.04451, Lemma "Space Lemma" (label `SL`) (Laurent Bienvenu,
Valentino Delle Rose and Wolfgang Merkle, "Relativized depth"); the paper cites it from
[MM, Remark 3.1].

A martingale is a function `d` from binary strings to `[0, ∞)` with
`2 d(σ) = d(σ0) + d(σ1)` for every string `σ`. The lemma: for a rational `δ > 1` and a positive
integer `k`, let `l(δ, k) = ⌈(k + 1) / (1 - 1/δ)⌉`; then for every martingale `d` and string `σ`,
at least `k` strings `τ` of length `l(δ, k)` satisfy `d(στ) < δ d(σ)`.

Conventions: strings are `List Bool`, a string `τ` of length `l` is `List.ofFn τ` for
`τ : Fin l → Bool` (so distinct `τ` are distinct strings), `στ` is `σ ++ τ`, and the ceiling is
`Nat.ceil`. Added hypothesis: `d(σ) > 0`. The printed lemma has no such hypothesis, but for the
zero martingale no string satisfies `d(στ) < δ d(σ) = 0`, so the lemma needs it; where the paper
uses the lemma, `d` is a universal lower-semicomputable martingale, which is positive.

Credit: @yhay81

Not stated: the paper's results on relativized depth and its question about K-trivial
oracles.
-/

namespace OMA.S_arxiv_2112_04451

/-- A martingale on binary strings. -/
def IsMartingale (d : List Bool → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧ ∀ s, 2 * d s = d (s ++ [false]) + d (s ++ [true])

/-- `l(δ, k) = ⌈(k + 1) / (1 - 1/δ)⌉`. -/
def len (δ : ℚ) (k : ℕ) : ℕ := ⌈((k : ℚ) + 1) / (1 - 1 / δ)⌉₊

theorem main : ∀ (δ : ℚ) (k : ℕ) (d : List Bool → ℝ) (σ : List Bool),
    1 < δ → 0 < k → IsMartingale d → 0 < d σ →
    k ≤ (Finset.univ.filter fun τ : Fin (len δ k) → Bool =>
      d (σ ++ List.ofFn τ) < (δ : ℝ) * d σ).card := by
  sorry

end OMA.S_arxiv_2112_04451
