import Mathlib

/-!
# Products of two n-cycles equal to a fixed-point-free involution
Let `n = 2k` and let `σ` in `S_n` be a product of `k` disjoint transpositions. The question
asks in how many ways `σ` is a product of two cycles of length `n`, and remarks that the
number is clearly zero when `k` is odd.

This file formalizes two parts only: (1) the remark for odd `k` (an `n`-cycle in `S_n` is a
permutation with cycle type `{n}`, and `σ` has cycle type `k` copies of `2`), and (2) the
count in the first even case `k = 2`, `n = 4`, namely exactly `2` ordered pairs of
`4`-cycles with product `(0 1)(2 3)`. The count for general even `k` is not claimed.

Source: https://mathoverflow.net/questions/154939

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_154939

theorem main :
    (∀ k : ℕ, Odd k → ∀ σ c₁ c₂ : Equiv.Perm (Fin (2 * k)),
      σ.cycleType = Multiset.replicate k 2 → c₁.cycleType = {2 * k} →
      c₂.cycleType = {2 * k} → c₁ * c₂ ≠ σ) ∧
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
      p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧
        p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3)).card = 2 := by sorry

end OMA.S_mo_154939
