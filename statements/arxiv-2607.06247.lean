import Mathlib

/-!
# 321-avoidance via the values at non-left-to-right-maximum positions

Source: https://arxiv.org/abs/2607.06247 (Anders Claesson, Sergey Kitaev, Einar Steingrímsson
and Lintong Wang, Involution h on Catalan structures), Section 3, Lemma 3.3.

The abstract poses the open problem of describing the involution `h` and the canonical
statistics explicitly on most known families of Catalan structures. This file formalizes only
Lemma 3.3, which the paper proves and uses to show that its map `λ` preserves `Av(321)`:

A permutation `τ` avoids 321 if and only if the subsequence of values at positions that are not
left-to-right maxima is increasing.

Conventions. A permutation of `[n]` is `τ : Equiv.Perm (Fin n)` in one-line notation
`τ(0) τ(1) … τ(n-1)` (positions and values in `Fin n`). Position `i` is a left-to-right maximum
when `τ(j) < τ(i)` for every `j < i`. `τ` contains 321 when there are positions `a < b < c` with
`τ(a) > τ(b) > τ(c)`. The subsequence of values at the non-left-to-right-maximum positions is
increasing when `τ(i) < τ(j)` for all such positions `i < j`.
-/

namespace OMA.S_arxiv_2607_06247

/-- Position `i` is a left-to-right maximum of `τ`. -/
def IsLRMax {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j, j < i → τ j < τ i

/-- `τ` avoids the pattern 321. -/
def Avoids321 {n : ℕ} (τ : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ τ c < τ b ∧ τ b < τ a

/-- Lemma 3.3. -/
theorem main :
    ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)),
      Avoids321 τ ↔ ∀ i j : Fin n, i < j → ¬ IsLRMax τ i → ¬ IsLRMax τ j → τ i < τ j := by
  sorry

end OMA.S_arxiv_2607_06247
