import Mathlib

namespace OMA.S_arxiv_2505_05329

/-- The `h`-fold sumset `hA` of a finite set `A` of integers: the set of all sums of `h` not
necessarily distinct elements of `A` (with `0A = {0}`). -/
def sumset (h : ℕ) (A : Finset ℤ) : Finset ℤ :=
  (Finset.univ : Finset (Fin h → A)).image (fun f => ∑ i, (f i : ℤ))

/-- The set `A = P + [0, a-1]` with `P = b * [0, ℓ-1] = {0, b, 2b, ..., (ℓ-1)b}`: the `ℓ`-term
arithmetic progression with difference `b` of translates of the interval `[0, a-1]`. -/
def apOfIntervals (a b ℓ : ℕ) : Finset ℤ :=
  (Finset.range ℓ ×ˢ Finset.range a).image (fun p => (p.1 : ℤ) * b + p.2)

/-- Theorem 6 of Nathanson, Explicit sumset sizes in additive number theory (arXiv:2505.05329):
for positive integers `a ≤ b` and `ℓ`, the set `A = b * [0, ℓ-1] + [0, a-1]` has `|A| = aℓ`, and
for every positive integer `h`, `|hA| = (a + b(ℓ-1) - 1)h + 1` if `a ≤ b ≤ (a-1)h + 1`, while
`|hA| = (a-1)(ℓ-1)h^2 + (a+ℓ-2)h + 1` if `b ≥ h(a-1) + 1`. -/
theorem main : ∀ a b ℓ h : ℕ, 0 < a → 0 < ℓ → a ≤ b → 0 < h →
    (apOfIntervals a b ℓ).card = a * ℓ ∧
    (b ≤ (a - 1) * h + 1 →
      (sumset h (apOfIntervals a b ℓ)).card = (a + b * (ℓ - 1) - 1) * h + 1) ∧
    (h * (a - 1) + 1 ≤ b →
      (sumset h (apOfIntervals a b ℓ)).card =
        (a - 1) * (ℓ - 1) * h ^ 2 + (a + ℓ - 2) * h + 1) := by
  sorry

end OMA.S_arxiv_2505_05329
