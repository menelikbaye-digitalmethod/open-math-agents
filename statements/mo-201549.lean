import Mathlib

/-!
# When two Dedekind sums are equal
The classical Dedekind sum is `s(h,k) = sum_{r=1}^{k-1} (r/k) * (h*r/k - floor(h*r/k) - 1/2)`.
The question asks when `s(h1,k) = s(h2,k)` for coprime `h1, h2` and notes that `h1 = h2 mod k`
or `h1*h2 = 1 mod k` suffice, and that for prime `k` this is also necessary ("easy to see").
This file formalizes the prime-modulus statement for the explicit finite range of primes
`k` in {2, 3, 5, 7, 11, 13, 17, 19}: for all residues `h1, h2` in `1..k-1` (all coprime to `k`),
`s(h1,k) = s(h2,k)` holds if and only if `h1 = h2 mod k` or `h1*h2 = 1 mod k`.
The general prime statement and the composite-modulus question are not formalized.

Source: https://mathoverflow.net/questions/201549

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_201549

/-- The classical Dedekind sum `s(h,k)` over the rationals. -/
def dedekind (h k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico 1 k, ((r : ℚ) / k) * ((h * r : ℚ) / k - (⌊(h * r : ℚ) / k⌋ : ℚ) - 1 / 2)

example : dedekind 1 5 = 1 / 5 := by decide +kernel

theorem main : ∀ k ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ),
    ∀ h1 ∈ Finset.Ico 1 k, ∀ h2 ∈ Finset.Ico 1 k,
      (dedekind h1 k = dedekind h2 k ↔ (h1 ≡ h2 [MOD k] ∨ h1 * h2 ≡ 1 [MOD k])) := by sorry

end OMA.S_mo_201549
