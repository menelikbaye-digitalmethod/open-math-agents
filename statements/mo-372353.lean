import Mathlib

/-!
# A sign bound for the alternating Gaussian sum
The question asks about ∑_{j=1}^T (-1)^j exp(-j²) j^k. For k=0 and
positive even T=2n, pairing consecutive terms shows that the sum is
strictly negative. The summand in the statement is precisely each such pair.

Source: https://mathoverflow.net/questions/372353
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_372353

theorem main : ∀ n : ℕ, 0 < n →
    (∑ j ∈ Finset.range n,
      (Real.exp (-((2*(j:ℝ)+2)^2)) - Real.exp (-((2*(j:ℝ)+1)^2)))) < 0 := by sorry

end OMA.S_mo_372353