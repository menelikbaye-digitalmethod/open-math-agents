import Mathlib

/-!
# Intrinsic maps between complex integers modulo $p$ and integers modulo $p+2$

Source: https://mathoverflow.net/questions/456203
Credit: @bry789123-star

The post takes twin primes `p` and `p + 2` such that `-1` is not a quadratic
residue modulo `p`, says that `-1` is therefore a quadratic residue modulo
`p + 2`, and says that there are `p + 1` many numbers `a + b i` with
`a^2 + b^2 = 1` modulo `p`. These two facts are stated here, a number
`a + b i` modulo `p` being the pair `(a, b)` of residues modulo `p`.
The post's question (whether there is an intrinsic isomorphism between the
two groups of order `p + 1`) is not what is stated.
-/

namespace OMA.S_mo_456203

theorem main : ∀ p : ℕ, p.Prime → (p + 2).Prime → ¬ IsSquare (-1 : ZMod p) →
    IsSquare (-1 : ZMod (p + 2)) ∧
      Nat.card {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1} = p + 1 := by
  sorry

end OMA.S_mo_456203
