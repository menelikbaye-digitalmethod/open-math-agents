import Mathlib

namespace OMA.S_mo_294475

/--
MathOverflow 294475, "\"Small\" zero divisors in $\mathbb C[\mathbb Z/p\mathbb Z]$"
(https://mathoverflow.net/questions/294475).

For a prime `p`, if `a, b` are non-zero elements of the group algebra `ℂ[ℤ/pℤ]` with
`a * b = 0`, then `|supp a| + |supp b| ≥ p + 2`. The asker asks: "How does it extend onto the
group algebras `ℂ[ℤ/mℤ]` with `m` composite?"

Formalised here: does the same bound hold for every modulus `m ≥ 2`, i.e. for all non-zero
`a, b ∈ ℂ[ℤ/mℤ]` with `a * b = 0`, `|supp a| + |supp b| ≥ m + 2`?

Translation choices: the group algebra is `AddMonoidAlgebra ℂ (ZMod m)` (convolution product);
`supp a` is the support of the coefficient function `a.coeff`.
-/
theorem main :
    ∀ (m : ℕ), 2 ≤ m → ∀ a b : AddMonoidAlgebra ℂ (ZMod m), a ≠ 0 → b ≠ 0 → a * b = 0 →
      m + 2 ≤ a.coeff.support.card + b.coeff.support.card := by
  sorry

end OMA.S_mo_294475
