import Mathlib

/-!
# `gcd(p^k ∓ 1, p^l - 1)` for a prime `p` (Lemma 2.5)

Source: arXiv:2206.00958, Faruk Göloğlu, "Classification of (q,q)-biprojective APN functions",
Lemma 2.5.

This file formalizes a PROVEN result of the paper (Lemma 2.5), not the catalogue's open problem.
The catalogue sentence is: "Deciding whether there exist other quadratic APN functions (possibly
CCZ-equivalent to permutations) that satisfy subfield property or equivalently, generalizing κ to
higher dimensions was an open problem listed for instance in (Carlet, 2015) as one of the
interesting open problems on cryptographic functions."

Lemma 2.5 (verbatim). "For a prime p,
 (i) gcd(p^k − 1, p^l − 1) = p^{gcd(k,l)} − 1.
 (ii) gcd(p^k + 1, p^l − 1) = 1 if l/gcd(k,l) is odd, and p = 2,
                              2 if l/gcd(k,l) is odd, and p is odd,
                              p^{gcd(k,l)} + 1 if l/gcd(k,l) is even."

Translation choices:
* `k` and `l` are positive integers, as in the paper (`q = p^k` with `k > 0`, and `L` is the field
  with `p^l` elements).
* All quantities are natural numbers; `p^k - 1` and `p^l - 1` are at least `0` since `p ≥ 2`.
-/

namespace OMA.S_arxiv_2206_00958

/-- Lemma 2.5 of arXiv:2206.00958. -/
theorem main : ∀ p k l : ℕ, p.Prime → 0 < k → 0 < l →
    Nat.gcd (p ^ k - 1) (p ^ l - 1) = p ^ Nat.gcd k l - 1 ∧
    (Odd (l / Nat.gcd k l) → p = 2 → Nat.gcd (p ^ k + 1) (p ^ l - 1) = 1) ∧
    (Odd (l / Nat.gcd k l) → Odd p → Nat.gcd (p ^ k + 1) (p ^ l - 1) = 2) ∧
    (Even (l / Nat.gcd k l) → Nat.gcd (p ^ k + 1) (p ^ l - 1) = p ^ Nat.gcd k l + 1) := by
  sorry

end OMA.S_arxiv_2206_00958
