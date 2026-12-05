import Mathlib

/-!
# Even-degree factors of the discriminant 4 + 27 D² over F_q, q ≡ 2 (mod 3)

Source: https://arxiv.org/abs/2603.13802 (Dane Wachs, Frobenius in W(E_8) for y² = x³ + x + D(t)
over F_q(t): ranks, Tate–Shafarevich groups and trace statistics, Lemma [even-degree factors],
label lem:evendeg, part (a))

> Let p ≥ 5, D ∈ F_q[t] of degree n ≥ 1, Δ₀ = 4 + 27D². Since −4/27 = −3·(2/9)², −4/27 is a square
> in F_q iff −3 is, iff q ≡ 1 (mod 3).
> (a) If q ≡ 2 (mod 3), every irreducible factor of Δ₀ in F_q[t] has even degree; so E_D has no bad
> place of odd degree, in particular none of degree 1.

What is stated: part (a) of the lemma, its first assertion: for a finite field F of characteristic
p ≥ 5 with q = |F| ≡ 2 (mod 3) and a polynomial D ∈ F[t] of degree n ≥ 1, every irreducible
factor g of Δ₀ = 4 + 27 D² in F[t] has even degree. The consequence about bad places of E_D and
part (b) (the case q ≡ 1 mod 3) are not stated here.

Conventions: F_q is an arbitrary finite field `F` (`Field F`, `Fintype F`) of characteristic `p`
(`CharP F p`, `p` prime, `5 ≤ p`) with `Fintype.card F = q`; F_q[t] is `Polynomial F`; the degree
of a polynomial is `Polynomial.natDegree`; an irreducible factor is an `Irreducible g` with
`g ∣ 4 + 27 * D ^ 2`.
-/

namespace OMA.S_arxiv_2603_13802

theorem main : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (F : Type) [Field F] [Fintype F] [CharP F p], Fintype.card F % 3 = 2 →
    ∀ (D : Polynomial F), 1 ≤ D.natDegree →
    ∀ g : Polynomial F, Irreducible g → g ∣ 4 + 27 * D ^ 2 → Even g.natDegree := by
  sorry

end OMA.S_arxiv_2603_13802
