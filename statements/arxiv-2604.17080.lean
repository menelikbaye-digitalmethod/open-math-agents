import Mathlib

/-!
# The stable dimension identity for successive minima of supersingular Drinfeld isogeny lattices

Source: https://arxiv.org/abs/2604.17080, Lemma 3.8, with the numerical content of Corollary 3.9
and of Proposition 3.19 (Giacomo Micheli and Mihran Papikian, "Stabilization of isogeny spaces
between supersingular Drinfeld modules")

Setting of the paper: A = F_q[T], p a prime of A of degree d, and the lattice is End(phi) or
Hom(phi, psi) for supersingular Drinfeld modules of rank r in characteristic p. It is a free
A-module of rank r^2, and e_1, ..., e_{r^2} are the tau-degrees of a successive-minima basis.
The paper proves two structural facts about these natural numbers:

* Proposition 3.3: every residue class modulo r contains exactly r of the e_k;
* Proposition 3.4: the sum of the e_k equals r^2 (r - 1) d / 2.

Lemma 3.8 is, in the paper's own words, an algebraic identity satisfied by the multiset of the
e_k which depends only on these two facts: for every integer s ≥ 0,

  sum over k of (floor((s - e_k) / r) + 1) = r (s + 1) - r (r - 1) (d - 1) / 2.

Here the two facts are taken as the last two hypotheses, on an arbitrary family
e : Fin (r ^ 2) → ℕ; they are not derived from Drinfeld module theory, which is not formalized.
The floor is the usual floor of a rational number (the numerator s - e_k may be negative), and the
identities are stated after multiplying by 2 to avoid the division by 2.

The theorem has three parts.

1. Lemma 3.8 as above.
2. The numerical step of Corollary 3.9: by Theorem 3.6 of the paper the dimension of the space
   of isogenies of tau-degree at most s is the sum over k of max(0, floor((s - e_k) / r) + 1), and
   as soon as s ≥ e_max - r + 1 (that is, e_k < s + r for all k) this sum has the same value.
3. The bound of Proposition 3.19: every e_k is at most r^2 (r - 1) (d - 1) / 2 + (r - 1).

Conjecture 3.10 of the paper (e_max ≤ (r - 1) d) is open for r ≥ 3 and is not what is stated
here. The paper has r ≥ 2 and d ≥ 1; the statement below only needs r ≥ 1 and d ≥ 1.
-/

namespace OMA.S_arxiv_2604_17080

theorem main : ∀ (r d : ℕ), 0 < r → 0 < d → ∀ e : Fin (r ^ 2) → ℕ,
    (∀ ρ < r, (Finset.univ.filter (fun k => e k % r = ρ)).card = r) →
    2 * ∑ k, e k = r ^ 2 * (r - 1) * d →
    (∀ s : ℕ, 2 * ∑ k, (⌊((s : ℚ) - (e k : ℚ)) / (r : ℚ)⌋ + 1) =
        2 * (r : ℤ) * ((s : ℤ) + 1) - (r : ℤ) * ((r : ℤ) - 1) * ((d : ℤ) - 1)) ∧
    (∀ s : ℕ, (∀ k, e k < s + r) →
      2 * ∑ k, max 0 (⌊((s : ℚ) - (e k : ℚ)) / (r : ℚ)⌋ + 1) =
        2 * (r : ℤ) * ((s : ℤ) + 1) - (r : ℤ) * ((r : ℤ) - 1) * ((d : ℤ) - 1)) ∧
    (∀ k, 2 * e k ≤ r ^ 2 * (r - 1) * (d - 1) + 2 * (r - 1)) := by
  sorry

end OMA.S_arxiv_2604_17080
