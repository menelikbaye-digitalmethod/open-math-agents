import Mathlib

/-!
# The number V_2 of beta for which t^3 - 3 beta t^2 - 1 has exactly two roots in F_q

Source: https://arxiv.org/abs/2210.12821 (A. A. Davydov, S. Marcugini, F. Pambianco, Incidence matrices
for the class O_6 of lines external to the twisted cubic in PG(3,q), Lemma 4.4 (i), (ii), the values
of V_2, and the first step of its proof)

> We denote by V_m the number of β ∈ F_q such that the cubic equation F_β(t) = t^3 − 3βt^2 − 1 = 0
> has exactly m distinct solutions t in F_q, m = 0, 1, 2, 3.
> Lemma. Let q be odd. Let q ≡ ξ (mod 3). For the orbit O_L, we have
> (i) V_2 = 1, V_1 = (q−1)/2, if ξ = −1;
> (ii) V_2 = 0, V_1 = N_q, if ξ = 1, 2 is a non-cube in F_q;
> (iii) V_2 = 3, V_1 = N_q, if ξ = 1, 2 is a cube in F_q.
> Proof. [...] (i) Let Δ = 0. Then β = (−1/4)^{1/3} and F_β(t) has exactly two distinct roots:
> −β and −2β. This implies V_2 = 1.

What is stated: only the V_2 parts of items (i) and (ii) of the lemma (not the V_1 values, and not
item (iii)), together with the step of the proof that identifies the roots when the discriminant
−27(1 + 4β^3) vanishes. Namely: (1) for a finite field of odd characteristic with q ≡ 2 (mod 3),
exactly one β has exactly two distinct roots; (2) for q ≡ 1 (mod 3) odd with 2 a non-cube, no β has
exactly two distinct roots; (3) over any field with 3 ≠ 0, if 1 + 4β^3 = 0 then the root set of F_β
is {−β, 2β} and these two roots are distinct. In (3) the paper prints the second root as −2β; that
is a misprint for 2β (for instance over F_5 and β = 1 the roots of t^3 − 3t^2 − 1 are 4 = −β and
2 = 2β, while −2β = 3 is not a root), so the corrected roots are stated.

Conventions: F_q is any finite field `K` (a `Fintype` field) with `Fintype.card K = q`; q odd is
`(2 : K) ≠ 0`. The number of distinct solutions of F_β in K is `Set.ncard` of the solution set, and
V_2 is `Set.ncard` of the set of β whose solution set has `ncard = 2`. 2 is a non-cube means there is
no c in K with c^3 = 2.
-/

namespace OMA.S_arxiv_2210_12821

theorem main :
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 2 →
      {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 1) ∧
    (∀ (K : Type) [Field K] [Fintype K], (2 : K) ≠ 0 → Fintype.card K % 3 = 1 →
      (¬ ∃ c : K, c ^ 3 = 2) →
      {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 0) ∧
    (∀ (K : Type) [Field K], (3 : K) ≠ 0 → ∀ β : K, 1 + 4 * β ^ 3 = 0 →
      {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β) := by
  sorry

end OMA.S_arxiv_2210_12821
