import Mathlib

/-!
# Torsion-free finite-index subgroups of the Picard group have index divisible by 12

Source: https://arxiv.org/abs/2609.36629 (Devendra Tiwari and Helena Verrill, Farey Symbols for
the Picard Group PSL₂(ℤ[i]), Theorem 1.2 (Result B) and Theorem 8.3 (Torsion-free Farey octahedral
domains), first assertion)

> Theorem 8.3 (Torsion-free Farey octahedral domains). Let H ≤ G = PSL₂(ℤ[i]) be torsion-free of
> finite index n. Then 12 ∣ n, N := |H\G/K| = n/12.

and, from the introduction:

> Theorem 1.2 (Result B: torsion-free Farey-octahedral domains). If H ≤ G is torsion-free of
> index n, then 12 ∣ n, |H\G/K| = n/12.

What is stated: the divisibility 12 ∣ n of the theorem, for every torsion-free subgroup H of
finite index n in the Picard group G = PSL₂(ℤ[i]). The other assertions of the theorem (the count
|H\G/K| = n/12 of octahedral double cosets, where K is the stabilizer of the standard Gaussian
Farey octahedron, and the statements about Farey octahedral fundamental domains and side
pairings) are not stated here.

Conventions: G = PSL₂(ℤ[i]) is Mathlib's `PSL(2, GaussianInt)`, the quotient of SL(2, ℤ[i]) by its
center {±I}. A subgroup H is torsion-free when its only element of finite order is the identity
(`IsOfFinOrder h → h = 1` for h ∈ H). Finite index is `H.FiniteIndex`, and n is `H.index`.
-/

open scoped MatrixGroups

namespace OMA.S_arxiv_2609_36629

theorem main : ∀ H : Subgroup PSL(2, GaussianInt), H.FiniteIndex →
    (∀ h ∈ H, IsOfFinOrder h → h = 1) → 12 ∣ H.index := by
  sorry

end OMA.S_arxiv_2609_36629
