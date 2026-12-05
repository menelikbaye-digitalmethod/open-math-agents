import Mathlib

/-!
# Subgroups of a finite group whose conjugates intersect to conjugates of a specified subgroup

Source: https://mathoverflow.net/questions/454669
Credit: @pankajarm

What is stated: Let G be a finite group in which the asker's condition holds for ALL chains
H ≤ K ≤ G, that is: for all subgroups H ≤ K of G there is a subgroup L of G such that for every
g in G the intersection of K with the conjugate g L g⁻¹ is conjugate to H by an element of K.
Then every Sylow subgroup of G is a Dedekind group: for every prime p, every Sylow p-subgroup P
and every subgroup H ≤ P, the subgroup H is normal in P (x h x⁻¹ ∈ H for all x ∈ P, h ∈ H).
This is one of the two properties the asker observed experimentally (for all such groups of
order below 256) and says may be necessary; the statement proves that it is necessary.
Reading choices: the conjugate of L by g is written `MulAut.conj g • L` (the set of g l g⁻¹);
since g ranges over all of G it does not matter whether L^g means g L g⁻¹ or g⁻¹ L g.
`conjugate to H in K` is read as: equal to k H k⁻¹ for some k in K. A Dedekind group is a group
all of whose subgroups are normal; here this is stated elementwise for subgroups H of G that are
contained in the Sylow subgroup P.
Asks left out: a full characterisation of the groups G (or of the triples H, K, G) satisfying
the condition is not given; the second observed property (G metabelian) is not treated.
How it is settled: proved. If H is normal in K and the condition holds for (H, K), then every
element normalizing K normalizes H; applying this to K = N_P(H) and using that proper subgroups
of a finite p-group are properly contained in their normalizers gives N_P(H) = P.
-/

namespace OMA.S_mo_454669

open scoped Pointwise

theorem main : ∀ (G : Type*) [Group G] [Finite G],
    (∀ H K : Subgroup G, H ≤ K → ∃ L : Subgroup G, ∀ g : G, ∃ k ∈ K,
        K ⊓ (MulAut.conj g • L) = MulAut.conj k • H) →
    ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G) (H : Subgroup G), H ≤ (P : Subgroup G) →
      ∀ x ∈ (P : Subgroup G), ∀ h ∈ H, x * h * x⁻¹ ∈ H := by sorry

end OMA.S_mo_454669
