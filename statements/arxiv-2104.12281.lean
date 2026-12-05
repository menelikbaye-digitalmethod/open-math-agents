import Mathlib

/-!
# Finite upper rank of finitely generated soluble groups

Conjecture A of Dan Segal, *On groups of finite upper rank*
(arXiv:2104.12281, pp. 1–2).

For a finite group Q the Prüfer rank is the maximum of the minimum
numbers of generators of its subgroups. Its sectional p-rank is the
same maximum restricted to p-subgroups, since every p-subgroup is
contained in a Sylow p-subgroup and Sylow p-subgroups are conjugate.

Source: https://arxiv.org/pdf/2104.12281
-/

namespace OMA.S_arxiv_2104_12281

/-- A finitely generated solvable group whose upper p-rank is finite
for each prime p has finite upper rank. -/
theorem main :
    ∀ (G : Type*) [Group G] [Group.FG G] [Group.IsSolvable G],
    (∀ p : ℕ, p.Prime → ∃ b : ℕ,
      ∀ (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (H : Subgroup (G ⧸ N)),
        IsPGroup p H → Group.rank H ≤ b) →
    ∃ r : ℕ, ∀ (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (H : Subgroup (G ⧸ N)),
      Group.rank H ≤ r := by
  sorry

end OMA.S_arxiv_2104_12281
