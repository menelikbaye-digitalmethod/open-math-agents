import OMAStatements.S_arxiv_2302_05784

-- Reduction arxiv-2302.05784.R1 of Tarnauceanu's conjecture on edges of cyclic subgroup graphs
-- Credit: Opus research team (Left to Solve), claude-opus-5-5
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture (arXiv:2302.05784, after Thm 1.1; Arch. Math. 120 (2023) 349–353) says that a finite
-- group G of even order n has |E(C(G)*)| ≥ |E(C(Z_n)*)|. It splits on nilpotency:
--
-- * H1 (nilpotent groups, known): Thm 1.1 of arXiv:2302.05784: if G is nilpotent or n is odd, then
--   |E(C(G)*)| ≥ |E(C(Z_n)*)|, with equality only for G ≅ Z_n. The proof goes through the Sylow
--   decomposition and |E(C(G)*)| = Σ_{a ∈ G} ω(o(a))/φ(o(a)) (Lemma 2.2).
-- * H2 (non-nilpotent groups of even order): the open part. It is tight on an infinite family:
--   A_4 and Z_3 ⋊ Z_{2^k} (inversion), k ≥ 1, attain equality.

namespace OMA.R_arxiv_2302_05784_R1

open OMA.S_arxiv_2302_05784

/-- Nilpotent groups of even order (arXiv:2302.05784, Thm 1.1). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsNilpotent G → Even (Nat.card G) →
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G

/-- Non-nilpotent groups of even order (open). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsNilpotent G → Even (Nat.card G) →
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2302_05784.main := by
  intro h1 h2 G _ _ hG
  by_cases hn : Group.IsNilpotent G
  · exact h1 G hn hG
  · exact h2 G hn hG

end OMA.R_arxiv_2302_05784_R1
