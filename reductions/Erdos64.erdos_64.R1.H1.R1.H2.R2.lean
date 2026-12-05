import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2
open SimpleGraph
open scoped BigOperators Classical
/-- Removing the root exposes an ordered sequence of bridgeless two-terminal blocks.
If a block has a dyadic cycle we are done. Otherwise every choice of terminal paths
can be joined through the root, paying one connecting edge per block plus one. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → ∀ r : V, G.degree r = 2 → (∀ v, v ≠ r → G.degree v = 3) →
    (∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    ∃ (t : ℕ) (_ : 0 < t) (m : Fin t → ℕ) (F : ∀ i, SimpleGraph (Fin (m i)))
      (_ : ∀ i, DecidableRel (F i).Adj) (a b : ∀ i, Fin (m i)),
      (∀ i, (F i).Connected ∧ (∀ ⦃u v⦄, (F i).Adj u v → ¬ (F i).IsBridge s(u,v)) ∧
        a i ≠ b i ∧ (F i).degree (a i) = 2 ∧ (F i).degree (b i) = 2 ∧
        ∀ v, v ≠ a i → v ≠ b i → (F i).degree v = 3) ∧
      ¬ (∃ (i : Fin t) (k : ℕ) (v : Fin (m i)) (c : (F i).Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∧
      (∀ (q j : ℕ), Odd q → q ≤ t + 1 → j < q →
        ∃ (p : ∀ i, (F i).Walk (a i) (b i)), (∀ i, (p i).IsPath) ∧
          (1 + t + ∑ i, (p i).length) % q = j) ∧
      ∀ (p : ∀ i, (F i).Walk (a i) (b i)), (∀ i, (p i).IsPath) →
        ∃ c : G.Walk r r, c.IsCycle ∧ c.length = 1 + t + ∑ i, (p i).length

/-- The remaining problem uses only two-terminal blocks and their path lengths. -/
def H2 : Prop :=
  ∀ (t : ℕ), 0 < t → ∀ (m : Fin t → ℕ) (F : ∀ i, SimpleGraph (Fin (m i)))
    [∀ i, DecidableRel (F i).Adj] (a b : ∀ i, Fin (m i)),
    (∀ i, (F i).Connected ∧ (∀ ⦃u v⦄, (F i).Adj u v → ¬ (F i).IsBridge s(u,v)) ∧
        a i ≠ b i ∧ (F i).degree (a i) = 2 ∧ (F i).degree (b i) = 2 ∧
        ∀ v, v ≠ a i → v ≠ b i → (F i).degree v = 3) →
    ¬ (∃ (i : Fin t) (k : ℕ) (v : Fin (m i)) (c : (F i).Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
    (∀ (q j : ℕ), Odd q → q ≤ t + 1 → j < q →
        ∃ (p : ∀ i, (F i).Walk (a i) (b i)), (∀ i, (p i).IsPath) ∧
          (1 + t + ∑ i, (p i).length) % q = j) →
    ∃ (k : ℕ) (p : ∀ i, (F i).Walk (a i) (b i)), (∀ i, (p i).IsPath) ∧ 2 ≤ k ∧ 1 + t + ∑ i, (p i).length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1.H2 := by
  intro decompose lengths V G fin adj conn r deg rest bridges
  classical
  rcases decompose V G conn r deg rest bridges with done | chain
  · exact done
  · obtain ⟨t, ht, m, F, dF, a, b, shape, avoid, residues, glue⟩ := chain
    obtain ⟨k, p, hp, hk, hs⟩ := @lengths t ht m F dF a b shape avoid residues
    obtain ⟨c, hc, eq⟩ := glue p hp
    exact ⟨k, r, c, hk, hc, eq.trans hs⟩
end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2
