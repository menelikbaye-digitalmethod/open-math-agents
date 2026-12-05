import Mathlib

/-!
# Hamiltonicity of connected bicirculants (conjecture)

Source: https://arxiv.org/abs/2504.16205
Credit: @max-otc

Conjecture: every connected bicirculant of valence at least 2 is hamiltonian, except the generalized Petersen graphs G(m,2) with m ≡ 5 (mod 6).
Conventions: a bicirculant is a simple graph on ZMod m × Fin 2 (m ≥ 1) invariant under (x,i) ↦ (x+1,i). It is regular of degree d ≥ 2 and connected. The exceptions are taken up to graph isomorphism.
Hamiltonian means there is a closed walk that is a Hamiltonian cycle.
Not stated here: the proved case (quartic, s = 2) is a special case of this conjecture.
-/

namespace OMA.S_arxiv_2504_16205

/-- Generalized Petersen graph G(m,2) on ZMod m × Fin 2: outer cycle (index 0), spokes, inner step 2 (index 1). -/
def GP2 (m : ℕ) : SimpleGraph (ZMod m × Fin 2) :=
  SimpleGraph.fromRel fun a b =>
    (a.2 = 0 ∧ b.2 = 0 ∧ b.1 = a.1 + 1) ∨
    (a.2 = 0 ∧ b.2 = 1 ∧ b.1 = a.1) ∨
    (a.2 = 1 ∧ b.2 = 1 ∧ b.1 = a.1 + 2)

theorem main : ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 2 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  sorry

end OMA.S_arxiv_2504_16205
