import Mathlib

/-!
# The complementarity spectrum does not determine a digraph

Source: Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan,
https://arxiv.org/abs/2110.03812, Abstract and Theorem 5.3(1).

The spectral parameter may agree for two nonisomorphic digraphs of the
same order. We use the defining inequalities and orthogonality condition
for the adjacency matrix.
-/

namespace OMA.S_arxiv_2110_03812

abbrev Digraph (n : ℕ) := Fin n → Fin n → Bool

def rowSlack {n : ℕ} (D : Digraph n) (lam : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, if D i j then x j else 0) - lam * x i

def spectrum {n : ℕ} (D : Digraph n) : Set ℝ :=
  {lam | ∃ x : Fin n → ℝ, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧
    (∀ i, 0 ≤ rowSlack D lam x i) ∧ ∑ i, x i * rowSlack D lam x i = 0}

theorem main :
    ∃ (n : ℕ) (D E : Digraph n),
      (∀ i, D i i = false) ∧ (∀ i, E i i = false) ∧
      (¬ ∃ e : Equiv.Perm (Fin n), ∀ i j, D i j = E (e i) (e j)) ∧
      spectrum D = spectrum E := by
  sorry

end OMA.S_arxiv_2110_03812
