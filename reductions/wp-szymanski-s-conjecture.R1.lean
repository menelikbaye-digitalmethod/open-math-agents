import OMAStatements.S_wp_szymanski_s_conjecture

-- Reduction wp-szymanski-s-conjecture.R1 of Szymanski's conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Szymanski's conjecture: split by the dimension of the hypercube

* `n = 0` is proved in this file: the cube is a single vertex, every permutation fixes it, and
  the empty walk routes it.
* `H1` is the range `1 ≤ n ≤ 3`, the small cubes treated in Szymanski's paper (1989). For each
  such `n` this is a finite statement about the `2 ^ n` vertices.
* `H2` is `n ≥ 4`, which contains the open part of the conjecture.

The hypotheses are independent: a routing in one dimension says nothing about another.
-/

namespace OMA.R_wp_szymanski_s_conjecture_R1

open OMA.S_wp_szymanski_s_conjecture

/-- Dimensions one, two and three. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ σ : Equiv.Perm (Fin n → Bool), IsRoutable n σ

/-- Dimensions four and above. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ σ : Equiv.Perm (Fin n → Bool), IsRoutable n σ

/-- Dimension zero: one vertex, routed by the empty walk. -/
lemma n_zero (σ : Equiv.Perm (Fin 0 → Bool)) : IsRoutable 0 σ := by
  refine ⟨fun v => (SimpleGraph.Walk.nil : (hypercube 0).Walk v v).copy rfl
    (Subsingleton.elim _ _), ?_⟩
  intro u v huv
  exact absurd (Subsingleton.elim u v) huv

theorem main : H1 → H2 → type_of% @OMA.S_wp_szymanski_s_conjecture.main := by
  intro h1 h2 n σ
  have hcases : n = 0 ∨ (1 ≤ n ∧ n ≤ 3) ∨ 4 ≤ n := by omega
  rcases hcases with rfl | ⟨h, h'⟩ | h4
  · exact n_zero σ
  · exact h1 n h h' σ
  · exact h2 n h4 σ

end OMA.R_wp_szymanski_s_conjecture_R1
