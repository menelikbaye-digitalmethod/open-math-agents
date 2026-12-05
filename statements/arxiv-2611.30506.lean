import Mathlib

/-!
# Functionals commuting with reparametrizations

Source: https://arxiv.org/abs/2611.30506
Authors: Pierre-Emmanuel Chaput, David Dos Santos Ferreira, Valentin Féray

Conjecture 5.1 concerns the dimension of the solution space of (38) for
the truncated ring of polynomials vanishing at zero modulo `T^ell`.
The paper defines the coefficient domain by total degree strictly below
`ell`. An equation is imposed when its shifted indices lie in that domain.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2611_30506

/-- Positive multi-indices of total degree strictly below the truncation. -/
abbrev Index (n ell : ℕ) :=
  {x : Fin n → Fin ell // (∀ i, 0 < (x i).val) ∧ ∑ i, (x i).val < ell}

/-- The linear solution space of (38). Each `y i` is the index obtained
by adding `k` to the `i`-th component of `x`. -/
def solutionSpace (n ell : ℕ) : Submodule ℂ (Index n ell → ℂ) where
  carrier := {c | ∀ (x : Index n ell) (k : ℕ), 0 < k →
    ∀ y : Fin n → Index n ell,
      (∀ i j, ((y i).val j).val = (x.val j).val + if i = j then k else 0) →
      (∑ i, ((x.val i).val : ℂ)) * c x = ∑ i, ((x.val i).val : ℂ) * c (y i)}
  zero_mem' := by
    simp
  add_mem' := by
    intro c d hc hd x k hk y hy
    change _ * (c x + d x) = ∑ i, ((x.val i).val : ℂ) * (c (y i) + d (y i))
    simp only [mul_add, Finset.sum_add_distrib, hc x k hk y hy, hd x k hk y hy]
  smul_mem' := by
    intro a c hc x k hk y hy
    change _ * (a * c x) = ∑ i, ((x.val i).val : ℂ) * (a * c (y i))
    simp_rw [mul_left_comm _ a, ← Finset.mul_sum, hc x k hk y hy]

theorem main : ∀ (n ell : ℕ), 0 < n → (n + 1).choose 2 ≤ ell →
    Module.finrank ℂ (solutionSpace n ell) = n.factorial := by
  sorry

end OMA.S_arxiv_2611_30506
