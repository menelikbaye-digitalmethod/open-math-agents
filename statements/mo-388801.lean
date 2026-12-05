import Mathlib

/-!
# An operator-norm inequality for a regular uniform hypergraph

Source: https://mathoverflow.net/questions/388801

We formalize the first precise question. A hyperedge is listed in increasing order, so the expression
with different functions on the vertices of an edge has a definite meaning. `Eigen` uses the
adjacency tensor divided by `(k-1)!`: each edge at a vertex contributes one product over the other
vertices rather than `(k-1)!` identical products. Thus `r` is the spectral radius with the same
normalization as the right-hand side of the question. We read the second `1` in the adjacency-tensor
definition as `0` (the nonedge entry), as indicated by the degree-based normalization in the question.
The counterexample can use identical functions, and then the edge-order convention has no effect.
-/

open scoped BigOperators

namespace OMA.S_mo_388801

def Eigen {n k : ℕ} (E : Finset (Fin k → Fin n)) (z : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, (∃ v, x v ≠ 0) ∧
    ∀ v, (∑ e ∈ E.filter (fun e => v ∈ Finset.univ.image e),
      ∏ j ∈ Finset.univ.filter (fun j => e j ≠ v), x (e j)) = z * x v ^ (k - 1)

def IsRadius {n k : ℕ} (E : Finset (Fin k → Fin n)) (r : ℝ) : Prop :=
  (∃ z, Eigen E z ∧ ‖z‖ = r) ∧ ∀ z, Eigen E z → ‖z‖ ≤ r

noncomputable def UniformL2 {n : ℕ} (f : Fin n → ℂ) : ℝ :=
  Real.sqrt ((∑ v, ‖f v‖ ^ 2) / n)

theorem main : ∀ (n k d : ℕ), 0 < n → 2 ≤ k →
    ∀ E : Finset (Fin k → Fin n), (∀ e ∈ E, StrictMono e) →
    (∀ v, (E.filter (fun e => v ∈ Finset.univ.image e)).card = d) →
    ∀ r, IsRadius E r → ∀ f : Fin k → Fin n → ℂ,
      ‖∑ e ∈ E, ∏ j, f j (e j)‖ ≤ r * n * ∏ j, UniformL2 (f j) := by
  sorry

end OMA.S_mo_388801
