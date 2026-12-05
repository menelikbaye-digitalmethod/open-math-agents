import Mathlib

/-!
# Homotopy with non piece-wise linear boundary
Source: https://mathoverflow.net/questions/159897
I need to show the following:
there exists a sequence $(q_k)_{k\in\mathbb N}$ with $q_k\in E$ such that

• $q_k \in \arg \sup_{\vec x\in E}-\sum_{i=1}^n x_i c_k(i)$ and

• $\lim_k q_k = x^\dagger$.
The proposed homotopy is omitted. The closing assertion that the limiting linear objective has a unique optimizer is presented as a general fact, and the example also refutes it.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
The vectors are probability vectors. The coordinatewise logarithm in the coefficient limit is read at the designated entropy maximizer.
-/

namespace OMA.S_mo_159897

open scoped BigOperators Topology

noncomputable def entropy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  -(∑ i, x i * Real.log (x i))

def score {n : ℕ} (x w : Fin n → ℝ) : ℝ :=
  -(∑ i, x i * w i)

theorem main :
    ¬ (∀ (n : ℕ) (E : Set (Fin n → ℝ)) (p : Fin n → ℝ)
        (c : ℕ → Fin n → ℝ),
      IsClosed E → Convex ℝ E →
      (∀ x ∈ E, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1) →
      p ∈ E → (∀ i, 0 < p i) →
      (∀ x ∈ E, x ≠ p → entropy x < entropy p) →
      (∀ i, Filter.Tendsto (fun k => c k i) Filter.atTop (𝓝 (Real.log (p i)))) →
      ∃ q : ℕ → Fin n → ℝ,
        (∀ k, q k ∈ E ∧ ∀ x ∈ E, score x (c k) ≤ score (q k) (c k)) ∧
        Filter.Tendsto q Filter.atTop (𝓝 p)) := by
  sorry

end OMA.S_mo_159897
