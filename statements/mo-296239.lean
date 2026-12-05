import Mathlib

/-!
MathOverflow 296239. Expected length of a random path in a graph.
https://mathoverflow.net/questions/296239
Credit: @marcusbuffett

Count vertices, including the starting vertex, as in the three-vertex
example. At each step choose from all neighbors. A repeat ends the path;
an isolated vertex ends it immediately. The polynomial is the length
distribution with a finite step budget: its coefficient of X^j is the
probability of length j. Its derivative at one gives the mean. The scalar
recursion can be memoized by visited set and current vertex; in a finite
graph the answer stabilizes after at most |V| allowed steps.
-/
namespace OMA.S_mo_296239
open Polynomial
open scoped ENNReal
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

noncomputable def pgf : ℕ → Finset V → V → Polynomial ℝ
  | 0, _, _ => X
  | t+1, S, v => X * (1 + ∑ u ∈ G.neighborFinset v \ S,
      C (G.degree v : ℝ)⁻¹ * (pgf t (insert u S) u - 1))

noncomputable def visits : ℕ → Finset V → V → ℝ
  | 0, _, _ => 1
  | t+1, S, v => 1 + ∑ u ∈ G.neighborFinset v \ S,
      (G.degree v : ℝ)⁻¹ * visits t (insert u S) u

-- Probability that the next k moves all avoid previously visited vertices.
noncomputable def survival : ℕ → Finset V → V → ℝ
  | 0, _, _ => 1
  | k+1, S, v => ∑ u ∈ G.neighborFinset v \ S,
      (G.degree v : ℝ)⁻¹ * survival k (insert u S) u

theorem main : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite],
    (∀ (t : ℕ) (S : Finset V) (v : V), (pgf G t S v).eval 1 = 1 ∧
      (pgf G t S v).derivative.eval 1 = visits G t S v) ∧
    (∀ v : V, (⨆ t : ℕ, ENNReal.ofReal ((pgf G t {v} v).derivative.eval 1)) =
      ∑' k : ℕ, ENNReal.ofReal (survival G k {v} v)) ∧
    ∀ [Fintype V], ∀ t, Fintype.card V ≤ t →
      (∀ v, (pgf G t {v} v).derivative.eval 1 = visits G (Fintype.card V) {v} v) ∧
      (C (Fintype.card V : ℝ)⁻¹ * ∑ v, pgf G t {v} v).derivative.eval 1 =
        (Fintype.card V : ℝ)⁻¹ * ∑ v, visits G (Fintype.card V) {v} v := by sorry
end OMA.S_mo_296239
