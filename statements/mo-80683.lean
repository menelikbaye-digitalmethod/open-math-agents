import Mathlib

/-!
# Sequence of graphs with small lambda_1 (the smallest nonzero eigenvalue of a regular finite graph)

Source: https://mathoverflow.net/questions/80683
Credit: @xor2k

The question (part 1, quoted from the post):

  The combinatorial laplacian on a finite graph G can be defined as Delta: C^G -> C^G sending
  the function f:G -> C to (Delta f)(v) = sum_{v' ~ v} ( f(v)-f(v') ) where v' ~ v means that
  v' is a neighbour of v.
  Let lambda_1 be the smallest non-zero eigenvalue of Delta.
  Question: is there a sequence of connected k-regular graphs G_n=(V_n,E_n), k>2 such that
  |V_n| -> infinity and
  1- lambda_1(G_n) = O(|V_n|^{-2})? how small could the constant be?

Stated here: the yes/no part of item 1, with answer yes, for every degree k > 2.

Reading choices:
* Graphs are finite simple graphs; the vertex set of the i-th graph is Fin (n i), so
  |V_i| = n i. Connected and k-regular are Mathlib's SimpleGraph.Connected and
  SimpleGraph.IsRegularOfDegree.
* The combinatorial Laplacian is Mathlib's SimpleGraph.lapMatrix (degree matrix minus
  adjacency matrix), whose action on a function f is exactly
  (Delta f)(v) = sum over neighbours v' of v of (f(v) - f(v')).
  We take it over the reals: it is a real symmetric matrix, so its complex eigenvalues are
  real and coincide with its real eigenvalues.
* lambda_1(G) is the smallest non-zero eigenvalue, encoded by IsLambdaOne G l: l is a
  non-zero eigenvalue and l is at most every non-zero eigenvalue.
* k > 2 is read as: for each fixed degree k > 2 there is such a sequence (this implies the
  reading where only some k > 2 is required).
* |V_n| -> infinity is Filter.Tendsto n atTop atTop, and O(|V_n|^{-2}) is Mathlib's
  Asymptotics.IsBigO along atTop, compared with 1 / (n i)^2.
* Not stated: the question how small the constant could be, and item 2 of the post
  (whether 2k lambda_1 / h^2 tends to 1), nor the closing remarks on stronger hypotheses.

The source is taken from a dump of the site that ends in April 2024; it contains no answers to
this question, and later answers were not available. No accepted answer settles it.
-/

namespace OMA.S_mo_80683

open Filter Asymptotics

/-- The combinatorial Laplacian of a graph on Fin n, as a real matrix. -/
noncomputable def lap {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact G.lapMatrix ℝ

/-- G is k-regular. -/
def Regular {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop := by
  classical
  exact G.IsRegularOfDegree k

/-- l is the smallest non-zero eigenvalue of the Laplacian of G. -/
def IsLambdaOne {n : ℕ} (G : SimpleGraph (Fin n)) (l : ℝ) : Prop :=
  l ≠ 0 ∧ Module.End.HasEigenvalue (lap G).mulVecLin l ∧
    ∀ m : ℝ, m ≠ 0 → Module.End.HasEigenvalue (lap G).mulVecLin m → l ≤ m

theorem main :
    ∀ k : ℕ, 2 < k →
      ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (lam : ℕ → ℝ),
        Tendsto n atTop atTop ∧
        (∀ i, (G i).Connected ∧ Regular (G i) k ∧ IsLambdaOne (G i) (lam i)) ∧
        lam =O[atTop] (fun i => 1 / ((n i : ℝ) ^ 2)) := by
  sorry

end OMA.S_mo_80683
