import Mathlib

/-!
# Expected Laplacians and expected ordered eigenvalues

Source: https://mathoverflow.net/questions/360365

The Laplacian of the expected adjacency matrix is the expected Laplacian,
and in the Erdős–Rényi model it is p(nI − J). The ordered eigenvalues do
not average in the same way. For three vertices they can be computed
exactly by the number of edges, giving 0, 3p², and 6p − 3p² in expectation.
-/

open Matrix

namespace OMA.S_mo_360365

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def laplace {n : ℕ} (A : Mat n) : Mat n :=
  diagonal (fun i => ∑ j, A i j) - A

def ones (n : ℕ) : Mat n := fun _ _ => 1

abbrev Edges := Bool × Bool × Bool

def edge (b : Bool) : ℝ := if b then 1 else 0

def adjThree (e : Edges) : Mat 3 :=
  !![0, edge e.1, edge e.2.1;
    edge e.1, 0, edge e.2.2;
    edge e.2.1, edge e.2.2, 0]

def count (e : Edges) : ℕ :=
  e.1.toNat + e.2.1.toNat + e.2.2.toNat

def middle (e : Edges) : ℝ :=
  if count e = 3 then 3 else if count e = 2 then 1 else 0

def largest (e : Edges) : ℝ :=
  if count e ≥ 2 then 3 else if count e = 1 then 2 else 0

def weight (p : ℝ) (e : Edges) : ℝ :=
  (if e.1 then p else 1 - p) *
  (if e.2.1 then p else 1 - p) *
  (if e.2.2 then p else 1 - p)

theorem main :
    (∀ (n : ℕ) (S : Type*) [Fintype S] (A : S → Mat n) (w : S → ℝ) (p : ℝ),
      (∀ i j, (∑ s, w s * A s i j) = if i = j then 0 else p) →
      (∑ s, w s • laplace (A s)) = p • ((n : ℝ) • (1 : Mat n) - ones n)) ∧
    (∀ (e : Edges) (t : ℝ), 0 ≤ middle e ∧ middle e ≤ largest e ∧
      (t • 1 - laplace (adjThree e)).det = t * (t - middle e) * (t - largest e)) ∧
    (∀ p : ℝ, (∑ e : Edges, weight p e * middle e) = 3 * p ^ 2 ∧
      (∑ e : Edges, weight p e * largest e) = 6 * p - 3 * p ^ 2 ∧
      ∀ t : ℝ, (t • 1 - ∑ e : Edges, weight p e • laplace (adjThree e)).det =
        t * (t - 3 * p) ^ 2) := by
  sorry

end OMA.S_mo_360365
