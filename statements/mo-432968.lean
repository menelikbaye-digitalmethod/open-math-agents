import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Largest surviving degrees under degree-proportional sampling from a tree

Source: https://mathoverflow.net/questions/432968
Credit: @davidNbreslauer

The question asks for the maximum expected sum of the largest m degrees left
after q successive draws, or a significant asymptotic upper bound. The theorem
gives a bound uniform over all trees. For n ≥ 2 the positive integer sequences
of sum 2(n−1) are exactly the labelled tree degree sequences (Prüfer codes).
The original degrees stay fixed when vertices are sampled.
-/
namespace OMA.S_mo_432968

/-- Sum of the largest m degrees among the remaining vertices when at least m remain. -/
def topDegrees {n : ℕ} (d : Fin n → ℕ) (m : ℕ) (s : Finset (Fin n)) : ℕ :=
  (s.powersetCard m).sup fun u => ∑ i ∈ u, d i

/-- Expected terminal payoff for successive sampling without replacement.
Each remaining vertex is selected with its original degree divided by the
total original degree of the remaining vertices. -/
noncomputable def expected {n : ℕ} (d : Fin n → ℕ) (f : Finset (Fin n) → ℝ) :
    ℕ → Finset (Fin n) → ℝ
  | 0, s => f s
  | q+1, s => if s = ∅ then f ∅ else
      ∑ i ∈ s, ((d i : ℝ) / (∑ j ∈ s, (d j : ℝ))) * expected d f q (s.erase i)

theorem main :
    ∀ (n q m : ℕ) (d : Fin n → ℕ), 2 ≤ n → 0 < m → q + m ≤ n →
    (∀ i, 0 < d i) → (∑ i, d i = 2*(n-1)) →
    let S : ℝ := 2*((n:ℝ)-1)
    let E := expected d (fun s => topDegrees d m s) q Finset.univ
    (∀ L : ℝ, 0 ≤ L → E ≤ m*L + S*Real.exp (-(q:ℝ)*L/S)) ∧
      (m ≤ q → E ≤ (S*m/q) * (1 + Real.log ((q:ℝ)/m))) := by
  sorry
end OMA.S_mo_432968
