import Mathlib

/-!
The proposed five-lag recurrence for the literal maximum number of distinct nonempty palindromic subsequences of a binary word. Mahalingam and Pandoh (arXiv:2108.02729, Table 1) already give different small coefficients from the proposed generating function. This statement concerns the recurrence posed separately in the entry.

Source: https://oeis.org/A306473 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a306473

open Filter Topology
open scoped Classical

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def palindromes (w : List Bool) : ℕ :=
  (w.sublists.toFinset.filter (fun u => u ≠ [] ∧ u.reverse = u)).card

def maximum (n : ℕ) : ℤ := ((words n).toFinset.sup palindromes : ℕ)

theorem main : ∀ n : ℕ, 9 < n →
    maximum n = maximum (n-1) + maximum (n-2) - maximum (n-3) +
      maximum (n-4) - maximum (n-5) := by sorry

end OMA.S_oeis_a306473
