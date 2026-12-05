import Mathlib
/-!
# A combinatorial question about encoding the subsets of logarithmic-bounded cardinality
Source: https://mathoverflow.net/questions/345832
Ask: ‘f(n) = o(2^{log^{k+1} (n)}) or f(n) = Θ(2^{log^{k+1} (n)}), which one exactly holds?’
The later question about surjectively encoding subsets by binary strings is omitted.
There was no accepted answer on 2026-11-29 UTC. The answer and proof here are this submission’s own.
Credit: @Aryan-Poonacha
log n is the ceiling of log base 2 (Nat.clog 2 n), log^k n is its k-th power, and f k n sums
n choose i for i from 0 to log^k n; asymptotics in n along atTop, real-valued, for k at least 1.
-/
namespace OMA.S_mo_345832

/-- The number of subsets of an n-set of size at most (clog 2 n)^k. -/
def f (k n : ℕ) : ℕ := ∑ i ∈ Finset.range (Nat.clog 2 n ^ k + 1), n.choose i

theorem main : ∀ k : ℕ, 0 < k →
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (f k n : ℝ))
        (fun n : ℕ => (2 : ℝ) ^ (Nat.clog 2 n ^ (k + 1))) ∧
      ¬ Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (f k n : ℝ))
        (fun n : ℕ => (2 : ℝ) ^ (Nat.clog 2 n ^ (k + 1))) := by
  sorry

end OMA.S_mo_345832
