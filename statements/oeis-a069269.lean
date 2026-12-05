import Mathlib

/-!
# OEIS A069269: second level generalization of the Catalan triangle

Source: https://oeis.org/A069269
Credit: Sudharsan Rajendiran

A069269 is the triangle `T(n, k) = C(n + 2k, k) * (n - k + 1) / (n + k + 1)`, `0 ≤ k ≤ n`. The OEIS
entry conjectures that, with offset 1 for `n` and `k`, `T(n, k)` is the number of permutations of
`[n]` that avoid the patterns 4-2-3-1 and 4-2-5-1-3 and for which the last ascent ends at position
`k` (`k = 1` if there are no ascents). We state: for `1 ≤ k ≤ n`, the number of such permutations
equals `T(n - 1, k - 1)`.

Conventions: permutations are `π : Equiv.Perm (Fin n)` (positions and values 0-indexed; patterns are
classical, so only relative order matters). `π` contains the pattern `pat : Fin m → ℕ` if there is a
strictly increasing `f : Fin m → Fin n` with `π (f i) < π (f j) ↔ pat i < pat j` for all `i, j`.
An ascent at 0-indexed position `i` (`π i < π (i+1)`) ends at 1-indexed position `i + 2`; the last
ascent end is the maximum of these, or 1 if there is none. `T` is computed in `ℚ`.
-/

namespace OMA.S_oeis_a069269

/-- `T(n, k) = C(n + 2k, k) * (n - k + 1) / (n + k + 1)`, in `ℚ`. -/
def T (n k : ℕ) : ℚ := (Nat.choose (n + 2 * k) k : ℚ) * ((n : ℚ) - k + 1) / ((n : ℚ) + k + 1)

/-- `π` contains the classical pattern `pat`. -/
def Contains {n m : ℕ} (π : Equiv.Perm (Fin n)) (pat : Fin m → ℕ) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j, (π (f i) < π (f j) ↔ pat i < pat j)

/-- The 1-indexed position where the last ascent of `π` ends (1 if there are no ascents). -/
def lastAscent {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  max 1 (((Finset.univ : Finset (Fin n)).filter fun i =>
    ∃ j : Fin n, j.val = i.val + 1 ∧ π i < π j).sup fun i => i.val + 2)

open Classical in
/-- The number of permutations of `[n]` avoiding 4231 and 42513 whose last ascent ends at `k`. -/
noncomputable def count (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
    ¬ Contains π ![4, 2, 3, 1] ∧ ¬ Contains π ![4, 2, 5, 1, 3] ∧ lastAscent π = k).card

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (count n k : ℚ) = T (n - 1) (k - 1) := by
  sorry

end OMA.S_oeis_a069269
