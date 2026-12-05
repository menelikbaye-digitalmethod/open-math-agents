import Mathlib

/-!
# A234322: percentage of 1's among the first n terms of the Kolakoski sequence

Source: https://oeis.org/A234322
Credit: @max-otc

Claim: a(n) = 50 for all sufficiently large n, where a(n) is the nearest integer to 100 * (number of 1's among the first n Kolakoski terms) / n.
Conventions: offset 1; the Kolakoski sequence A000002 is built as a list by appending runs. Nearest integer is computed as floor(100c/n + 1/2), so exact ties round up. The OEIS does not state a tie convention.
-/

namespace OMA.S_oeis_a234322

/-- One generation step: the state is (list, pointer). Append a run of length list[pointer],
with symbol alternating from the last element, then advance the pointer. -/
def stepState (p : List ℕ × ℕ) : List ℕ × ℕ :=
  (p.1 ++ List.replicate (p.1.getD p.2 1) (if p.1.getLast? = some 1 then 2 else 1), p.2 + 1)

/-- A prefix of the Kolakoski sequence after n steps, starting from [1,2,2] with pointer 2.
Its length is at least n+3. -/
def kolList (n : ℕ) : List ℕ := (stepState^[n] ([1, 2, 2], 2)).1

/-- Number of 1's among the first n Kolakoski terms (A156077). -/
def ones (n : ℕ) : ℕ := ((kolList n).take n).count 1

/-- A234322: nearest integer to 100 * ones(n) / n, with ties rounded up, i.e. floor((200c+n)/(2n)). -/
def a (n : ℕ) : ℕ := (200 * ones n + n) / (2 * n)

theorem main : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → a n = 50 := by
  sorry

end OMA.S_oeis_a234322
