import Mathlib

/-!
# OEIS A255264: Ulam-Warburton cell counts after A048645(n) generations

Source: https://oeis.org/A255264
Credit: Sudharsan Rajendiran

A255264(n) (offset 1) is A147562(A048645(n)): the total number of ON cells in the Ulam-Warburton
two-dimensional cellular automaton after A048645(n) generations, where A048645 lists the positive
integers with one or two 1-bits in binary. Jon Maiga conjectured (Dec 17 2021) that
a(n) = A032925(A209492(n-1)), where A032925 (offset 1) lists the numbers whose base-4 digits all lie
in {1, 2}, and A209492 (offset 0) is a(0) = 1 and, for n >= 1, with k = floor((1 + sqrt(8n-7))/2) and
m = n - (k^2 - k + 2)/2, a(n) = 2^k + 2^(m+1) - 1. We state Maiga's conjecture. (The other conjectures
of the entry compare with further automata and are not stated here.)

Conventions: cells are ℤ × ℤ with the 4 orthogonal neighbors; `gen g` is the set of ON cells at
generation g + 1 (so `gen 0` is the single ON cell at the origin, and A147562(n) = card (gen (n-1)) for
n >= 1); ON cells stay ON, and an OFF cell turns ON when it has exactly one ON neighbor. In A209492,
k = floor((1 + sqrt(8n-7))/2) is computed as (1 + Nat.sqrt (8n-7))/2 with floor division, which agrees
since floor((1 + x)/2) = floor((1 + floor x)/2) for real x >= 0; k^2 - k is even, so the halving is exact.
Sequences listed by a property are indexed with `Nat.nth` (0-indexed), shifted for offset 1.
-/

namespace OMA.S_oeis_a255264

/-- The 4 orthogonal neighbors of a cell. -/
def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {c + (1, 0), c + (-1, 0), c + (0, 1), c + (0, -1)}

/-- `gen g`: the ON cells at generation g + 1 of the Ulam-Warburton automaton (A147562). -/
def gen : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | g + 1 =>
    gen g ∪ ((gen g).biUnion nbrs).filter
      (fun c => c ∉ gen g ∧ ((nbrs c).filter (fun d => d ∈ gen g)).card = 1)

/-- A147562(n): the number of ON cells after n generations (n >= 1). -/
def uw (n : ℕ) : ℕ := (gen (n - 1)).card

/-- A048645(n) (offset 1): the n-th positive integer with one or two 1-bits in binary. -/
noncomputable def A048645 (n : ℕ) : ℕ :=
  Nat.nth (fun k => (Nat.digits 2 k).count 1 = 1 ∨ (Nat.digits 2 k).count 1 = 2) (n - 1)

/-- A255264(n) = A147562(A048645(n)) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := uw (A048645 n)

/-- A032925(n) (offset 1): the n-th positive integer whose base-4 digits all lie in {1, 2}. -/
noncomputable def A032925 (n : ℕ) : ℕ :=
  Nat.nth (fun m => 0 < m ∧ ∀ d ∈ Nat.digits 4 m, d = 1 ∨ d = 2) (n - 1)

/-- A209492(n) (offset 0): 1 for n = 0, else 2^k + 2^(m+1) - 1 with
k = floor((1 + sqrt(8n-7))/2) and m = n - (k^2 - k + 2)/2. -/
def A209492 (n : ℕ) : ℕ :=
  if n = 0 then 1 else
    let k := (1 + Nat.sqrt (8 * n - 7)) / 2
    let m := n - (k ^ 2 - k + 2) / 2
    2 ^ k + 2 ^ (m + 1) - 1

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A032925 (A209492 (n - 1)) := by
  sorry

end OMA.S_oeis_a255264
