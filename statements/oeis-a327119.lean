import Mathlib

/-!
# A327119: the divisor-swap sequence, and A327420 with its pairs reversed

Source: https://oeis.org/A327119
Credit: @kristianstoyl

Name of A327119 (offset 1): "Sequence obtained by swapping each (k*(2n))-th
element of the nonnegative integers with the (k*(2n+1))-th element, for all
k>0 in ascending order, omitting the first term."

Conjecture (Jon Maiga, May 31 2021, in the formula section of A327119):
"a(n) = A004442(A327420(n)) (conjectured)."

Definitions used here.

* `move k p` is the position that stage k exchanges with position p
  (positions are numbered from 0): if k divides p, it is p + k when p / k is
  even and p - k when p / k is odd; otherwise it is p itself. In the odd case
  p >= k, so the natural subtraction never truncates.
* `stage K p` is the entry at position p after the swaps for k = 1, ..., K have
  been carried out on 0, 1, 2, 3, ...; so `stage 0 p = p` and
  `stage (K+1) p = stage K (move (K+1) p)`. This reproduces the three stages
  displayed in the entry: 1,0,3,2,5,4,... then 3,0,1,2,7,4,5,6,11,8,9,... then
  2,0,1,3,7,4,8,6,11,5,9,...
* A327119: `a n = stage n n` for n >= 1. A stage k > n only moves positions
  that are multiples of k, and n >= 1 is not one of them, so position n is
  final after stage n ("No swaps for k>n will affect this term" in the entry);
  position 0 never settles, which is why the entry omits it.
* A327420 (offset 0), from its own entry: s(n+2) = n+1,
  s(k) = s(k+1) + divsign(s(k+1), k) for k = n+1 down to 2, and the value is
  s(2), where divsign(s, k) = 0 if k does not divide s, k if s/k is even and
  -k if s/k is odd. `down k s` carries out the steps k, k-1, ..., 2 on s, and
  `A327420 n = down (n+1) (n+1)`.
* A004442 (offset 0): n + (-1)^n, the natural numbers with pairs reversed.

Offsets. A327119 has offset 1 and A327420 has offset 0, and the conjectured
line compares the two term lists entry by entry: the first term a(1) = 0 of
A327119 goes with the first term A327420(0) = 1, and A004442(1) = 0. So the
statement below is a(n) = A004442(A327420(n-1)) for all n >= 1. (Read with
the same index n on both sides the line already fails at n = 1, since
A327420(1) = 0 and A004442(0) = 1.)

Data check: `a 1, ..., a 67` equal the 67 terms listed in A327119, and
`A327420 0, ..., A327420 66` equal the 67 terms listed in A327420.
-/

namespace OMA.S_oeis_a327119

/-- The position exchanged with position `p` at stage `k`. -/
def move (k p : ℕ) : ℕ :=
  if k ∣ p then (if (p / k) % 2 = 0 then p + k else p - k) else p

/-- Entry at position `p` after the swaps for `k = 1, ..., K`. -/
def stage : ℕ → ℕ → ℕ
  | 0, p => p
  | K + 1, p => stage K (move (K + 1) p)

/-- A327119 (offset 1). -/
def a (n : ℕ) : ℕ := stage n n

/-- Apply the steps `k, k-1, ..., 2` of A327420 to the running sum `s`. -/
def down : ℕ → ℕ → ℕ
  | 0, s => s
  | 1, s => s
  | k + 2, s => down (k + 1) (move (k + 2) s)

/-- A327420 (offset 0). -/
def A327420 (n : ℕ) : ℕ := down (n + 1) (n + 1)

/-- A004442 (offset 0): `n + (-1)^n`. -/
def A004442 (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem main : ∀ n : ℕ, 1 ≤ n → a n = A004442 (A327420 (n - 1)) := by
  sorry

end OMA.S_oeis_a327119
