import Mathlib

/-!
# The fixed points of A209861 are closed under A054429 (OEIS A209860)

Source: https://oeis.org/A209860
Credit: @kristianstoyl

A209860 (Antti Karttunen, Mar 24 2012; offset 0; 0, 1, ..., 10, 13, ..., 18, 29, ..., 34, 61,
62, 63, ...): "Fixed points of permutation A209861/A209862", i.e. "Those i, for which
A209861(i)=i".

The conjecture (comment in A209860):
"Conjecture: for every a(n), also A054429(a(n)) is in the sequence. Conversely, if i is not in
the sequence, then neither is A054429(i)."

Conventions.
* A054429 (offset 1) lists each block `2^k, ..., 2^(k+1) - 1` in reverse order:
  `A054429(2^k + x) = 2^k + (2^k - 1 - x)` for `0 ≤ x < 2^k`. Every positive integer is `2^k + x`
  for exactly one such pair, so the statement quantifies over `k` and `x : Fin (2^k)`;
  `reversed x` is `2^k - 1 - x`. The term `a(0) = 0` is left out, as A054429 has no term of
  index 0.
* A209861 is "Permutation of nonnegative integers which maps A209641 to A209642", with
  `A209861(n) = A209640(A209642(n))`. We use the same model of it as the statement of oeis-a209861
  in this repository: for `i = 2^k + x`, the binary code A209642(i) is built from the bits of `x`
  read from the least significant one (a bit 0 appends `01` to the current code, a bit 1 puts a
  `1` in front of it and a `0` behind it, and the leading 1 of `i` gives the outermost `1...0`),
  this is `treeCode`; all codes of the block have the same length, so the position of the code in
  the increasing list A209641 is `2^k` plus the number of codes of the block that are smaller,
  this is `output x = A209861(2^k + x)`.
* Both parts of the conjecture together say: `i` is a fixed point of A209861 if and only if
  `A054429(i)` is one.

Checked: `output` reproduces the DATA of A209861 for all `1 ≤ i < 64` (0, 1, 2, 3, 4, 5, 6, 7,
8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 21, 19, 22, 24, 27, 20, 23, ...; all 26 listed terms)
and the fixed points `i < 64` are exactly the positive terms of the DATA of A209860.
-/

namespace OMA.S_oeis_a209860

/-- Update of the code for one input bit: a bit 1 wraps the code in `1 ... 0`, a bit 0 appends
`01`. -/
def putBit (s : List Bool) (b : Bool) : List Bool :=
  if b then true::(s++[false]) else s++[false,true]

/-- The binary code A209642(2^k + x), most significant bit first, for the bits `w` of `x` (least
significant first). -/
def treeCode (w : List Bool) : List Bool := true::(w.foldl putBit [] ++ [false])

/-- The `k` low bits of `x`. -/
def bits {k : ℕ} (x : Fin (2^k)) : Fin k → Bool := fun i => x.val.testBit i.val

/-- The number of codes of the block that are smaller than the code of `f`. -/
def rowRank {k : ℕ} (f : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun u : Fin k → Bool => treeCode (List.ofFn u) < treeCode (List.ofFn f))).card

/-- `A209861(2^k + x)`. -/
def output {k : ℕ} (x : Fin (2^k)) := 2^k+rowRank (bits x)

/-- `A054429(2^k + x) = 2^k + reversed x`. -/
def reversed {k : ℕ} (x : Fin (2^k)) : Fin (2^k) := ⟨2^k-(x.val+1),by have := x.isLt; omega⟩

/-- The conjecture: `2^k + x` is a fixed point of A209861 if and only if its image under A054429
is a fixed point. -/
theorem main : ∀ k : ℕ, ∀ x : Fin (2^k),
    (output x = 2^k+x.val ↔ output (reversed x) = 2^k+(reversed x).val) := by
  sorry

end OMA.S_oeis_a209860
