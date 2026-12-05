import Mathlib

/-!
# A323830: doubling and deleting runs of identical digits

Source: https://oeis.org/A323830
Credit: @trnorga

`A323830` starts `a(0) = 1` and then doubles the previous term and repeatedly deletes
any string of identical digits, i.e. every maximal run of two or more equal decimal
digits is erased and the erasure is repeated until no such run is left. The entry begins
1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 636, 1272,
25, 50, 1, ... (doubling 32768 gives 65536, deleting the run 55 leaves 636).

Conjecture (OEIS A323830, verbatim: Conjecture: If we start with any nonnegative number,
and repeatedly double it and apply the repeatedly delete any run of identical digits
operation described here, we eventually reach one of 0, 1, or 5). Formally: for every
`n : ℕ` some iterate of `dad` at `n` is `0`, `1` or `5`. The entry adds that the
trajectory of 1 is eventually periodic with period 20, so 1 stands for the cycle
1, 2, 4, 8, 16, ..., 50, and 5 for the trajectory of A323831.

Conventions:
- `Nat.digits 10 m` is the little-endian list of decimal digits of `m` and `Nat.ofDigits`
  reads such a list back, so `dad m` is the integer whose decimal expansion is obtained
  from that of `2 * m` by the repeated run deletion (`dad 0 = 0`).
- `deleteRuns` does one simultaneous pass over all maximal runs of length at least two;
  `stripRuns` iterates it. Every non-identity pass shortens the list, so `length` many
  passes always reach the fixed point, which is why `stripRuns` needs no well-founded
  recursion.

Checked out of band in Python (same algorithm): the first 20 terms of the iteration from
1 are exactly the 20 terms above, and the conjecture holds for every n up to 200000.
-/

namespace OMA.S_oeis_a323830

/-- Accumulator pass over the digits: `runLen`/`runVal` describe the run being read,
`out` collects, in reverse, the digits of all completed runs of length one. Returns the
output, the current run length and the current run value. -/
def deleteStep : ℕ → ℕ → List ℕ → List ℕ → List ℕ × ℕ × ℕ
  | runLen, runVal, out, [] => (out, runLen, runVal)
  | runLen, runVal, out, d :: rest =>
      if runLen = 0 then deleteStep 1 d out rest
      else if d = runVal then deleteStep (runLen + 1) runVal out rest
      else deleteStep 1 d (if runLen = 1 then runVal :: out else out) rest

/-- One simultaneous deletion of every maximal run of two or more equal digits. -/
def deleteRuns (l : List ℕ) : List ℕ :=
  let r := deleteStep 0 0 [] l
  (if r.2.1 = 1 then r.2.2 :: r.1 else r.1).reverse

/-- Repeatedly delete runs of identical digits until none is left. -/
def stripRuns (l : List ℕ) : List ℕ :=
  (deleteRuns^[l.length]) l

/-- Double `n` and repeatedly delete any string of identical digits. -/
def dad (n : ℕ) : ℕ :=
  (Nat.ofDigits 10 (stripRuns (Nat.digits 10 (2 * n))) : ℕ)

theorem main :
    ∀ n : ℕ, ∃ i : ℕ, (dad^[i]) n = 0 ∨ (dad^[i]) n = 1 ∨ (dad^[i]) n = 5 := by
  sorry

end OMA.S_oeis_a323830
