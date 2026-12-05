import Mathlib

namespace OMA.S_oeis_a344186

open Finset

/-- Polynomial long-division remainder on binary coefficient masks.
An XOR is subtraction in GF(2), after aligning the leading terms. -/
def remainder (r d : ℕ) : ℕ → ℕ
  | 0 => r
  | fuel + 1 =>
    if r.log2 < d.log2 then r
    else remainder (r ^^^ (d <<< (r.log2 - d.log2))) d fuel

/-- Irreducibility of a degree-n binary polynomial, by testing every
monic nonconstant proper-degree divisor. -/
def irreducibleMask (n bits : ℕ) : Bool :=
  (List.range (2 ^ n)).all fun d =>
    d < 2 || remainder bits d (n + 1) != 0

def weight (bits : ℕ) : ℕ := (Nat.digits 2 bits).count 1

/-- Search the masks in numeric order, replacing the current mask only
when a strictly lower weight is found. This implements A344142's
minimum-weight and then lexicographic order at degree n. -/
def best (n : ℕ) : ℕ :=
  ((List.range (2 ^ n)).map (2 ^ n + ·)).foldl (fun old bits =>
    if irreducibleMask n bits && (old = 0 || weight bits < weight old)
    then bits else old) 0

/-- A344186 drops the leading term from A344142. -/
def term (n : ℕ) : ℕ := best n - 2 ^ n

/-- Evaluate the product P_m at x, using the nonzero binary digits of m. -/
def productAt (m x : ℕ) : ℕ :=
  ∏ i ∈ range (m.log2 + 1), if m.testBit i then 1 + x ^ (2 ^ i) else 1

/-- The separate conjecture that no term equals P_m(2^k) for odd k. -/
theorem main : ∀ n m k : ℕ, 0 < n → 0 < m → Odd k →
    term n ≠ productAt m (2 ^ k) := by
  sorry

end OMA.S_oeis_a344186
