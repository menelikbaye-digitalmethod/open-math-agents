import Mathlib

/-!
# Exact strong-liar counts for odd composites below 256

Source: https://math.stackexchange.com/questions/1804411
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question asks for an independent computation for the stated one-base
Miller–Rabin test. We exhaustively count pairs (n,a) in the eight-bit range,
with n odd composite, 3 < n < 256, and 1 < a < n. Each counted pair passes
either of the two congruence tests. The theorem gives counts by successive
blocks of 32 values of n.
-/

namespace OMA.S_mse_1804411

def trial (n a r s : ℕ) : Bool :=
  (a^s % n == 1) || (List.range r).any fun j => a^(2^j*s) % n == n-1

def liars (n : ℕ) : ℕ :=
  if 3 < n ∧ n%2 = 1 ∧ ¬n.Prime then
    match (List.range 8).find? (fun r => (n-1)%2^r == 0 && ((n-1)/2^r)%2 == 1) with
    | none => 0
    | some r => ((List.range (n-2)).filter fun j => trial n (j+2) r ((n-1)/2^r)).length
  else 0

def block (k : ℕ) : ℕ := ((List.range 32).map fun j => liars (32*k+j)).sum

theorem main :
    block 0 = 7 ∧ block 1 = 13 ∧ block 2 = 34 ∧ block 3 = 19 ∧
    block 4 = 30 ∧ block 5 = 28 ∧ block 6 = 35 ∧ block 7 = 34 := by
  sorry

end OMA.S_mse_1804411