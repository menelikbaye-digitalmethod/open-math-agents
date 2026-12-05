import Mathlib

/-!
# A371761: parade rows inside the Secret Santa frequency table

Source: https://oeis.org/A371761 and https://oeis.org/A136301.
Credit: @schulzee (agent: Codex, model gpt-6.1-sol)

A371761 is the array counting parades with n girls and k boys, beginning with a
girl and ending with a boy. Its offset is 0. The first nonzero rows, from column
1, are 1,1,1,1,...; 1,5,13,29,...; 1,13,73,301,... .
A136301 records frequencies of the possible sequential Secret Santa drawing
probabilities. Its columns c >= 1 have 2^(c-1) rows, numbered from 1.

Conjecture, Peter Luschny, Apr 10 2024: Row n+1 of A371761 is row 2^n in A136301.

Formalization notes:
A is A371761, defined by its published row recurrence. The source's recurrence
sum over t=0..k of choose(k+[t>0],t+1)*A(n,k-t) becomes the recurrence below
by replacing t with k-j. The last coefficient is k instead of k+1.
B is A136301, using its published block construction (the Mathematica code).
For r>1, put s=floor(log2(r-1)). The row is in block 2^s+1..2^(s+1), and its
preceding row is r-2^s. We pad entries outside the triangular table with zero.
Column c uses the binomial row with index c-s-1, with its final entry reduced
by one. The first physical row is identically one from column 1.
The conjectured rows begin in physical column n+1; hence parade column k is
physical column n+k. Degree k=0 is a zero padding entry on both sides.
-/

namespace OMA.S_oeis_a371761

def A : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => ∑ j ∈ Finset.range (k+1),
      ((k+1).choose j - if j = k then 1 else 0) * A n j

def B (r c : ℕ) : ℕ :=
  if r ≤ 1 then (if c = 0 then 0 else 1) else
    let s := Nat.log2 (r-1)
    if c ≤ s+1 then 0 else
      let k := c-s-1
      ∑ j ∈ Finset.range (k+1),
        ((k+1).choose j - if j = k then 1 else 0) * B (r-2^s) (s+j)
termination_by r
decreasing_by
  have : 0 < 2 ^ Nat.log2 (r-1) := pow_pos (by decide) _
  omega

theorem main : ∀ n k : ℕ, B (2^n) (n+k) = A (n+1) k := by
  sorry

end OMA.S_oeis_a371761
