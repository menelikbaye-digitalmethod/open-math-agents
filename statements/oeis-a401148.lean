import Mathlib

/-!
# A401148: infinitely many primes with four rotated companions on the Ulam spiral

Source: https://oeis.org/A401148
Credit: @eltociear

A401148 lists the primes p for which there is an even d with p + d < d^2 < p + 2d such
that p + d, p + 2d and p + 3d are prime as well.

The source explains where the condition comes from, in its COMMENTS section:

  On the Ulam spiral (1 at the center; ring r >= 1 consists of the numbers
  (2r-1)^2+1 .. (2r+1)^2), the four cells obtained from one cell of ring r by rotations
  through 0, 90, 180 and 270 degrees about the center contain the numbers m, m+2r, m+4r,
  m+6r, where m is the smallest of them ... This sequence lists the primes m for which all
  four numbers are prime; with d = 2r this is exactly the condition in the name.

and on how many there should be:

  The number of terms grows as predicted by the Hardy-Littlewood k-tuple conjecture: there
  are 417649 terms with p+3d <= 316227^2 = 99999515529 (rings r <= 158113), while the
  prediction gives about 416450.

The statement below is the infinitude that the k-tuple conjecture predicts for this pattern
of four primes at distances d, 2d, 3d from p inside one ring: infinitely many primes p carry
such a d. The source's count of 417649 terms below 10^11 and the prediction it compares with
are evidence for that infinitude, not a proof of it.

The interval condition p + d < d^2 < p + 2d says exactly that p lies in the ring of order r
with d = 2r, which is what makes the four numbers rotations of one cell; d is even for the
same reason, and the source notes that in every term d is in fact a multiple of 6, since
otherwise one of the four numbers is divisible by 3.

Check that the statement is not trivially false: a run here reproduces the source's first
twelve terms 127, 3511, 6959, 12809, 27943, 32173, 43759, 43787, 48947, 85889, 89459,
89599, with d = 12, 60, 84, 114, 168, 180, 210, 210, 222, 294, 300, 300.
-/

namespace OMA.S_oeis_a401148

theorem main :
    {p : ℕ | Nat.Prime p ∧ ∃ d : ℕ, Even d ∧ p + d < d ^ 2 ∧ d ^ 2 < p + 2 * d ∧
      Nat.Prime (p + d) ∧ Nat.Prime (p + 2 * d) ∧ Nat.Prime (p + 3 * d)}.Infinite := by
  sorry

end OMA.S_oeis_a401148
