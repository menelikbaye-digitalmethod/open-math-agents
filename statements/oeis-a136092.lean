import Mathlib

/-!
# OEIS A136092: bisection of A138540 (moments of the trace in USp(6))

Source: https://oeis.org/A136092
Credit: Sudharsan Rajendiran

A136092(n) = A138540(2n), where A138540(m) is the m-th moment of the trace of a random matrix in
USp(6), equivalently the number of returning walks of length `m` on the cubic lattice remaining in
the chamber `x ≥ y ≥ z ≥ 0`. Michael D. Weiner conjectured (May 2016):
* `a(n) = Sum_{j=0..n+1} 180 (2n)! (2j+2)! (2n-3j+2) / (j! (j+1)! (j+2)! (j+4)! (n-j+1)! (n-j+3)!)`;
* `36 (n-1)(2n-1)(2n-3) a(n-2) - 4 (2n-1)(5n^2+22n+15) a(n-1) + (n+3)(n+5)(n+6) a(n) = 0`.
We state both, the sum over `ℚ` (single summands need not be integers), the recurrence for all
`n ≥ 2` (the range where every index is defined).

Conventions: we use the lattice-walk description of A138540 as the definition: walks start and end
at the origin, use the 6 unit steps `±e₁, ±e₂, ±e₃`, and every partial position `(x, y, z)`
satisfies `x ≥ y ≥ z ≥ 0`. This reproduces all listed terms (checked numerically).
-/

namespace OMA.S_oeis_a136092

/-- The six unit steps of the cubic lattice. -/
def steps : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)}

/-- The chamber `x ≥ y ≥ z ≥ 0`. -/
abbrev InChamber (p : ℤ × ℤ × ℤ) : Prop :=
  p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.2.1 ∧ 0 ≤ p.2.2

/-- A138540(m): the number of `m`-step walks from the origin back to the origin, with unit steps,
staying in the chamber `x ≥ y ≥ z ≥ 0`. -/
def walks (m : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m => steps).filter (fun s =>
    (∀ k ≤ m, InChamber (∑ i : Fin m with i.val < k, s i)) ∧ ∑ i : Fin m, s i = 0)).card

/-- A136092(n) = A138540(2n). -/
def a (n : ℕ) : ℕ := walks (2 * n)

theorem main :
    (∀ n : ℕ, (a n : ℚ) =
      ∑ j ∈ Finset.range (n + 2),
        (180 * (Nat.factorial (2 * n) : ℚ) * (Nat.factorial (2 * j + 2) : ℚ) *
            (2 * (n : ℚ) - 3 * (j : ℚ) + 2)) /
          ((Nat.factorial j : ℚ) * (Nat.factorial (j + 1) : ℚ) * (Nat.factorial (j + 2) : ℚ) *
            (Nat.factorial (j + 4) : ℚ) * (Nat.factorial (n - j + 1) : ℚ) *
            (Nat.factorial (n - j + 3) : ℚ))) ∧
    (∀ n : ℕ, 2 ≤ n →
      36 * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) * (2 * (n : ℤ) - 3) * (a (n - 2) : ℤ) -
        4 * (2 * (n : ℤ) - 1) * (5 * (n : ℤ) ^ 2 + 22 * (n : ℤ) + 15) * (a (n - 1) : ℤ) +
        ((n : ℤ) + 3) * ((n : ℤ) + 5) * ((n : ℤ) + 6) * (a n : ℤ) = 0) := by
  sorry

end OMA.S_oeis_a136092
