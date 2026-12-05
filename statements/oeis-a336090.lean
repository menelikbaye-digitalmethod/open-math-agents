import Mathlib

/-!
# A336090: Number of k's, 1 <= k <= n, such that the continued fraction for n^2/k^2 has twice as many elements as the continued fraction for n/k.

Source: https://oeis.org/A336090
Credit: @JeremyDevs

Formalizes the conjecture recorded in the COMMENTS section of OEIS A336090 (Benoit Cloitre,
Oct 04 2020): Conjecture: a(n) >= 1 for n >= 15.
Note: the conjecture as printed appears to be FALSE at its first instance: the listed data has
a(15) = 0 (for every k = 1..15 the continued fraction of 225/k^2 does not have twice as many
elements as that of 15/k). The theorem states the conjecture as printed, so the expected
resolution is a disproof.

Conventions:
* The sequence has offset 1, as in the OEIS; it is rendered through its name, with the number
  of elements of a continued fraction read as in the PARI program of the entry,
  `L(n,q)=length(contfrac(n/q))`.
* For natural numbers a and b > 0, the (regular, finite) continued fraction of a/b computed by
  PARI `contfrac` is the list of quotients of the Euclidean algorithm on (a, b), so its number of
  elements is the number of division steps of that algorithm: `cfLen a b` counts them, by the
  recursion (a, b) -> (b, a mod b) until the second entry is 0. The recursion is written with an
  explicit step bound (fuel) `b`, which is never reached before the second entry is 0, because
  the second entry strictly decreases at every step. The count does not depend on whether the
  fraction is reduced (the quotients of (g*a, g*b) and (a, b) are the same).
* This reproduces all 100 listed terms (0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 3, 1, 0, 3, ...).
* The conjecture is read literally, for every natural number n with n >= 15.
-/

namespace OMA.S_oeis_a336090

/-- Number of Euclidean division steps on (a, b), with at most `fuel` steps. -/
def cfLenAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b => if b = 0 then 0 else 1 + cfLenAux fuel b (a % b)

/-- The number of elements of the continued fraction of a/b (for b > 0). -/
def cfLen (a b : ℕ) : ℕ := cfLenAux b a b

/-- A336090(n): the number of k, 1 <= k <= n, with L(n^2/k^2) = 2 * L(n/k). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => 2 * cfLen n k = cfLen (n ^ 2) (k ^ 2))).card

/-- The conjecture as printed: a(n) >= 1 for n >= 15. -/
theorem main : ∀ n : ℕ, 15 ≤ n → 1 ≤ a n := by
  sorry

end OMA.S_oeis_a336090
