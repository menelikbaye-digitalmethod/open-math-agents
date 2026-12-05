import Mathlib

/-!
# OEIS A032250: Moebius formula for aperiodic bracelets without reflection symmetry

Source: https://oeis.org/A032250
Credit: Sudharsan Rajendiran

A032250 is the DHK[n](2n) transform of 1,1,1,... (bracelets with trivial symmetry). In a comment
(Feb 24 2019) Petros Hadjicostas lets

  ff(k, x) = x^k/2 * ((1/k) Sum_{e | k} phi(e)/(1 - x^e)^(k/e) - (1 + x)/(1 - x^2)^floor(k/2 + 1)),

Herbert Kociemba's g.f. (in x, by total number of beads n) of the bracelets with k black beads and
n - k white beads that have no reflection symmetry, and lets gg(k, x) be the g.f. of those bracelets
that are moreover aperiodic. He conjectures gg(k, x) = Sum_{d | k} mu(d) ff(k/d, x^d), and notes
that for n >= 3, a(n) is the coefficient of x^(2n) in gg(n, x).
We state the conjectured identity for every k >= 1, as an identity of formal power series over ℚ.

Conventions: a binary necklace word of length n with k black beads is the set `S ⊆ {0, ..., n-1}`
of black positions, `S.card = k`. Rotation by r is `i ↦ (i + r) mod n`, reflection with axis r is
`i ↦ (r - i) mod n`. A word is aperiodic if no rotation by `0 < r < n` fixes it, and has no
reflection symmetry if no reflection fixes it. A bracelet is an orbit of words under all rotations
and reflections; `gg k n` counts the orbits of aperiodic words without reflection symmetry (both
properties are invariant along an orbit). Substitution x ↦ x^d is done by building `ff` from the
power series `Y = X^d`.
-/

namespace OMA.S_oeis_a032250

/-- Rotation of a set of positions mod n by r. -/
def rot (n r : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun i => (i + r) % n)

/-- Reflection of a set of positions mod n: i ↦ (r - i) mod n (for i < n). -/
def refl (n r : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun i => (r + n - i) % n)

/-- The word S (black positions in 0..n-1) is aperiodic and has no reflection symmetry. -/
abbrev AsymAperiodic (n : ℕ) (S : Finset ℕ) : Prop :=
  (∀ r ∈ Finset.Ioo 0 n, rot n r S ≠ S) ∧ (∀ r ∈ Finset.range n, refl n r S ≠ S)

/-- The bracelet (dihedral orbit) of the word S. -/
def bracelet (n : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).biUnion (fun r => {rot n r S, refl n r S})

/-- gg(k) coefficient of x^n: the number of aperiodic bracelets with k black and n - k white beads
that have no reflection symmetry. -/
def gg (k n : ℕ) : ℕ :=
  ((((Finset.range n).powersetCard k).filter (AsymAperiodic n)).image (bracelet n)).card

/-- Kociemba's g.f. ff(k, Y), evaluated at a power series Y (Y = X^d gives ff(k, x^d)). -/
noncomputable def ff (k : ℕ) (Y : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * Y ^ k *
    (PowerSeries.C (1 / (k : ℚ)) *
        ∑ e ∈ k.divisors, PowerSeries.C ((Nat.totient e : ℚ)) * ((1 - Y ^ e) ^ (k / e))⁻¹ -
      (1 + Y) * ((1 - Y ^ 2) ^ (k / 2 + 1))⁻¹)

open PowerSeries in
theorem main : ∀ k : ℕ, 0 < k →
    PowerSeries.mk (fun n => (gg k n : ℚ)) =
      ∑ d ∈ k.divisors, PowerSeries.C ((ArithmeticFunction.moebius d : ℤ) : ℚ) * ff (k / d) (X ^ d) := by
  sorry

end OMA.S_oeis_a032250
