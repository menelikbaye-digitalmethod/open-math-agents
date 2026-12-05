import Mathlib

/-!
# A331548: 15-adic integer x = ...2AA66B44A40E43797853AD13 satisfying x^5 = x; also x^3 = -x; (x^2)^3 = x^2 = A331550; (x^4)^2 = x^4 = A331549.

Source: https://oeis.org/A331548
Credit: @sobrien032

Definition (Patrick A. Thomas, 2020; OEIS revision 31, offset 0,1): A331548 lists the
base-15 digits of the 15-adic limit of `3^(5^j)` as `j` tends to infinity, starting
with the units digit `a(0) = 3`. Digit `a(j)` is the coefficient of `15^j`, read
from the least nonnegative representative modulo `15^(j+1)`. The printed digits
A through E stand for 10 through 14. The name and examples describe this particular
root and its powers. The entry contains one conjecture, separately from those identities.

"Conjecture: If k is the number of prime factors congruent to 1 (mod 4) of an integer n,
then there are exactly k n-adic integers x satisfying x^5 = x, while not satisfying
x^h = x for h = 2, 3, or 4. This does not count -x, which also satisfies, in each case."

Here an integer base is a natural number `n ≥ 2`. The ring of n-adic integers is the
inverse limit of `ZMod (n^r)` over all natural levels `r`, with the usual reduction
maps and coordinatewise ring operations. Level zero is the trivial ring modulo 1.
The digit offset concerns the displayed sequence, independently of the range of bases.
We count distinct prime divisors in `k`, using `Nat.primeFactors`. Each of the three
lower-power equalities is excluded. We explicitly assert that negation preserves
qualification and count each class under global negation once. The extended cardinal
`ENat.card` expresses exact finite size even for a type whose finiteness is unknown.
-/

namespace OMA.S_oeis_a331548

/-- Reduce a residue at level `s` to level `r`. -/
def reduction (n : ℕ) {r s : ℕ} (h : r ≤ s) : ZMod (n ^ s) →+* ZMod (n ^ r) :=
  ZMod.castHom (pow_dvd_pow n h) _

/-- The ring of n-adic integers as compatible residues at every level. -/
def adicIntegers (n : ℕ) : Subring (∀ r : ℕ, ZMod (n ^ r)) where
  carrier := {x | ∀ r s, ∀ h : r ≤ s, reduction n h (x s) = x r}
  zero_mem' := fun r s h => (reduction n h).map_zero
  one_mem' := fun r s h => (reduction n h).map_one
  add_mem' := by
    intro x y hx hy r s h
    change reduction n h (x s + y s) = x r + y r
    rw [map_add, hx r s h, hy r s h]
  mul_mem' := by
    intro x y hx hy r s h
    change reduction n h (x s * y s) = x r * y r
    rw [map_mul, hx r s h, hy r s h]
  neg_mem' := by
    intro x hx r s h
    change reduction n h (-x s) = -x r
    rw [map_neg, hx r s h]

/-- A qualifying n-adic integer has fifth power equal to itself and excludes all three lower powers. -/
def Qualifies {n : ℕ} (x : adicIntegers n) : Prop :=
  x ^ 5 = x ∧ x ^ 2 ≠ x ∧ x ^ 3 ≠ x ∧ x ^ 4 ≠ x

/-- Identify two qualifying roots if one is the other or its negative. -/
def signSetoid (n : ℕ) : Setoid {x : adicIntegers n // Qualifies x} where
  r x y := x.val = y.val ∨ x.val = -y.val
  iseqv := by
    constructor
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (by rw [hxy, hyz])
      · exact Or.inl (by rw [hxy, hyz, neg_neg])

/-- The number of distinct prime divisors of `n` that are 1 modulo 4. -/
def primeCount (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => p % 4 = 1).card

/-- The conjectured exact count up to sign in every integer base. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ x : adicIntegers n, Qualifies x → Qualifies (-x)) ∧
      ENat.card (Quotient (signSetoid n)) = (primeCount n : ℕ∞) := by
  sorry

end OMA.S_oeis_a331548
