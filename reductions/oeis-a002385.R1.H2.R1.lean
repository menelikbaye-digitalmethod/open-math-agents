import OMAReductions.R_oeis_a002385_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.NumberTheory.PrimeCounting

/-!
Refinement of the open step `oeis-a002385.R1.H2`.

The merged reduction `oeis-a002385.R1` leaves the case where `p` and its index `pi p` have
different decimal lengths. That case lumped two directions: an index with more digits than `p`,
and one with fewer. The first direction is impossible by itself, for every `p`: the index is
`pi p <= p`, and the number of base-ten digits is monotone, so `pi p` never has more digits.
Above 100 both lengths are odd (an even-length palindromic prime is 11), so being different
means at least two fewer digits: `len (digits 10 (pi p)) <= len (digits 10 p) - 2`.

So this file splits `R1.H2` into that quantitative form (H1) and the case that remains open
(H2). H1 is the form an attack on the core needs: `p >= 10 ^ (len p - 1)` together with
`pi p <= 10 ^ (len p - 2) - 1` gives `p > 10 * pi p`, i.e. `pi p` is more than ten times
smaller than `p`, while `p` is the `pi p`-th prime.
-/

namespace OMA.R_oeis_a002385_R1_H2_R1

open OMA.S_oeis_a002385

private theorem primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting n, Nat.primesLE_eq_filter_Icc_two n]
  calc ((Finset.Icc 2 n).filter Nat.Prime).card ≤ (Finset.Icc 2 n).card := Finset.card_filter_le _ _
    _ ≤ n := by rw [Nat.card_Icc]; omega

/-- H1: in the unequal-length case the index has at least two fewer decimal digits. -/
def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2

/-- H2: the open core, with the digit gap made explicit. -/
def H2 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a002385_R1.H2 := by
  intro h1 h2 p hp100 hpp hpq ho1 ho2 hne
  exact h2 p hp100 hpp hpq ho1 ho2 hne (h1 p hp100 hpp hpq ho1 ho2 hne)

end OMA.R_oeis_a002385_R1_H2_R1
