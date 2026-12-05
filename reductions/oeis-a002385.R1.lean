import OMAStatements.S_oeis_a002385
import Mathlib.Data.Nat.Digits.Div
import Mathlib.NumberTheory.PrimeCounting

/-!
Check the exact prime and index condition below 100. Above that bound both primes
are greater than 11, so the divisibility test for even-length palindromes forces
both decimal lengths to be odd. The remaining cases distinguish equal and
unequal decimal lengths.
-/

namespace OMA.R_oeis_a002385_R1

open OMA.S_oeis_a002385

private theorem prefixCheck : ∀ p < 100,
    (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting) ↔ p=3 ∨ p=5 ∨ p=11 := by
  simp only [IsPalindromicPrime]
  decide +kernel

private theorem oddLength {p : ℕ} (hp : IsPalindromicPrime p) (hgt : 11 < p) :
    Odd (Nat.digits 10 p).length := by
  rcases Nat.even_or_odd (Nat.digits 10 p).length with he | ho
  · have hd := Nat.eleven_dvd_of_palindrome hp.2 he
    have h := (hp.1.dvd_iff_eq (by decide : (11:ℕ) ≠ 1)).mp hd
    omega
  · exact ho

def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length = (Nat.digits 10 p.primeCounting).length → False

def H2 : Prop :=
  ∀ p : ℕ, 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002385.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hs : p < 100
  · exact prefixCheck p hs
  · constructor
    · intro hp
      have hπ : 11 < p.primeCounting :=
        lt_of_lt_of_le (by decide +kernel : 11 < Nat.primeCounting 100)
          (Nat.monotone_primeCounting (by omega))
      have hlen := oddLength hp.1 (by omega)
      have hlenπ := oddLength hp.2 hπ
      by_cases he : (Nat.digits 10 p).length = (Nat.digits 10 p.primeCounting).length
      · exact (h1 p (by omega) hp.1 hp.2 hlen hlenπ he).elim
      · exact (h2 p (by omega) hp.1 hp.2 hlen hlenπ he).elim
    · omega

end OMA.R_oeis_a002385_R1
