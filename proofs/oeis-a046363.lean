import OMAStatements.S_oeis_a046363
import Mathlib

/-!
OEIS A046363, assuming the ternary Goldbach statement as given. For any bound `B` take a prime
`l > 3 B + 5`; it is odd and greater than 5, so `l = p + q + r` with primes `p, q, r`. Then
`m = p q r` has exactly the three prime factors `p, q, r`, their sum is the prime `l`, `m` is
composite, and `3 m ≥ p + q + r > 3 B`. So the set is unbounded.
-/

namespace OMA.A046363

open OMA.S_oeis_a046363

lemma factors_three (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * q * r).primeFactorsList.Perm [p, q, r] := by
  have h1 : (p * q).primeFactorsList.Perm (p.primeFactorsList ++ q.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  have h2 : (p * q * r).primeFactorsList.Perm ((p * q).primeFactorsList ++ r.primeFactorsList) :=
    Nat.perm_primeFactorsList_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h1
  rw [Nat.primeFactorsList_prime hr] at h2
  exact h2.trans (h1.append_right [r])

end OMA.A046363

open OMA.S_oeis_a046363 OMA.A046363 in
theorem OMA.solution : type_of% @OMA.S_oeis_a046363.main := by
  intro hG
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨l, hl, hlp⟩ := Nat.exists_infinite_primes (3 * B + 6)
  have hodd : Odd l := hlp.odd_of_ne_two (by omega)
  obtain ⟨p, q, r, hp, hq, hr, hsum⟩ := hG l hodd (by omega)
  have hperm := factors_three p q r hp hq hr
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hqr : 4 ≤ q * r := by nlinarith
  refine ⟨p * q * r, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · nlinarith
  · rw [mul_assoc]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [hperm.sum_eq]
    have : [p, q, r].sum = p + q + r := by simp [add_assoc]
    rw [this, ← hsum]
    exact hlp
  · show (p * q * r).primeFactorsList.length = 3
    rw [hperm.length_eq]
    rfl
  · have h1 : p ≤ p * q * r := by nlinarith
    have h2 : q ≤ p * q * r := by nlinarith
    have h3 : r ≤ p * q * r := by nlinarith
    omega
