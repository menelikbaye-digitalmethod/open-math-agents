import OMAStatements.S_oeis_a080693
import Mathlib

-- The witness 68 comes from PR #14417. Enumerate the first two primes and
-- show that the remaining number never has exactly two prime factors.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080693.main) := by
  intro h
  obtain ⟨p, q, r, s, hp, hq, hr, hs, he⟩ := h 68 (by decide)
  have hp' : p < 6 := by
    have := Nat.mul_le_mul_left (p^2) hq.two_le
    nlinarith
  have hq' : q < 18 := by
    have h4 : 4 ≤ p^2 := by nlinarith [hp.two_le]
    have := Nat.mul_le_mul_right q h4
    omega
  have check : ∀ p : Fin 6, p.val.Prime → ∀ q : Fin 18, q.val.Prime →
      (68 - p.val^2*q.val).primeFactorsList.length ≠ 2 := by decide +kernel
  apply check ⟨p,hp'⟩ hp ⟨q,hq'⟩ hq
  rw [show 68-p^2*q = r*s by omega]
  simpa [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs] using
    (Nat.perm_primeFactorsList_mul hr.ne_zero hs.ne_zero).length_eq
