import OMAStatements.S_oeis_a006972
import Mathlib

open OMA.S_oeis_a006972

theorem OMA.solution : type_of% @OMA.S_oeis_a006972.main := by
  intro p q r a b c d hp hq hr _ _ _ hpq hpr hqr ha hb hc _ hdiv
  have := hp.two_le; have := hq.two_le; have := hr.two_le
  have h : 1 < p * q := by nlinarith
  refine ⟨?_, by nlinarith, Nat.not_prime_mul h.ne' hr.one_lt.ne', fun s hs hsd => ?_⟩
  · rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    exact ⟨((Nat.coprime_primes hp hr).2 hpr).mul_left ((Nat.coprime_primes hq hr).2 hqr), ⟨(Nat.coprime_primes hp hq).2 hpq, hp.squarefree, hq.squarefree⟩, hr.squarefree⟩
  · rw [hs.dvd_mul, hs.dvd_mul, Nat.prime_dvd_prime_iff_eq hs hp, Nat.prime_dvd_prime_iff_eq hs hq, Nat.prime_dvd_prime_iff_eq hs hr] at hsd
    rcases hsd with (rfl | rfl) | rfl <;> refine dvd_trans ?_ hdiv <;> simp only [ha, hb, hc]
      <;> [exact ⟨b * c, by ring⟩; exact ⟨a * c, by ring⟩; exact ⟨a * b, by ring⟩]
