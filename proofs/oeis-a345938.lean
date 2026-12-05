import OMAStatements.S_oeis_a345938
import Mathlib

open OMA.S_oeis_a345938 in
theorem OMA.solution : type_of% @OMA.S_oeis_a345938.main := by
  have U : ∀ n, Squarefree n → uphi n = n.totient := fun n h => by
    rw [Nat.totient_eq_prod_factorization h.ne_zero, Finsupp.prod, Nat.support_factorization, uphi]
    exact Finset.prod_congr rfl fun p hp => by
      simp [Nat.factorization_eq_one_of_squarefree h (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
  refine ⟨fun n hn hs => ?_, fun n hn hp hd => ?_⟩
  · rcases hn.eq_or_lt with rfl | hn
    · simp [a, A160595, uphi]
    have e : Rat.divInt n.totient (n - 1 : ℕ) = n.totient / (n - 1) := by
      rw [Rat.divInt_eq_div]; push_cast [Nat.cast_sub hn.le]; rfl
    rw [a, A160595, if_neg hn.ne', U n hs, ← e, Rat.num_divInt, Int.sign_eq_one_of_pos (by omega),
      one_mul, Int.gcd_natCast_natCast, Int.natCast_ediv]
  have hs : Squarefree n := Nat.squarefree_iff_prime_squarefree.2 fun p pp h => by
    have := Nat.totient_dvd_of_dvd h
    rw [← sq, Nat.totient_prime_pow pp two_pos] at this
    have h2 := Nat.dvd_sub ((dvd_mul_right p p).trans h)
      ((dvd_mul_of_dvd_left (dvd_pow_self p (by norm_num)) _).trans (this.trans hd))
    rw [show n - (n - 1) = 1 by omega] at h2
    exact pp.one_lt.ne' (Nat.dvd_one.1 h2)
  rw [a, U n hs, Nat.gcd_eq_right hd, Nat.div_self (Nat.totient_pos.2 (by omega))]
  exact ⟨rfl, fun h => hp (Nat.squarefree_and_prime_pow_iff_prime.1 ⟨hs, h⟩)⟩
