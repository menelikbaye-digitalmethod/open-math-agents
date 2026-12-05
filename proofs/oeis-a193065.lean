import OMAStatements.S_oeis_a193065
import Mathlib

-- Credit: @AlfredMelson.
-- Based on the original proof in PR #76861 and statement in PR #75069.
-- The parity conjecture remains an explicit hypothesis.

open OMA.S_oeis_a193065

theorem OMA.solution : type_of% @OMA.S_oeis_a193065.main := by
  rintro hP N ⟨hodd, hq⟩
  unfold IsA401382 coprimePart
  have hN1 : N ≠ 1 := by rintro rfl; norm_num at hq
  have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (ArithmeticFunction.sigma 1 N) N)
  have hgN := Nat.gcd_dvd_right (ArithmeticFunction.sigma 1 N) N
  have hg0 := (Nat.gcd_pos_of_pos_right (ArithmeticFunction.sigma 1 N) hodd.pos).ne'
  generalize ArithmeticFunction.sigma 1 N / Nat.gcd (ArithmeticFunction.sigma 1 N) N = q
    at hq hmul
  generalize Nat.gcd (ArithmeticFunction.sigma 1 N) N = g at hmul hgN hg0
  have hqN : ¬ q ∣ N := by
    intro hqN
    apply Nat.not_even_iff_odd.2 hodd
    apply hP N ⟨hodd.pos, ?_⟩ hN1
    intro p hp hps
    rw [← hmul] at hps
    exact (hp.dvd_mul.1 hps).elim (fun h => h.trans hgN)
      (fun h => ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm ▸ hqN)
  have hg : g.primeFactors.filter (fun p => ¬ p ∣ N) = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro p hp h
    exact h ((Nat.dvd_of_mem_primeFactors hp).trans hgN)
  have hfil : (ArithmeticFunction.sigma 1 N).primeFactors.filter (fun p => ¬ p ∣ N) = {q} := by
    rw [← hmul, Nat.primeFactors_mul hg0 hq.ne_zero, hq.primeFactors,
      Finset.filter_union, hg]
    simp [hqN]
  rw [hfil, Finset.prod_singleton, ← hmul, Nat.factorization_mul hg0 hq.ne_zero,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => hqN (h.trans hgN)),
    hq.factorization_self, zero_add, pow_one]
  exact hq
