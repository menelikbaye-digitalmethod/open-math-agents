import FormalConjectures.Wikipedia.AgohGiuga

/-!
Giuga's lower bound on the number of prime factors of a strong Giuga number.

Argument. Let p be a prime factor of a and reduce the Giuga congruence modulo p. The power sum over
range a is a / p copies of the power sum over the units of ZMod p, so p - 1 divides a - 1 and
a / p = 1 modulo p. Hence p * p does not divide a, and p divides S - 1 where S is the sum of all a / p.
As a is squarefree, a divides S - 1; since S > 1 (a is not prime) this gives a < S.
On the other hand 23 * (a / p) ≤ a + (23 - p) * (a / p), and the last term is nonzero only for p < 23.
If a is even, p - 1 ∣ a - 1 leaves only p = 2; if a is odd, only 3, 5, 7, 11, 13, 17, 19 are left.
With at most eight prime factors both cases contradict a < S by linear arithmetic, all in ℕ.

Reused from the incumbent (its characterization lemmas are TheWaler's accepted proof of
AgohGiuga.isStrongGiuga_iff, commit 258a518, PR 449; the final bound is from the incumbent's final
argument): splitting the power sum over range a into blocks of length p by induction; passing to the
units of ZMod p and using FiniteField.sum_pow_units; replacing Ioo 0 a by range a; deducing p - 1 ∣ a - 1
and a / p = 1 modulo p; squarefreeness from that; p ∣ S - 1 for the sum S of a / p, with the terms of
the other primes vanishing modulo p, and a ∣ S - 1; a composite so that the sum exceeds its first term;
the parity argument for the prime 2; and the comparison of the eight reciprocals with 1 / 23, the
corrections being positive only for 3, 5, 7, 11, 13, 17, 19.
-/

open Finset

theorem OMA.solution : type_of% @AgohGiuga.agoh_giuga.variants.le_primeFactors_card_of_isStrongGiuga := by
  rintro a ⟨⟨h, n⟩, d⟩
  by_contra! c
  let S := ∑ p ∈ a.primeFactors, a / p
  have K p (m : p ∈ a.primeFactors) : 1 < S ∧ p ∣ S - 1 ∧ ¬p * p ∣ a ∧ p - 1 ∣ a - 1 := by
    have ⟨P, D, _⟩ := Nat.mem_primeFactors.1 m
    have := Fact.mk P
    have H q : ∑ i ∈ range (p * q), (i : ZMod p) ^ (a - 1) = q * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (a - 1) := by
      induction q with
      | zero => simp
      | succ q i =>
        simp [mul_add_one, sum_range_add, i, add_one_mul]
        refine (sum_of_injOn (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) (fun _ _ _ _ e ↦ Units.ext (ZMod.val_injective p e))
          (by simp [Set.MapsTo, ZMod.val_lt]) (fun i j k ↦ ?_) (by simp)).symm
        refine (em ((i : ZMod p) = 0)).elim (fun z ↦ by simp [z]; omega) fun z ↦ (k ⟨Units.mk0 _ z, ?_⟩).elim
        simp_all [Nat.mod_eq_of_lt]
    have Z n := (ZMod.natCast_eq_zero_iff n p).2
    have A := Z _ (D.trans d)
    rw [sum_subset (s₂ := range a) (by grind) (fun x _ _ ↦ by rw [show x = 0 by grind, zero_pow (by omega)])] at A
    have H := H (a / p)
    rw [Nat.mul_div_cancel' D, FiniteField.sum_pow_units, ZMod.card] at H
    push_cast [H] at A
    split_ifs at A with i
    · replace A : ((a / p : ℕ) : ZMod p) = 1 := by linear_combination -A
      have l : 1 < S := (show 1 < a / p by by_contra! l; have := Nat.mul_div_cancel' D; interval_cases a / p <;> simp_all).trans_le
        (single_le_sum (fun _ _ ↦ by simp) m)
      refine ⟨l, (Nat.modEq_iff_dvd' l.le).1 ((ZMod.natCast_eq_natCast_iff ..).1 ?_), fun f ↦ ?_, i⟩
      · rw [Nat.cast_sum, sum_eq_single_of_mem p m, A, Nat.cast_one]
        intro q r s
        have ⟨Q, R, _⟩ := Nat.mem_primeFactors.1 r
        exact Z _ (Nat.dvd_div_of_mul_dvd
          (((Nat.coprime_primes Q P).2 s).mul_dvd_of_dvd_of_dvd R D))
      · simp [Z _ (Nat.dvd_div_of_mul_dvd f)] at A
    · simp at A
  have L := prod_primes_dvd (S - 1) (fun p m ↦ (Nat.prime_of_mem_primeFactors m).prime) fun p m ↦ (K p m).2.1
  rw [Nat.prod_primeFactors_of_squarefree (Nat.squarefree_iff_prime_squarefree.2 fun p P f ↦
    (K p (Nat.mem_primeFactors.2 ⟨P, dvd_of_mul_left_dvd f, h.ne_bot⟩)).2.2.1 f)] at L
  have ⟨p, m⟩ := Nat.nonempty_primeFactors.2 h
  have l := (K p m).1
  replace L := Nat.le_of_dvd (by omega) L
  have C : ∑ p ∈ a.primeFactors, 23 * (a / p) ≤ ∑ p ∈ a.primeFactors, (a + (23 - p) * (a / p)) :=
    sum_le_sum fun p m ↦ by
      linarith [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors m),
        Nat.mul_le_mul_right (a / p) (show 23 ≤ p + (23 - p) by omega)]
  have B := sum_le_sum_of_ne_zero (s := a.primeFactors) (f := fun p ↦ (23 - p) * (a / p))
    (t := {p ∈ range 23 | p.Prime ∧ (p = 2 ↔ 2 ∣ a)}) fun p m z ↦ by
      have ⟨P, D, _⟩ := Nat.mem_primeFactors.1 m
      refine mem_filter.2 ⟨mem_range.2 <| by_contra fun _ ↦ z (by simp [show 23 - p = 0 by omega]), P, (· ▸ D), fun e ↦ by_contra fun f ↦ ?_⟩
      grind [(P.even_sub_one f).two_dvd.trans (K p m).2.2.2]
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at C
  have := Nat.mul_le_mul_right a (Nat.le_of_lt_succ c)
  by_cases e : 2 ∣ a <;> norm_num [sum_filter, sum_range_succ, e] at B <;> omega
