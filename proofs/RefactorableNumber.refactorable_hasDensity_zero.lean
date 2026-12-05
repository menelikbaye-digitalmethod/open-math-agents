import FormalConjectures.Wikipedia.RefactorableNumber

/-!
Kennedy-Cooper: refactorable numbers have density 0.

Lemma A: for a finite set S of primes and a coprime to S, the mean over n of 1_{a ∣ n} ∏_{q ∈ S} (1 - 1_{q ∥ n} / 2)
tends to (1/a) ∏ (1 - (1/q - 1/q²)/2). Proof by induction on S over all a, from 1_a 1_q = 1_{aq} and
1_{q ∥ n} = 1_{q ∣ n} - 1_{q² ∣ n}. This replaces the incumbent's CRT period sums, local sums and explicit counting.
The theorem follows by passing to the limit in 1_{refactorable}(n) ≤ 1_{2^k ∣ n} + 2^k ∏ (1 - 1_{q ∥ n} / 2).

Reused from the incumbent: the dichotomy that a refactorable n either is divisible by 2^k or has fewer than k primes
of S dividing it exactly once (with 2^X ∣ d(n) via the product of exponents plus one over prime factors); the weight
(1/2)^X = ∏ (1/2)^{1_{q ∥ n}} and the factor 2^k for the second case; the choice of k with (1/2)^k small, then of S
from the divergence of ∑ 1/p (`summable_of_sum_le`); and the bound ∏ (1 - x_q) ≤ exp (-∑ x_q) with x_q ≥ 1/(4q).
The incumbent file names no author; the theorem is due to Kennedy and Cooper (1990).
-/

open Finset Filter Topology

def I (a n : ℕ) : ℝ := if a ∣ n then 1 else 0

lemma A (S : Finset Nat.Primes) : ∀ a, (∀ q ∈ S, q.1.Coprime a) → Tendsto (fun N : ℕ =>
    (∑ n ∈ Ioc 0 N, I a n * ∏ q ∈ S, (1 - (I q n - I (q ^ 2) n) / 2)) / N) atTop
    (𝓝 (1 / a * ∏ q ∈ S, (1 - (1 / q - 1 / q ^ 2) / 2 : ℝ))) := by
  induction S using Finset.induction_on with
  | empty =>
    intro a _
    convert (tendsto_nat_floor_mul_div_atTop (R := ℝ) (by positivity : 0 ≤ 1 / (a : ℝ))).comp
      tendsto_natCast_atTop_atTop using 2 with N
    · simp [I, inv_mul_eq_div, Nat.floor_div_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
    · simp
  | insert q S hq ih =>
    intro a h
    simp only [mem_insert, forall_eq_or_imp] at h
    have c (p) (hp : p ∈ S) : p.1.Coprime q := (Nat.coprime_primes p.2 q.2).2 fun e =>
      hq (Subtype.ext e ▸ hp)
    convert ((ih a h.2).sub ((ih (a * q) fun p hp => (h.2 p hp).mul_right (c p hp)).div_const 2)).add
      ((ih (a * q ^ 2) fun p hp => (h.2 p hp).mul_right ((c p hp).pow_right 2)).div_const 2)
      using 2 with N
    · simp only [sum_div, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      have k {b} (c : a.Coprime b) : I (a * b) n = I a n * I b n := by
        simp [I, ← ite_and, ← c.lcm_eq_mul, Nat.lcm_dvd_iff, and_comm]
      rw [prod_insert hq, k h.1.symm, k (h.1.symm.pow_right 2)]
      ring
    · rw [prod_insert hq]
      push_cast
      ring

theorem OMA.solution : type_of% @RefactorableNumber.refactorable_hasDensity_zero := by
  refine tendsto_order.2 ⟨fun l hl => .of_forall fun N => hl.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (one_half_lt_one (α := ℝ))
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes,
      ∏ q ∈ S, (1 - (1 / q - 1 / q ^ 2) / 2 : ℝ) < ε / 2 / 2 ^ k := by
    by_contra! h
    refine Nat.Primes.not_summable_one_div (summable_of_sum_le (c := -4 * Real.log (ε / 2 / 2 ^ k))
      (fun _ => by positivity) fun S => ?_)
    have := (Real.log_le_iff_le_exp (by positivity)).2 ((h S).trans ((prod_le_prod (fun q _ => ?_)
      fun q _ => ?_).trans_eq (Real.exp_sum S fun q => -(1 / q : ℝ) / 4).symm))
    · rw [← sum_div, sum_neg_distrib] at this
      linarith
    all_goals
      have : (1 / q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (mod_cast q.2.two_le)
      have : (0 : ℝ) ≤ 1 / q := by positivity
      nlinarith [Real.add_one_le_exp (-(1 / q : ℝ) / 4), one_div_pow (q : ℝ) 2]
  rw [lt_div_iff₀' (by positivity)] at hS
  rw [one_div_pow] at hk
  filter_upwards [((A ∅ (2 ^ k) (by simp)).add ((A S 1 (by simp)).const_mul (2 ^ k))).eventually_lt_const
    (u := ε) (by push_cast [prod_empty]; linarith)] with N hN
  apply hN.trans_le'
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  gcongr
  trans (#{n ∈ Ioc 0 N | n.IsRefactorable} : ℝ)
  · rw [← Set.ncard_coe_finset, Nat.cast_le]
    exact Set.ncard_le_ncard fun n h => mem_filter.2 ⟨mem_Ioc.2 ⟨h.1.1, le_of_lt h.2⟩, h.1⟩
  rw [natCast_card_filter]
  gcongr with n hn
  have hn := (mem_Ioc.1 hn).1.ne'
  have hf (q : Nat.Primes) : 1 - (I q n - I (q ^ 2) n) / 2 = if n.factorization q = 1 then 1 / 2 else 1 := by
    simp only [I, q.2.pow_dvd_iff_le_factorization hn, q.2.dvd_iff_one_le_factorization hn]
    rcases n.factorization q with _ | _ | m <;> norm_num
  simp only [hf, prod_ite, prod_const]
  by_cases h : n.IsRefactorable
  · by_cases h' : 2 ^ k ∣ n
    · simp [I, h, h']
    · have hd := (prod_map (S.filter (n.factorization ·.1 = 1)) ⟨fun q => q.1, Subtype.val_injective⟩
        (n.factorization · + 1)).symm.dvd.trans (prod_dvd_prod_of_subset _ n.primeFactors _ fun p hp => by
          obtain ⟨q, h, rfl⟩ := Finset.mem_map.1 hp
          exact Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 ((mem_filter.1 h).2.trans_ne one_ne_zero))
      rw [prod_congr rfl (g := fun _ => 2) fun q h => congrArg (· + 1) (mem_filter.1 h).2,
        prod_const, ← Nat.card_divisors hn] at hd
      have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (not_le.1 fun e => h' ((pow_dvd_pow 2 e).trans (hd.trans h.2))).le
      simpa [I, h, h', ← div_eq_mul_inv, one_le_div]
  · rw [if_neg h]
    unfold I
    positivity
