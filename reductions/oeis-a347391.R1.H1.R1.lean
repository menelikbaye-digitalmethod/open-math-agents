import OMAReductions.R_oeis_a347391_R1
import Mathlib

-- Reduction oeis-a347391.R1.H1.R1 of step oeis-a347391.R1.H1
-- Credit: @parton69 (Codex, gpt-6).
-- Prior work: @Air-crypto's Doudna lemmas from PR #175414.
-- The prime-interval estimate adapts Mathlib's proof of Bertrand's postulate.

/-!
# Odd terms of A347391

A squarefree odd term divides 15. If its largest prime factor p exceeds 5,
the preceding prime q divides its Doudna sibling. A descendant retains a
prime of at least that size. On the other hand, every odd prime dividing
the divisor sum is at most (p+1)/2. A strengthened Bertrand interval
gives p < 2q-1, which makes these bounds incompatible.

For a nonsquarefree odd term, a path consisting entirely of doublings
gives an explicit divisor-sum identity with its Doudna parent. Any path
that uses a prime shift forces the divisor sum to be at least three
times the term. The Euler product shows that such an odd integer must
have at least eight distinct prime divisors.

The theorem large_odd_terms certifies 23 further odd terms beyond the
published table by computing their divisor sums and matching their
Doudna parents to paths consisting of doublings.

Source: https://oeis.org/A347391
-/

open Real

private theorem strengthened_bertrand_real {x : ℝ} (hx : 512 ≤ x) :
    x * (2 * x) * (2 * x) ^ Real.sqrt (2 * x) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x => log x + log (2 * x) + √(2 * x) * log (2 * x) - log 4 / 3 * x
  have hpos (t : ℝ) (ht : 0 < t) :
      0 < t * (2*t) * (2*t) ^ √(2*t) / 4 ^ (t/3) := by
    exact div_pos (mul_pos (by positivity) (rpow_pos_of_pos (by positivity) _))
      (rpow_pos_of_pos (by norm_num) _)
  have hlog (t : ℝ) (ht : 0 < t) :
      f t = log (t * (2*t) * (2*t) ^ √(2*t) / 4 ^ (t/3)) := by
    have ht2 : 0 < 2*t := by positivity
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul ht.ne' ht2.ne', log_rpow ht2, log_rpow (by norm_num : (0:ℝ) < 4)]
    dsimp [f]
    ring
  have hc : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    have linear : ConvexOn ℝ (Set.Ioi (0.5 : ℝ)) (fun t => log 4 / 3 * t) :=
      (convexOn_id (convex_Ioi (0.5 : ℝ))).smul (by
        exact div_nonneg (log_nonneg (by norm_num)) (by norm_num))
    have cl : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun t => log t) :=
      strictConcaveOn_log_Ioi.concaveOn.subset
        (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi _)
    have c2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun t => log (2 * t)) := by
      apply (cl.add_const (log 2)).congr
      intro t ht
      change log t + log 2 = log (2*t)
      rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith [show 0.5 < t from ht] : t ≠ 0)]
      ring
    have cs : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun t => √(2*t) * log (2*t)) := by
      convert!
        strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap ((2 : ℝ) • LinearMap.id)
        using 1
      ext t
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply]
      rw [← mul_lt_mul_iff_right₀ two_pos]
      norm_num
    exact ((cl.add c2).add cs).sub linear
  have h18 : 0 ≤ f 18 := by
    rw [hlog _ (by norm_num), log_nonneg_iff (by positivity),
      show √(2 * 18 : ℝ) = 6 by norm_num,
      one_le_div (by positivity : 0 < (4 : ℝ) ^ ((18 : ℝ) / 3))]
    norm_num
  have h512 : f 512 ≤ 0 := by
    rw [hlog _ (by norm_num), log_nonpos_iff (hpos _ (by norm_num)).le,
      div_le_one (by positivity), show √(2 * 512 : ℝ) = 32 by norm_num]
    calc
      _ = (2 : ℝ) ^ (339 : ℝ) := by
        have hleft : (512 : ℝ) * (2 * 512) * (2 * 512) ^ (32 : ℝ) =
            (2 : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (10 : ℕ) * ((2 : ℝ) ^ (10 : ℕ)) ^ (32 : ℕ) := by
          norm_num
        rw [hleft, ← pow_mul, ← pow_add, ← pow_add,
          show (9 + 10 + 10 * 32 : ℕ) = 339 by decide]
        exact (Real.rpow_natCast (2 : ℝ) 339).symm
      _ ≤ (2 : ℝ) ^ (2 * (512/3) : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]; norm_num
  have hf := (hc.right_le_of_le_left'' (by norm_num : 0.5 < (18 : ℝ))
    (show 0.5 < x by linarith) (by norm_num : (18 : ℝ) < 512)
    hx (h512.trans h18)).trans h512
  have hx0 : 0 < x := by linarith
  rw [hlog x hx0, log_nonpos_iff (hpos _ hx0).le, div_le_one (by positivity)] at hf
  calc
    _ ≤ 4 ^ (x / 3) * 4 ^ (2*x/3) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by rw [← rpow_add (by norm_num : (0:ℝ) < 4)]; congr 1; ring

private theorem strengthened_bertrand_nat {n : ℕ} (hn : 512 ≤ n) :
    n * (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (strengthened_bertrand_real (by exact_mod_cast hn))
  gcongr
  · have hn2 : 1 ≤ 2 * n := by omega
    exact mod_cast hn2
  · exact_mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num
  · exact Nat.cast_div_le.trans (by norm_cast)

private theorem strengthened_bertrand {n : ℕ} (hn : 5 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ n < r ∧ r < 2*n-1 := by
  by_cases hn' : 512 ≤ n
  · by_contra! h
    let d := 2*n-1
    let f := fun p : ℕ => p ^ n.centralBinom.factorization p
    have hdf : 2*n/3 + 1 ≤ d := by dsimp [d]; omega
    have hfac : n.centralBinom = f d * ∏ p ∈ Finset.range (2*n/3+1), f p := by
      rw [← Finset.prod_insert (show d ∉ Finset.range (2*n/3+1) by simp; omega)]
      rw [← n.prod_pow_factorization_centralBinom]
      symm
      apply Finset.prod_subset
      · intro p hp
        rw [Finset.mem_insert, Finset.mem_range] at hp
        rcases hp with rfl | hp <;> simp only [Finset.mem_range, d] <;> omega
      · intro p hp hnp
        simp only [Finset.mem_range, Finset.mem_insert, not_or] at hp hnp
        have hlarge : 2*n < 3*p := by omega
        change p ^ n.centralBinom.factorization p = 1
        by_cases hpp : p.Prime
        · have hsmall : p ≤ n := by
            by_contra! hnpp
            have hh := h p hpp hnpp
            have heq : p = 2*n := by dsimp [d] at hnp; omega
            rw [heq] at hpp
            exact (Nat.not_prime_mul (by decide : 2 ≠ 1) (by omega : n ≠ 1)) hpp
          rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hsmall hlarge, pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpp, pow_zero]
    have hsmall : (∏ p ∈ Finset.range (2*n/3+1), f p) ≤ (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) := by
      let S := (Finset.range (2*n/3+1)).filter Nat.Prime
      have hprod : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2*n/3+1), f p := by
        apply Finset.prod_filter_of_ne
        intro p _ hne
        by_contra hpp
        exact hne (by simp [f, Nat.factorization_eq_zero_of_not_prime _ hpp])
      rw [← hprod, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
      apply mul_le_mul'
      · refine (Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le
          (k := n) (p := p) (by omega)).trans ?_
        rw [Finset.prod_const]
        apply pow_right_mono₀ (by omega : 1 ≤ 2*n)
        have hsub : S.filter (· ≤ Nat.sqrt (2*n)) ⊆ Finset.Icc 1 (Nat.sqrt (2*n)) := by
          intro p hp
          obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.one_lt.le, hle⟩
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
        refine (Finset.prod_le_prod' (g := fun p => p) fun p hp => ?_).trans ?_
        · obtain ⟨hp, hnle⟩ := Finset.mem_filter.mp hp
          have hpp := (Finset.mem_filter.mp hp).2
          have hppow := Nat.factorization_choose_le_one (n := 2*n) (k := n) (p := p)
            (Nat.sqrt_lt'.mp (not_le.mp hnle))
          simpa [f, Nat.centralBinom] using ((pow_right_mono₀ hpp.one_lt.le hppow).trans_eq (pow_one p))
        · exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) fun p hp _ =>
            (Finset.mem_filter.mp hp).2.one_lt.le
    have htop : f d ≤ 2*n := Nat.pow_factorization_choose_le (by omega)
    have hl := Nat.four_pow_lt_mul_centralBinom n (by omega)
    rw [hfac] at hl
    have hb := strengthened_bertrand_nat hn'
    apply (not_lt_of_ge hb) ?_
    exact hl.trans_le (by
      calc
        _ ≤ n * ((2*n) * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul htop hsmall)
        _ = _ := by ring)
  · by_cases h7 : n < 7
    · exact ⟨7, by norm_num, h7, by omega⟩
    by_cases h11 : n < 11
    · exact ⟨11, by norm_num, h11, by omega⟩
    by_cases h19 : n < 19
    · exact ⟨19, by norm_num, h19, by omega⟩
    by_cases h31 : n < 31
    · exact ⟨31, by norm_num, h31, by omega⟩
    by_cases h59 : n < 59
    · exact ⟨59, by norm_num, h59, by omega⟩
    by_cases h113 : n < 113
    · exact ⟨113, by norm_num, h113, by omega⟩
    by_cases h223 : n < 223
    · exact ⟨223, by norm_num, h223, by omega⟩
    by_cases h443 : n < 443
    · exact ⟨443, by norm_num, h443, by omega⟩
    exact ⟨883, by norm_num, by omega, by omega⟩

namespace OMA.R_oeis_a347391_R1_H1_R1

open OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1 Finset

private theorem nextPrime_le_prime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q < r) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) ≤ r := by
  nth_rw 1 [← Nat.nth_count hr]
  apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have h := Nat.count_monotone (p := Nat.Prime) (Nat.succ_le_of_lt hqr)
  rwa [Nat.count_succ_eq_succ_count_iff.mpr hq] at h

private theorem odd_parent {i k : ℕ} (hk : doudna i = k) (ho : Odd k) :
    A003961 (doudna (i / 2)) = k ∧ doudna (i ^^^ 1) = 2 * doudna (i / 2) := by
  have hi : Even i := by
    by_contra h
    have himod := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    have hsplit : i = 2 * (i / 2) + 1 := by omega
    have hdi : doudna i = 2 * doudna (i / 2) := by
      conv_lhs => rw [hsplit]
      rw [doudna_odd]
    exact ho.not_two_dvd_nat (hk ▸ (hdi ▸ dvd_mul_right 2 _))
  have himod := Nat.even_iff.mp hi
  have hsplit : i = 2 * (i / 2) := by omega
  constructor
  · rw [← doudna_even, ← hsplit, hk]
  · rw [Nat.xor_one_of_even hi]
    conv_lhs => rw [hsplit]
    rw [doudna_odd]

private theorem odd_squarefree_dvd_fifteen {k : ℕ}
    (hk : k ∈ S) (ho : Odd k) (hf : Squarefree k) : k ∣ 15 := by
  obtain ⟨hk0, i, j, d, _, hki, hsj, hj⟩ := hk
  let a := doudna (i / 2)
  obtain ⟨hparent, hsib⟩ := odd_parent hki ho
  have hbound : ∀ p ∈ k.primeFactors, p ≤ 5 := by
    intro b hb
    by_contra! hbad
    have hne : k.primeFactors.Nonempty := ⟨b, hb⟩
    let p := k.primeFactors.max' hne
    have hpm : p ∈ k.primeFactors := Finset.max'_mem _ _
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hmax := Finset.le_max' _ b hb
    have hp5 : 5 < p := hbad.trans_le hmax
    have hpd : p ∣ A003961 a := hparent.symm ▸ Nat.dvd_of_mem_primeFactors hpm
    rw [shift_prod] at hpd
    obtain ⟨q, hq, hqd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) = p :=
      (Nat.prime_dvd_prime_iff_eq hp (nextPrime_prime q)).mp (hp.dvd_of_dvd_pow hqd) |>.symm
    have hq5 : 5 ≤ q := by
      by_contra! h
      interval_cases q <;> try norm_num at hqp
      · have hc : Nat.count Nat.Prime 2 = 0 := by decide
        rw [hc, zero_add, Nat.nth_prime_one_eq_three] at hnext
        omega
      · have hc : Nat.count Nat.Prime 3 = 1 := by decide
        rw [hc, Nat.nth_prime_two_eq_five] at hnext
        omega
    obtain ⟨w, hw, hqw, hwlt⟩ := strengthened_bertrand hq5
    have hpw := nextPrime_le_prime hqp hw hqw
    rw [hnext] at hpw
    have hdq : q ∣ doudna (j / 2 ^ d) := by
      rw [hj, hsib]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
    obtain ⟨r, hr, hqr, hrd⟩ := descendant_prime_ge hqp hdq
    rw [hsj, sigma_squarefree hf] at hrd
    obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hrd
    have hsle : s ≤ p := Finset.le_max' _ _ hs
    have hsp := Nat.prime_of_mem_primeFactors hs
    have hso : s % 2 = 1 := Nat.odd_iff.mp (hsp.odd_of_ne_two fun he =>
      ho.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hs))
    have hsplit : s + 1 = 2 * ((s + 1) / 2) := by omega
    rw [hsplit] at hrs
    have hhalf := (hr.dvd_mul.mp hrs).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
    have hrle := Nat.le_of_dvd (by omega : 0 < (s+1)/2) hhalf
    omega
  have hsub : k.primeFactors ⊆ ({3, 5} : Finset ℕ) := by
    intro q hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hq2 := hq'.two_le
    have hq5 := hbound q hq
    interval_cases q
    · exact False.elim (ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    · simp
    · exact False.elim ((by decide : ¬ (4 : ℕ).Prime) hq')
    · simp
  have hprod : k = ∏ q ∈ k.primeFactors, q := by
    calc
      k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
        Nat.prod_primeFactors_pow_factorization hk0.ne'
      _ = _ := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [Nat.factorization_eq_one_of_squarefree hf (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq), pow_one]
  rw [hprod]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (by decide)

private theorem descendant_double_or_shift (j d : ℕ) :
    doudna j = 2 ^ d * doudna (j / 2 ^ d) ∨
      A003961 (doudna (j / 2 ^ d)) ≤ doudna j := by
  induction d generalizing j with
  | zero => left; simp
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hstep : doudna (j / 2) ≤ doudna j := by
      simpa using (descendant_ge (j := j) (d := 1))
    rcases ih (j/2) with hd | hs
    · by_cases he : j % 2 = 0
      · right
        have hj : j = 2 * (j / 2) := by omega
        conv_rhs => rw [hj]
        rw [doudna_even, hd,
          shift_pow_two_mul (doudna_pos _).ne']
        exact Nat.le_mul_of_pos_left _ (by positivity)
      · left
        have hj : j = 2 * (j / 2) + 1 := by omega
        conv_lhs => rw [hj]
        rw [doudna_odd, hd, mul_assoc]
    · exact Or.inr (hs.trans hstep)

private theorem odd_member_split {k : ℕ} (hk : k ∈ S) (ho : Odd k) :
    (∃ a b : ℕ, 0 < a ∧ A003961 a = k ∧ ArithmeticFunction.sigma 1 k = 2 ^ (b + 1) * a) ∨
      3 * k ≤ ArithmeticFunction.sigma 1 k := by
  obtain ⟨_, i, j, d, _, hki, hsj, hj⟩ := hk
  obtain ⟨hpar, hsib⟩ := odd_parent hki ho
  have sh : doudna (j / 2 ^ d) = 2 * doudna (i / 2) := hj ▸ hsib
  rcases descendant_double_or_shift j d with h | h
  · left
    refine ⟨doudna (i / 2), d, doudna_pos _, hpar, ?_⟩
    rw [← hsj, h, sh, pow_succ, mul_assoc]
  · right
    rw [sh] at h
    change A003961 (2 ^ (1 : ℕ) * doudna (i / 2)) ≤ doudna j at h
    rw [shift_pow_two_mul (doudna_pos _).ne', hpar, pow_one, hsj] at h
    exact h


private theorem prime_power_sigma_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (∑ e ∈ Finset.range (a + 1), (p : ℚ) ^ e) ≤ (p : ℚ) ^ a * (p / ((p : ℚ) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h := geom_sum_mul (p : ℚ) (a + 1)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by linarith : 0 < (p : ℚ) - 1)).mpr
  rw [h, pow_succ]
  linarith

private theorem sigma_le_prime_ratios {k : ℕ} (hk : k ≠ 0) :
    (ArithmeticFunction.sigma 1 k : ℚ) ≤
      (k : ℚ) * ∏ p ∈ k.primeFactors, ((p : ℚ) / (p - 1)) := by
  have hkprod : (k : ℚ) = ∏ p ∈ k.primeFactors, (p : ℚ) ^ k.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hk
  have hs : (ArithmeticFunction.sigma 1 k : ℚ) =
      ∏ p ∈ k.primeFactors, ∑ e ∈ Finset.range (k.factorization p + 1), (p : ℚ) ^ e := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk]
    push_cast
    simp
  rw [hs, hkprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity)
    (fun p hp => prime_power_sigma_le (Nat.prime_of_mem_primeFactors hp) _)

private theorem eight_of_abundancy {k : ℕ} (ho : Odd k)
    (ha : 3 * k ≤ ArithmeticFunction.sigma 1 k) : 8 ≤ k.primeFactors.card := by
  let E : Finset ℕ := {3, 5, 7, 11, 13, 17}
  let base : ℚ := 19 / 18
  let weight (p : ℕ) : ℚ :=
    if p ∈ E then (p : ℚ) / ((p : ℚ) - 1) / base else 1
  have hbase : 1 ≤ base := by norm_num [base]
  have hw (p : ℕ) : 1 ≤ weight p := by
    by_cases h : p ∈ E
    · simp [E] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, base, E]
    · simp [weight, h]
  have hrat (p : ℕ) (hp : p ∈ k.primeFactors) :
      (p : ℚ) / ((p : ℚ) - 1) ≤ weight p * base := by
    by_cases h : p ∈ E
    · simp only [weight, h, if_true]
      rw [div_mul_cancel₀ _ (by norm_num [base])]
    · simp only [weight, h, if_false, one_mul]
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp19 : 19 ≤ p := by
        by_contra! hsmall
        have htable : ∀ t : Fin 19, t.val.Prime → t.val ≠ 2 → t.val ∈ E := by decide
        exact h (htable ⟨p, hsmall⟩ hprime hne)
      have hp19' : (19 : ℚ) ≤ p := by exact_mod_cast hp19
      apply (div_le_iff₀ (by linarith : 0 < (p : ℚ) - 1)).mpr
      dsimp [base]
      linarith
  have hwprod : (∏ p ∈ k.primeFactors, weight p) ≤ ∏ p ∈ E, weight p := by
    have himage : (∏ p ∈ k.primeFactors ∩ E, weight p) = ∏ p ∈ k.primeFactors, weight p := by
      apply Finset.prod_subset Finset.inter_subset_left
      intro p hp hpnot
      have hpE : p ∉ E := fun h => hpnot (Finset.mem_inter.mpr ⟨hp, h⟩)
      simp [weight, hpE]
    rw [← himage]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => zero_le_one.trans (hw p)) (fun p _ _ => hw p)
  by_contra! hc
  have hr : (∏ p ∈ k.primeFactors, (p : ℚ) / ((p : ℚ) - 1)) < 3 := calc
    _ ≤ ∏ p ∈ k.primeFactors, weight p * base :=
      Finset.prod_le_prod (fun p hp => by
        have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
        have hp2' : (2 : ℚ) ≤ p := by exact_mod_cast hp2
        exact div_nonneg (by positivity) (by linarith)) hrat
    _ = (∏ p ∈ k.primeFactors, weight p) * base ^ k.primeFactors.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (∏ p ∈ E, weight p) * base ^ 7 :=
      mul_le_mul hwprod (pow_le_pow_right₀ hbase (by omega))
        (pow_nonneg (zero_le_one.trans hbase) _)
        (Finset.prod_nonneg fun p _ => (zero_le_one.trans (hw p)))
    _ < 3 := by norm_num [E, weight, base, Finset.prod_insert]
  have hsig := sigma_le_prime_ratios ho.pos.ne'
  have hkq : (0 : ℚ) < k := by exact_mod_cast ho.pos
  have ha' : 3 * (k : ℚ) ≤ (ArithmeticFunction.sigma 1 k : ℚ) := by exact_mod_cast ha
  have hh := mul_lt_mul_of_pos_left hr hkq
  linarith


private theorem shift_mul_cert {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  unfold A003961
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

private theorem shift_prime_pow_cert {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcount : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1) (e : ℕ) :
    A003961 (p^e) = q^e := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index, ← hcount, Nat.nth_count hq]
  exact pow_zero _

private theorem shift_product_cert (f : List (ℕ × ℕ × ℕ))
    (hf : ∀ t ∈ f, t.1.Prime ∧ t.2.1.Prime ∧
      Nat.count Nat.Prime t.2.1 = Nat.count Nat.Prime t.1 + 1) :
    A003961 (f.map (fun t => t.1 ^ t.2.2)).prod = (f.map (fun t => t.2.1 ^ t.2.2)).prod := by
  induction f with
  | nil => simp [A003961]
  | cons t ts ih =>
    have ht := hf t (by simp)
    have hts : ∀ u ∈ ts, u.1.Prime ∧ u.2.1.Prime ∧
        Nat.count Nat.Prime u.2.1 = Nat.count Nat.Prime u.1 + 1 :=
      fun u hu => hf u (List.mem_cons_of_mem _ hu)
    have hne : (ts.map (fun u => u.1 ^ u.2.2)).prod ≠ 0 := by
      exact List.prod_ne_zero (by
        intro hx
        obtain ⟨u, hu, hzero⟩ := List.mem_map.mp hx
        exact pow_ne_zero _ (hts u hu).1.ne_zero hzero)
    simp only [List.map_cons, List.prod_cons]
    rw [shift_mul_cert (pow_ne_zero _ ht.1.ne_zero) hne,
      shift_prime_pow_cert ht.1 ht.2.1 ht.2.2, ih hts]

private theorem sigma_prime_power_cert {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ArithmeticFunction.sigma 1 (p^e) = (p^(e+1)-1)/(p-1) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  rw [← geom_sum_mul_of_one_le hp.one_le]
  exact (Nat.mul_div_cancel _ (by have := hp.one_lt; omega)).symm

private theorem sigma_product_cert (f : List (ℕ × ℕ))
    (hf : ∀ t ∈ f, t.1.Prime) (hnd : (f.map Prod.fst).Nodup) :
    ArithmeticFunction.sigma 1 (f.map (fun t => t.1 ^ t.2)).prod =
      (f.map (fun t => (t.1^(t.2+1)-1)/(t.1-1))).prod := by
  induction f with
  | nil => simp
  | cons t ts ih =>
    have ht := hf t (by simp)
    have hts : ∀ u ∈ ts, u.1.Prime := fun u hu => hf u (List.mem_cons_of_mem _ hu)
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hc : (t.1^t.2).Coprime (ts.map (fun u => u.1 ^ u.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hne : t.1 ≠ u.1 := fun h => hnot (List.mem_map.mpr ⟨u, hu, h.symm⟩)
      exact (((Nat.coprime_primes ht (hts u hu)).mpr hne).pow_left _).pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_prime_power_cert ht, ih hts hnd']

private theorem right_path_cert (i d : ℕ) :
    doudna (2^d * (i+1) - 1) = 2^d * doudna i := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : 0 < 2^d * (i+1) := by positivity
    have heq : 2^(d+1) * (i+1) - 1 = 2*(2^d*(i+1)-1)+1 := by
      rw [pow_succ', mul_assoc]
      omega
    rw [heq, doudna_odd, ih, pow_succ', mul_assoc]

private theorem mem_of_right_sibling_cert {k i d : ℕ} (hi : 0 < i)
    (hk : doudna (2*i) = k)
    (hs : ArithmeticFunction.sigma 1 k = 2^(d+1) * doudna i) : k ∈ S := by
  let j := 2^d * (2*i+1+1) - 1
  refine ⟨hk ▸ doudna_pos _, 2*i, j, d, by omega, hk, ?_, ?_⟩
  · rw [show j = 2^d * ((2*i+1)+1)-1 by rfl, right_path_cert, doudna_odd,
      hs, pow_succ, mul_assoc]
  · have hpos : 0 < 2^d := by positivity
    have hsplit : j = 2^d * (2*i+1) + (2^d-1) := by
      dsimp [j]
      rw [mul_add, mul_one]
      omega
    rw [hsplit, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [Nat.xor_one_of_even ⟨i, two_mul i⟩]


private theorem shift_finset_prod_cert (P : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ P, f p ≠ 0) : A003961 (∏ p ∈ P, f p) = ∏ p ∈ P, A003961 (f p) := by
  induction P using Finset.induction_on with
  | empty => simp [A003961]
  | insert p P hp ih =>
    have hfp := hf p (Finset.mem_insert_self _ _)
    have hP : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      shift_mul_cert hfp (Finset.prod_ne_zero_iff.mpr hP), ih hP]

private theorem doudna_surj_positive (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, doudna i = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · refine ⟨0, ?_⟩
      rw [doudna.eq_def, hn1]
      simp
    have hn' : 1 < n := by omega
    by_cases hnEven : Even n
    · obtain ⟨i, hi⟩ := ih (n/2) (by omega) (by omega)
      have hnmod := Nat.even_iff.mp hnEven
      exact ⟨2*i+1, by rw [doudna_odd, hi]; omega⟩
    have hnOdd := Nat.not_even_iff_odd.mp hnEven
    let pred (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)
    have hpred (p : ℕ) (hp : p ∈ n.primeFactors) :
        (pred p).Prime ∧ pred p < p ∧ Nat.count Nat.Prime p = Nat.count Nat.Prime (pred p) + 1 := by
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun he => hnOdd.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp)
      have hp2 := hprime.two_le
      have hcount := Nat.count_monotone (p := Nat.Prime) (show 2 + 1 ≤ p by omega)
      rw [Nat.count_succ_eq_succ_count_iff.mpr Nat.prime_two] at hcount
      have hcountpos : 0 < Nat.count Nat.Prime p := by omega
      refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_, ?_⟩
      · change Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) < p
        have hlt : Nat.count Nat.Prime p - 1 < Nat.count Nat.Prime p := by omega
        simpa only [Nat.nth_count hprime] using
          Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
      · dsimp [pred]
        rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime,
          Nat.sub_add_cancel hcountpos]
    let a := ∏ p ∈ n.primeFactors, pred p ^ n.factorization p
    have ha : 0 < a :=
      Finset.prod_pos fun p hp => pow_pos (hpred p hp).1.pos _
    have ha_lt : a < n := by
      calc
        a < ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          apply Finset.prod_lt_prod
          · exact fun p hp => pow_pos (hpred p hp).1.pos _
          · exact fun p hp => Nat.pow_le_pow_left (hpred p hp).2.1.le _
          · obtain ⟨p,hp⟩ := Nat.nonempty_primeFactors.mpr hn'
            have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
              hn.ne' (Nat.dvd_of_mem_primeFactors hp)
            exact ⟨p, hp, Nat.pow_lt_pow_left (hpred p hp).2.1 hpos.ne'⟩
        _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    obtain ⟨i, hi⟩ := ih a ha_lt ha
    refine ⟨2*i, ?_⟩
    rw [doudna_even, hi]
    calc
      A003961 a = ∏ p ∈ n.primeFactors, A003961 (pred p ^ n.factorization p) :=
        shift_finset_prod_cert _ _ (fun p hp => pow_ne_zero _ (hpred p hp).1.ne_zero)
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨hprime, _, hc⟩ := hpred p hp
        exact shift_prime_pow_cert hprime (Nat.prime_of_mem_primeFactors hp) hc _
      _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

private theorem mem_of_shift_and_doublings_cert {k a d : ℕ} (ha : 1 < a)
    (hk : A003961 a = k)
    (hs : ArithmeticFunction.sigma 1 k = 2^(d+1) * a) : k ∈ S := by
  obtain ⟨i, hi⟩ := doudna_surj_positive a (by omega)
  have hi0 : 0 < i := by
    by_contra! h
    have he : i = 0 := by omega
    subst i
    rw [doudna.eq_def] at hi
    simp at hi
    omega
  apply mem_of_right_sibling_cert (d := d) hi0
  · rw [doudna_even, hi, hk]
  · rwa [hi]

set_option maxRecDepth 8192 in
private theorem rank_2 : Nat.Prime 2 ∧ Nat.count Nat.Prime 2 = 0 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_3 : Nat.Prime 3 ∧ Nat.count Nat.Prime 3 = 1 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_5 : Nat.Prime 5 ∧ Nat.count Nat.Prime 5 = 2 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_7 : Nat.Prime 7 ∧ Nat.count Nat.Prime 7 = 3 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_11 : Nat.Prime 11 ∧ Nat.count Nat.Prime 11 = 4 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_13 : Nat.Prime 13 ∧ Nat.count Nat.Prime 13 = 5 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_17 : Nat.Prime 17 ∧ Nat.count Nat.Prime 17 = 6 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_19 : Nat.Prime 19 ∧ Nat.count Nat.Prime 19 = 7 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_23 : Nat.Prime 23 ∧ Nat.count Nat.Prime 23 = 8 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_29 : Nat.Prime 29 ∧ Nat.count Nat.Prime 29 = 9 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_31 : Nat.Prime 31 ∧ Nat.count Nat.Prime 31 = 10 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_37 : Nat.Prime 37 ∧ Nat.count Nat.Prime 37 = 11 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_41 : Nat.Prime 41 ∧ Nat.count Nat.Prime 41 = 12 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_43 : Nat.Prime 43 ∧ Nat.count Nat.Prime 43 = 13 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_53 : Nat.Prime 53 ∧ Nat.count Nat.Prime 53 = 15 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_59 : Nat.Prime 59 ∧ Nat.count Nat.Prime 59 = 16 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_61 : Nat.Prime 61 ∧ Nat.count Nat.Prime 61 = 17 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_67 : Nat.Prime 67 ∧ Nat.count Nat.Prime 67 = 18 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_71 : Nat.Prime 71 ∧ Nat.count Nat.Prime 71 = 19 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_73 : Nat.Prime 73 ∧ Nat.count Nat.Prime 73 = 20 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_79 : Nat.Prime 79 ∧ Nat.count Nat.Prime 79 = 21 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_83 : Nat.Prime 83 ∧ Nat.count Nat.Prime 83 = 22 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_131 : Nat.Prime 131 ∧ Nat.count Nat.Prime 131 = 31 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_137 : Nat.Prime 137 ∧ Nat.count Nat.Prime 137 = 32 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_307 : Nat.Prime 307 ∧ Nat.count Nat.Prime 307 = 62 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_311 : Nat.Prime 311 ∧ Nat.count Nat.Prime 311 = 63 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_313 : Nat.Prime 313 ∧ Nat.count Nat.Prime 313 = 64 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_317 : Nat.Prime 317 ∧ Nat.count Nat.Prime 317 = 65 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_521 : Nat.Prime 521 ∧ Nat.count Nat.Prime 521 = 97 :=
  ⟨by norm_num, by decide⟩

set_option maxRecDepth 8192 in
private theorem rank_523 : Nat.Prime 523 ∧ Nat.count Nat.Prime 523 = 98 :=
  ⟨by norm_num, by decide⟩

private theorem consecutive_rank {p q r : ℕ}
    (hp : p.Prime ∧ Nat.count Nat.Prime p = r)
    (hq : q.Prime ∧ Nat.count Nat.Prime q = r + 1) :
    p.Prime ∧ q.Prime ∧ Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 :=
  ⟨hp.1, hq.1, hq.2.trans (congrArg (· + 1) hp.2).symm⟩

private theorem member_17209581525 : 17209581525 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 1100127132) (d := 4) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 2), (3, 5, 2), (13, 17, 2), (19, 23, 1), (31, 37, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_13 rank_17, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 2), (5, 2), (17, 2), (23, 1), (37, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_17.1, rank_23.1, rank_37.1, rank_311.1]

private theorem member_2002722997275 : 2002722997275 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 10710564480) (d := 8) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 2), (5, 7, 1), (7, 11, 1), (11, 13, 1), (19, 23, 1), (31, 37, 1), (41, 43, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_41 rank_43]
  · apply sigma_product_cert [(3, 7), (5, 2), (7, 1), (11, 1), (13, 1), (23, 1), (37, 1), (43, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_23.1, rank_37.1, rank_43.1]

private theorem member_2595181495725 : 2595181495725 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 53212286160) (d := 6) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 2), (5, 7, 1), (11, 13, 2), (17, 19, 1), (19, 23, 1), (31, 37, 1), (61, 67, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_11 rank_13, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_61 rank_67]
  · apply sigma_product_cert [(3, 4), (5, 2), (7, 1), (13, 2), (19, 1), (23, 1), (37, 1), (67, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_13.1, rank_19.1, rank_23.1, rank_37.1, rank_67.1]

private theorem member_23663174596875 : 23663174596875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 207924027948) (d := 7) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 2), (3, 5, 5), (7, 11, 1), (13, 17, 2), (19, 23, 1), (31, 37, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_7 rank_11, consecutive_rank rank_13 rank_17, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 2), (5, 5), (11, 1), (17, 2), (23, 1), (37, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_11.1, rank_17.1, rank_23.1, rank_37.1, rank_311.1]

private theorem member_98133426866475 : 98133426866475 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 267764112000) (d := 9) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 2), (5, 7, 3), (7, 11, 1), (11, 13, 1), (19, 23, 1), (31, 37, 1), (41, 43, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_41 rank_43]
  · apply sigma_product_cert [(3, 7), (5, 2), (7, 3), (11, 1), (13, 1), (23, 1), (37, 1), (43, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_23.1, rank_37.1, rank_43.1]

private theorem member_127163893290525 : 127163893290525 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 1330307154000) (d := 7) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 2), (5, 7, 3), (11, 13, 2), (17, 19, 1), (19, 23, 1), (31, 37, 1), (61, 67, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_11 rank_13, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_61 rank_67]
  · apply sigma_product_cert [(3, 4), (5, 2), (7, 3), (13, 2), (19, 1), (23, 1), (37, 1), (67, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_13.1, rank_19.1, rank_23.1, rank_37.1, rank_67.1]

private theorem member_492117394278125 : 492117394278125 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 3354599891475) (d := 7) (by decide) ?_ ?_
  · apply shift_product_cert [(3, 5, 5), (5, 7, 2), (7, 11, 2), (19, 23, 3), (31, 37, 1), (53, 59, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_53 rank_59]
  · apply sigma_product_cert [(5, 5), (7, 2), (11, 2), (23, 3), (37, 1), (59, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_5.1, rank_7.1, rank_11.1, rank_23.1, rank_37.1, rank_59.1]

private theorem member_755853982734375 : 755853982734375 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 1792239064200) (d := 9) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 3), (3, 5, 7), (5, 7, 2), (13, 17, 1), (19, 23, 1), (53, 59, 1), (313, 317, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_13 rank_17, consecutive_rank rank_19 rank_23, consecutive_rank rank_53 rank_59, consecutive_rank rank_313 rank_317]
  · apply sigma_product_cert [(3, 3), (5, 7), (7, 2), (17, 1), (23, 1), (59, 1), (317, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_17.1, rank_23.1, rank_59.1, rank_317.1]

private theorem member_1057595418754875 : 1057595418754875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 2830371223680) (d := 9) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 3), (5, 7, 1), (7, 11, 1), (11, 13, 1), (13, 17, 2), (41, 43, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_41 rank_43, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 7), (5, 3), (7, 1), (11, 1), (13, 1), (17, 2), (43, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_43.1, rank_311.1]

private theorem member_1370460150730125 : 1370460150730125 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 14061866092560) (d := 7) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 3), (5, 7, 1), (11, 13, 2), (13, 17, 2), (17, 19, 1), (61, 67, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_17 rank_19, consecutive_rank rank_61 rank_67, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 4), (5, 3), (7, 1), (13, 2), (17, 2), (19, 1), (67, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_13.1, rank_17.1, rank_19.1, rank_67.1, rank_311.1]

private theorem member_1476352182834375 : 1476352182834375 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 6709199782950) (d := 8) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 1), (3, 5, 5), (5, 7, 2), (7, 11, 2), (19, 23, 3), (31, 37, 1), (53, 59, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_53 rank_59]
  · apply sigma_product_cert [(3, 1), (5, 5), (7, 2), (11, 2), (23, 3), (37, 1), (59, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_23.1, rank_37.1, rank_59.1]

private theorem member_3568374556621875 : 3568374556621875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 10057122084240) (d := 9) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 5), (5, 7, 1), (7, 11, 1), (11, 13, 2), (17, 19, 1), (19, 23, 1), (31, 37, 1), (61, 67, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_61 rank_67]
  · apply sigma_product_cert [(3, 4), (5, 5), (7, 1), (11, 1), (13, 2), (19, 1), (23, 1), (37, 1), (67, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_19.1, rank_23.1, rank_37.1, rank_67.1]

private theorem member_51822175518988875 : 51822175518988875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 70759280592000) (d := 10) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 3), (5, 7, 3), (7, 11, 1), (11, 13, 1), (13, 17, 2), (41, 43, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_41 rank_43, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 7), (5, 3), (7, 3), (11, 1), (13, 1), (17, 2), (43, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_43.1, rank_311.1]

private theorem member_67152547385776125 : 67152547385776125 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 351546652314000) (d := 8) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 3), (5, 7, 3), (11, 13, 2), (13, 17, 2), (17, 19, 1), (61, 67, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_17 rank_19, consecutive_rank rank_61 rank_67, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 4), (5, 3), (7, 3), (13, 2), (17, 2), (19, 1), (67, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_13.1, rank_17.1, rank_19.1, rank_67.1, rank_311.1]

private theorem member_174850353274471875 : 174850353274471875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 251428052106000) (d := 10) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 5), (5, 7, 3), (7, 11, 1), (11, 13, 2), (17, 19, 1), (19, 23, 1), (31, 37, 1), (61, 67, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_61 rank_67]
  · apply sigma_product_cert [(3, 4), (5, 5), (7, 3), (11, 1), (13, 2), (19, 1), (23, 1), (37, 1), (67, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_19.1, rank_23.1, rank_37.1, rank_67.1]

private theorem member_267571640944983375 : 267571640944983375 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 376439372749440) (d := 10) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 3), (5, 7, 1), (7, 11, 2), (11, 13, 1), (13, 17, 2), (19, 23, 1), (41, 43, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_19 rank_23, consecutive_rank rank_41 rank_43, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 7), (5, 3), (7, 1), (11, 2), (13, 1), (17, 2), (23, 1), (43, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_23.1, rank_43.1, rank_311.1]

private theorem member_1191488295959836875 : 1191488295959836875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 1731705308292960) (d := 10) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 5), (3, 5, 4), (5, 7, 1), (7, 11, 3), (11, 13, 1), (13, 17, 1), (17, 19, 1), (37, 41, 1), (61, 67, 1), (71, 73, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_17 rank_19, consecutive_rank rank_37 rank_41, consecutive_rank rank_61 rank_67, consecutive_rank rank_71 rank_73]
  · apply sigma_product_cert [(3, 5), (5, 4), (7, 1), (11, 3), (13, 1), (17, 1), (19, 1), (41, 1), (67, 1), (73, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_19.1, rank_41.1, rank_67.1, rank_73.1]

private theorem member_11380250282478721875 : 11380250282478721875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 15282877524251400) (d := 10) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 3), (3, 5, 5), (5, 7, 2), (7, 11, 3), (17, 19, 1), (19, 23, 2), (31, 37, 1), (61, 67, 1), (79, 83, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_31 rank_37, consecutive_rank rank_61 rank_67, consecutive_rank rank_79 rank_83]
  · apply sigma_product_cert [(3, 3), (5, 5), (7, 2), (11, 3), (19, 1), (23, 2), (37, 1), (67, 1), (83, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_19.1, rank_23.1, rank_37.1, rank_67.1, rank_83.1]

private theorem member_13111010406304185375 : 13111010406304185375 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 9410984318736000) (d := 11) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 3), (5, 7, 3), (7, 11, 2), (11, 13, 1), (13, 17, 2), (19, 23, 1), (41, 43, 1), (307, 311, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_19 rank_23, consecutive_rank rank_41 rank_43, consecutive_rank rank_307 rank_311]
  · apply sigma_product_cert [(3, 7), (5, 3), (7, 3), (11, 2), (13, 1), (17, 2), (23, 1), (43, 1), (311, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_23.1, rank_43.1, rank_311.1]

private theorem member_58382926502032006875 : 58382926502032006875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 43292632707324000) (d := 11) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 5), (3, 5, 4), (5, 7, 3), (7, 11, 3), (11, 13, 1), (13, 17, 1), (17, 19, 1), (37, 41, 1), (61, 67, 1), (71, 73, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_17 rank_19, consecutive_rank rank_37 rank_41, consecutive_rank rank_61 rank_67, consecutive_rank rank_71 rank_73]
  · apply sigma_product_cert [(3, 5), (5, 4), (7, 3), (11, 3), (13, 1), (17, 1), (19, 1), (41, 1), (67, 1), (73, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_19.1, rank_41.1, rank_67.1, rank_73.1]

private theorem member_1990383341145350479453125 : 1990383341145350479453125 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 361303552226983766400) (d := 13) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 7), (3, 5, 7), (5, 7, 2), (7, 11, 1), (11, 13, 1), (13, 17, 2), (19, 23, 1), (41, 43, 1), (53, 59, 1), (307, 311, 1), (313, 317, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_19 rank_23, consecutive_rank rank_41 rank_43, consecutive_rank rank_53 rank_59, consecutive_rank rank_307 rank_311, consecutive_rank rank_313 rank_317]
  · apply sigma_product_cert [(3, 7), (5, 7), (7, 2), (11, 1), (13, 1), (17, 2), (23, 1), (43, 1), (59, 1), (311, 1), (317, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_23.1, rank_43.1, rank_59.1, rank_311.1, rank_317.1]

private theorem member_2579191442534993742421875 : 2579191442534993742421875 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 1795030322409931978800) (d := 11) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 4), (3, 5, 7), (5, 7, 2), (11, 13, 2), (13, 17, 2), (17, 19, 1), (19, 23, 1), (53, 59, 1), (61, 67, 1), (307, 311, 1), (313, 317, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_53 rank_59, consecutive_rank rank_61 rank_67, consecutive_rank rank_307 rank_311, consecutive_rank rank_313 rank_317]
  · apply sigma_product_cert [(3, 4), (5, 7), (7, 2), (13, 2), (17, 2), (19, 1), (23, 1), (59, 1), (67, 1), (311, 1), (317, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_13.1, rank_17.1, rank_19.1, rank_23.1, rank_59.1, rank_67.1, rank_311.1, rank_317.1]

private theorem member_1245621031050742223887775390625 : 1245621031050742223887775390625 ∈ S := by
  refine mem_of_shift_and_doublings_cert (a := 62753900109181960055176800) (d := 15) (by decide) ?_ ?_
  · apply shift_product_cert [(2, 3, 5), (3, 5, 9), (5, 7, 2), (7, 11, 3), (11, 13, 1), (13, 17, 1), (17, 19, 1), (19, 23, 1), (23, 29, 1), (37, 41, 1), (61, 67, 1), (71, 73, 1), (131, 137, 1), (521, 523, 1)]
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [consecutive_rank rank_2 rank_3, consecutive_rank rank_3 rank_5, consecutive_rank rank_5 rank_7, consecutive_rank rank_7 rank_11, consecutive_rank rank_11 rank_13, consecutive_rank rank_13 rank_17, consecutive_rank rank_17 rank_19, consecutive_rank rank_19 rank_23, consecutive_rank rank_23 rank_29, consecutive_rank rank_37 rank_41, consecutive_rank rank_61 rank_67, consecutive_rank rank_71 rank_73, consecutive_rank rank_131 rank_137, consecutive_rank rank_521 rank_523]
  · apply sigma_product_cert [(3, 5), (5, 9), (7, 2), (11, 3), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (41, 1), (67, 1), (73, 1), (137, 1), (523, 1)] _ (by decide)
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rank_3.1, rank_5.1, rank_7.1, rank_11.1, rank_13.1, rank_17.1, rank_19.1, rank_23.1, rank_29.1, rank_41.1, rank_67.1, rank_73.1, rank_137.1, rank_523.1]

/-- Certified odd terms beyond the range of the original OEIS table. -/
theorem large_odd_terms : ∀ k ∈ ([17209581525, 2002722997275, 2595181495725, 23663174596875, 98133426866475, 127163893290525, 492117394278125, 755853982734375, 1057595418754875, 1370460150730125, 1476352182834375, 3568374556621875, 51822175518988875, 67152547385776125, 174850353274471875, 267571640944983375, 1191488295959836875, 11380250282478721875, 13111010406304185375, 58382926502032006875, 1990383341145350479453125, 2579191442534993742421875, 1245621031050742223887775390625] : List ℕ), k ∈ S := by
  intro k hk
  simp at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact member_17209581525
  · exact member_2002722997275
  · exact member_2595181495725
  · exact member_23663174596875
  · exact member_98133426866475
  · exact member_127163893290525
  · exact member_492117394278125
  · exact member_755853982734375
  · exact member_1057595418754875
  · exact member_1370460150730125
  · exact member_1476352182834375
  · exact member_3568374556621875
  · exact member_51822175518988875
  · exact member_67152547385776125
  · exact member_174850353274471875
  · exact member_267571640944983375
  · exact member_1191488295959836875
  · exact member_11380250282478721875
  · exact member_13111010406304185375
  · exact member_58382926502032006875
  · exact member_1990383341145350479453125
  · exact member_2579191442534993742421875
  · exact member_1245621031050742223887775390625
/-- Nonsquarefree odd terms whose divisor sum is reached by doublings. -/
def H1 : Prop :=
  {k ∈ S | Odd k ∧ ¬ Squarefree k ∧
    ∃ a b : ℕ, 0 < a ∧ A003961 a = k ∧
      ArithmeticFunction.sigma 1 k = 2 ^ (b + 1) * a}.Finite

/-- Nonsquarefree odd terms of abundancy at least three have at least eight prime factors. -/
def H2 : Prop :=
  {k ∈ S | Odd k ∧ ¬ Squarefree k ∧
    3 * k ≤ ArithmeticFunction.sigma 1 k ∧ 8 ≤ k.primeFactors.card}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a347391_R1.H1 := by
  intro h1 h2
  have small : {k ∈ S | Odd k ∧ Squarefree k}.Finite :=
    (Set.finite_Iic 15).subset (by
      rintro k ⟨hk, ho, hf⟩
      exact Nat.le_of_dvd (by decide : 0 < 15) (odd_squarefree_dvd_fifteen hk ho hf))
  refine (small.union (h1.union h2)).subset ?_
  rintro k ⟨hk, ho⟩
  by_cases hf : Squarefree k
  · exact Or.inl ⟨hk, ho, hf⟩
  · rcases odd_member_split hk ho with h | h
    · exact Or.inr (Or.inl ⟨hk, ho, hf, h⟩)
    · exact Or.inr (Or.inr ⟨hk, ho, hf, h, eight_of_abundancy ho h⟩)

theorem remaining_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a347391_R1.H1 :=
  ⟨fun h => main h.1 h.2, fun h =>
    ⟨h.subset (fun _ hx => ⟨hx.1, hx.2.1⟩),
      h.subset (fun _ hx => ⟨hx.1, hx.2.1⟩)⟩⟩

end OMA.R_oeis_a347391_R1_H1_R1
