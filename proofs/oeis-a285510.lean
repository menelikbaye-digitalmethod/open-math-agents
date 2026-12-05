import OMAStatements.S_oeis_a285510
import Mathlib

/-!
Proof of a(n) ~ n for A285510.

1. If a prime q = 3 (mod 4) divides k > 0 then k is a term: the squarefree divisors number
   2^omega(k) and sum to the product of (1+p) over the primes p dividing k (`mem_S`).
2. The sum of 1/p over the primes p = 3 (mod 4) diverges (`not_summable_g`), derived from the
   lower bound for the L-series of the von Mangoldt function on a residue class in Mathlib
   (`LSeries_residueClass_lower_bound`) by an elementary tail argument.
3. Hence the non-terms have density 0 (`dens`): they are coprime to any finite product M of such
   primes, and phi(M)/M is at most exp(-sum 1/p).
4. Counting: a(n) + 1 = n + (number of non-terms below a(n)), which gives a(n)/n -> 1 (`final`).
-/

namespace A285510

open Filter Topology ArithmeticFunction vonMangoldt

noncomputable def g (n : ℕ) : ℝ := if n.Prime ∧ n % 4 = 3 then 1 / (n : ℝ) else 0

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by unfold g; split_ifs <;> positivity

lemma unit3 : IsUnit (3 : ZMod 4) := by decide

noncomputable def P (x : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then residueClass (3 : ZMod 4) n else 0) / (n : ℝ) ^ x

noncomputable def Q (x : ℝ) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass (3 : ZMod 4) n) / (n : ℝ) ^ x

lemma P_nonneg (x : ℝ) (n : ℕ) : 0 ≤ P x n := by
  unfold P; have := residueClass_nonneg (3 : ZMod 4) n
  split_ifs <;> positivity

lemma Q_nonneg (x : ℝ) (n : ℕ) : 0 ≤ Q x n := by
  unfold Q; have := residueClass_nonneg (3 : ZMod 4) n
  split_ifs <;> positivity

lemma PQ (x : ℝ) (n : ℕ) : P x n + Q x n = residueClass (3 : ZMod 4) n / (n : ℝ) ^ x := by
  unfold P Q; split_ifs <;> ring

lemma res_prime {n : ℕ} (hn : n.Prime) :
    residueClass (3 : ZMod 4) n = if n % 4 = 3 then Real.log n else 0 := by
  have h3 : ((n : ZMod 4) = 3) ↔ n % 4 = 3 := by
    have : (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) := by norm_cast
    rw [this, ZMod.natCast_eq_natCast_iff']
  unfold residueClass
  rw [Set.indicator_apply]
  simp only [Set.mem_ofPred_eq, h3, vonMangoldt_apply_prime hn]

lemma P_le_g (x : ℝ) (hx : 1 < x) (n : ℕ) : P x n ≤ g n / (x - 1) := by
  have hx1 : 0 < x - 1 := by linarith
  unfold P g
  by_cases hn : n.Prime
  · rw [if_pos hn, res_prime hn]
    by_cases h3 : n % 4 = 3
    · rw [if_pos h3, if_pos ⟨hn, h3⟩]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.pos
      have h1 := Real.log_le_rpow_div hn0.le hx1
      have h2 : (n : ℝ) ^ x = (n : ℝ) ^ (x - 1) * n := by
        rw [← Real.rpow_add_one hn0.ne']; ring_nf
      have hp : 0 < (n : ℝ) ^ (x - 1) := Real.rpow_pos_of_pos hn0 _
      rw [h2, div_le_div_iff₀ (by positivity) hx1]
      rw [le_div_iff₀ hx1] at h1
      have h5 : 1 / (n : ℝ) * ((n : ℝ) ^ (x - 1) * n) = (n : ℝ) ^ (x - 1) := by
        field_simp
      rw [h5]; exact h1
    · rw [if_neg h3, if_neg (by tauto)]; simp
  · rw [if_neg hn, if_neg (by tauto)]; simp

lemma P_le_one (x : ℝ) (hx : 1 < x) (n : ℕ) : P x n ≤ P 1 n := by
  unfold P
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Nat.not_prime_zero]
  · have hr : 0 ≤ (if n.Prime then residueClass (3 : ZMod 4) n else 0) := by
      have := residueClass_nonneg (3 : ZMod 4) n
      split_ifs <;> positivity
    refine div_le_div_of_nonneg_left hr (by simpa using hn) ?_
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.le

lemma Q_le_one (x : ℝ) (hx : 1 < x) (n : ℕ) :
    Q x n ≤ (if n.Prime then 0 else residueClass (3 : ZMod 4) n) / n := by
  unfold Q
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Nat.not_prime_zero]
  · have hr : 0 ≤ (if n.Prime then 0 else residueClass (3 : ZMod 4) n) := by
      have := residueClass_nonneg (3 : ZMod 4) n
      split_ifs <;> positivity
    refine div_le_div_of_nonneg_left hr (by exact_mod_cast hn) ?_
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.le

theorem not_summable_g : ¬ Summable g := by
  intro hg
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound unit3
  have hH := summable_residueClass_non_primes_div (3 : ZMod 4)
  obtain ⟨N, hN⟩ : ∃ N, ∑' k, g (k + N) < 1 / 4 :=
    ((tendsto_sum_nat_add g).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have key : ∀ x : ℝ, x ∈ Set.Ioc (1 : ℝ) 2 → (1 / 2) / (x - 1) - C ≤
      (∑ n ∈ Finset.range N, P 1 n) + (1 / 4) / (x - 1) +
        ∑' n : ℕ, (if n.Prime then 0 else residueClass (3 : ZMod 4) n) / (n : ℝ) := by
    intro x hx
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    have h0 := hC hx
    have ht : ((Nat.totient 4 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
      rw [show Nat.totient 4 = 2 by decide]; norm_num
    rw [ht] at h0
    have hs : Summable fun n : ℕ => residueClass (3 : ZMod 4) n / (n : ℝ) ^ x :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (abscissaOfAbsConv_residueClass_le_one (3 : ZMod 4)).trans_lt <| mod_cast hx.1
    have hsP : Summable (P x) := hs.of_nonneg_of_le (P_nonneg x) (fun n => by
      rw [← PQ x n]; linarith [Q_nonneg x n])
    have hsQ : Summable (Q x) := hs.of_nonneg_of_le (Q_nonneg x) (fun n => by
      rw [← PQ x n]; linarith [P_nonneg x n])
    have e1 : ∑' n, residueClass (3 : ZMod 4) n / (n : ℝ) ^ x = ∑' n, P x n + ∑' n, Q x n := by
      rw [← hsP.tsum_add hsQ]; exact tsum_congr fun n => (PQ x n).symm
    have e2 : ∑' n, Q x n ≤
        ∑' n : ℕ, (if n.Prime then 0 else residueClass (3 : ZMod 4) n) / (n : ℝ) :=
      hsQ.tsum_le_tsum (Q_le_one x hx.1) hH
    have hgN : Summable fun k => g (k + N) := (summable_nat_add_iff N).2 hg
    have hPN : Summable fun k => P x (k + N) := (summable_nat_add_iff N).2 hsP
    have e3 : ∑' n, P x n = ∑ n ∈ Finset.range N, P x n + ∑' k, P x (k + N) :=
      (hsP.sum_add_tsum_nat_add N).symm
    have e4 : ∑ n ∈ Finset.range N, P x n ≤ ∑ n ∈ Finset.range N, P 1 n :=
      Finset.sum_le_sum fun n _ => P_le_one x hx.1 n
    have e5 : ∑' k, P x (k + N) ≤ (∑' k, g (k + N)) / (x - 1) := by
      rw [← tsum_div_const]
      exact hPN.tsum_le_tsum (fun k => P_le_g x hx.1 (k + N)) (hgN.div_const _)
    have e6 : (∑' k, g (k + N)) / (x - 1) ≤ (1 / 4) / (x - 1) :=
      div_le_div_of_nonneg_right hN.le hx1.le
    linarith
  set K := (∑ n ∈ Finset.range N, P 1 n) +
        ∑' n : ℕ, (if n.Prime then 0 else residueClass (3 : ZMod 4) n) / (n : ℝ) + C with hK
  have hpos : 0 < 4 * (|K| + 1) := by positivity
  have h1 := key (1 + 1 / (4 * (|K| + 1))) ⟨by linarith [one_div_pos.2 hpos], by
    have : 1 / (4 * (|K| + 1)) ≤ 1 := by
      rw [div_le_one hpos]; linarith [abs_nonneg K]
    linarith⟩
  have h2 : (1 : ℝ) + 1 / (4 * (|K| + 1)) - 1 = 1 / (4 * (|K| + 1)) := by ring
  rw [h2] at h1
  have h3 : (1 / 2 : ℝ) / (1 / (4 * (|K| + 1))) = 2 * (|K| + 1) := by field_simp; ring
  have h4 : (1 / 4 : ℝ) / (1 / (4 * (|K| + 1))) = (|K| + 1) := by field_simp
  rw [h3, h4] at h1
  linarith [le_abs_self K]


lemma two_pow_dvd (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    2 ^ (R.card - 1) ∣ ∏ p ∈ R, (1 + p) := by
  have h1 : ∏ p ∈ R.erase 2, 2 ∣ ∏ p ∈ R.erase 2, (1 + p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
    obtain ⟨hne, hpR⟩ := Finset.mem_erase.1 hp
    have := (hR p hpR).eq_two_or_odd
    omega
  rw [Finset.prod_const] at h1
  have h2 : ∏ p ∈ R.erase 2, (1 + p) ∣ ∏ p ∈ R, (1 + p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  exact ((pow_dvd_pow 2 Finset.pred_card_le_card_erase).trans h1).trans h2

lemma mem_S {k q : ℕ} (hk : 0 < k) (hq : q.Prime) (hq3 : q % 4 = 3) (hqk : q ∣ k) :
    k ∈ OMA.S_oeis_a285510.S := by
  refine ⟨hk, ?_⟩
  have hk0 := hk.ne'
  have hP : (UniqueFactorizationMonoid.normalizedFactors k).toFinset = k.primeFactors := by
    rw [Nat.factors_eq]; rfl
  have e1 : (k.divisors.filter Squarefree).card = 2 ^ k.primeFactors.card := by
    rw [Finset.card_eq_sum_ones, Nat.sum_divisors_filter_squarefree hk0, hP]
    simp
  have e2 : ∑ d ∈ k.divisors.filter Squarefree, d = ∏ p ∈ k.primeFactors, (1 + p) := by
    rw [Nat.sum_divisors_filter_squarefree hk0, hP, Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.prod_val]; rfl
  rw [e1, e2]
  have hqP : q ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqk, hk0⟩
  rw [← Finset.mul_prod_erase _ _ hqP]
  have h4 : 2 ^ 2 ∣ 1 + q := by omega
  have hR := two_pow_dvd (k.primeFactors.erase q)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
  have hc : k.primeFactors.card ≤ 2 + ((k.primeFactors.erase q).card - 1) := by
    rw [Finset.card_erase_of_mem hqP]; omega
  refine (pow_dvd_pow 2 hc).trans ?_
  rw [pow_add]
  exact mul_dvd_mul h4 hR

lemma exists_Q (ε : ℝ) (hε : 0 < ε) : ∃ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p % 4 = 3) ∧
    ∏ p ∈ Q, (1 - (p : ℝ)⁻¹) ≤ ε := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg g_nonneg).1 not_summable_g
  obtain ⟨n, hn⟩ := (h.eventually (eventually_ge_atTop (Real.log (1 / ε)))).exists
  refine ⟨(Finset.range n).filter (fun p => p.Prime ∧ p % 4 = 3),
    fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
  have hsum : ∑ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ p % 4 = 3), (p : ℝ)⁻¹ =
      ∑ i ∈ Finset.range n, g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold g; rw [one_div]
  calc ∏ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ p % 4 = 3), (1 - (p : ℝ)⁻¹)
      ≤ ∏ p ∈ (Finset.range n).filter (fun p => p.Prime ∧ p % 4 = 3),
          Real.exp (-(p : ℝ)⁻¹) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp1 : (1 : ℝ) ≤ p := by
            exact_mod_cast (Finset.mem_filter.1 hp).2.1.one_lt.le
          have := inv_le_one_of_one_le₀ hp1
          linarith
        · have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
          linarith
    _ = Real.exp (-∑ i ∈ Finset.range n, g i) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib, hsum]
    _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 (neg_le_neg hn)
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]; simp

open Classical

lemma count_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p % 4 = 3) (N : ℕ) :
    (((Finset.range N).filter (fun k => k ∉ OMA.S_oeis_a285510.S)).card : ℝ) ≤
      1 + ((∏ p ∈ Q, p : ℕ) : ℝ) + (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)) * N := by
  set M := ∏ p ∈ Q, p with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hQ p hp).1.ne_zero)
  have hsub : (Finset.range N).filter (fun k => k ∉ OMA.S_oeis_a285510.S) ⊆
      insert 0 ((Finset.Ico 0 (0 + N)).filter (M.Coprime)) := by
    intro k hk
    obtain ⟨hkN, hkS⟩ := Finset.mem_filter.1 hk
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, ?_⟩)
      · simpa using Finset.mem_range.1 hkN
      · refine Nat.Coprime.prod_left (fun p hp => ?_)
        refine ((hQ p hp).1.coprime_iff_not_dvd).2 (fun hd => hkS ?_)
        exact mem_S hk0 (hQ p hp).1 (hQ p hp).2 hd
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h2 := Nat.Ico_filter_coprime_le 0 N hM0
  have h3 : (((Finset.range N).filter (fun k => k ∉ OMA.S_oeis_a285510.S)).card : ℝ) ≤
      (M.totient : ℝ) * (((N / M : ℕ) : ℝ) + 1) + 1 := by
    exact_mod_cast hcard.trans (Nat.add_le_add_right h2 1)
  have h4 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  have h5 : (M.totient : ℝ) = M * ∏ p ∈ Q, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors M)
    rw [hM, Nat.primeFactors_prod (fun p hp => (hQ p hp).1)] at this
    push_cast at this
    rw [hM]; push_cast; exact this
  have h6 : (M.totient : ℝ) ≤ M := by exact_mod_cast Nat.totient_le M
  have h7 : (0 : ℝ) ≤ M.totient := Nat.cast_nonneg _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
  have h8 : (M.totient : ℝ) * ((N : ℝ) / M) = (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)) * N := by
    rw [h5]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left h4 h7]

lemma dens (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (((Finset.range N).filter (fun k => k ∉ OMA.S_oeis_a285510.S)).card : ℝ) ≤ ε * N := by
  obtain ⟨Q, hQ, hprod⟩ := exists_Q (ε / 2) (by positivity)
  refine ⟨⌈(1 + ((∏ p ∈ Q, p : ℕ) : ℝ)) * 2 / ε⌉₊, fun N hN => ?_⟩
  have h1 := count_bound Q hQ N
  have h2 : (1 + ((∏ p ∈ Q, p : ℕ) : ℝ)) * 2 / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  rw [div_le_iff₀ hε] at h2
  have h3 : (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)) * N ≤ ε / 2 * N :=
    mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
  linarith

lemma S_infinite : (Set.ofPred (· ∈ OMA.S_oeis_a285510.S)).Infinite := by
  refine Set.infinite_of_forall_exists_gt (fun n => ⟨3 * (n + 1), ?_, by omega⟩)
  exact mem_S (by omega) Nat.prime_three (by norm_num) (Dvd.intro _ rfl)

lemma a_bounds (n : ℕ) (hn : 1 ≤ n) : n - 1 ≤ OMA.S_oeis_a285510.a n ∧
    OMA.S_oeis_a285510.a n + 1 = n + ((Finset.range (OMA.S_oeis_a285510.a n)).filter
      (fun k => k ∉ OMA.S_oeis_a285510.S)).card := by
  unfold OMA.S_oeis_a285510.a
  constructor
  · exact (Nat.nth_strictMono S_infinite).le_apply
  · have h1 := Nat.count_nth_of_infinite S_infinite (n - 1)
    rw [Nat.count_eq_card_filter_range] at h1
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.range (Nat.nth (· ∈ OMA.S_oeis_a285510.S) (n - 1)))
      (fun k => k ∈ OMA.S_oeis_a285510.S)
    rw [Finset.card_range] at h2
    omega

theorem final : Filter.Tendsto (fun n : ℕ => (OMA.S_oeis_a285510.a n : ℝ) / (n : ℝ))
    Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (2 + 2 * ε) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N0, hN0⟩ := dens δ hδpos
  refine ⟨max (N0 + 1) (⌈1 / ε⌉₊ + 1), fun n hn => ?_⟩
  have hn1 : N0 + 1 ≤ n := (le_max_left _ _).trans hn
  have hn2 : ⌈1 / ε⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hlow, heq⟩ := a_bounds n (by omega)
  have hd := hN0 (OMA.S_oeis_a285510.a n) (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have heqR : (OMA.S_oeis_a285510.a n : ℝ) + 1 = n + (((Finset.range
      (OMA.S_oeis_a285510.a n)).filter (fun k => k ∉ OMA.S_oeis_a285510.S)).card : ℝ) := by
    exact_mod_cast heq
  have hlowR : (n : ℝ) - 1 ≤ OMA.S_oeis_a285510.a n := by
    have : (n : ℝ) ≤ OMA.S_oeis_a285510.a n + 1 := by exact_mod_cast (by omega : n ≤ _ + 1)
    linarith
  have hεn : 1 / ε < n := by
    have : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
    have h' : ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2
    push_cast at h'; linarith
  rw [div_lt_iff₀ hε] at hεn
  have hδ' : δ * (2 + 2 * ε) = ε := by rw [hδ]; field_simp
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnpos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnpos]
    have hup : (OMA.S_oeis_a285510.a n : ℝ) * (1 - δ) ≤ n := by nlinarith
    have h1δ : (1 - δ) * (2 + 2 * ε) = 2 + ε := by rw [sub_mul, one_mul, hδ']; ring
    nlinarith [mul_le_mul_of_nonneg_right hup (by positivity : (0 : ℝ) ≤ 2 + 2 * ε)]

end A285510

theorem OMA.solution : type_of% @OMA.S_oeis_a285510.main := A285510.final
