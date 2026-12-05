import OMAStatements.S_mse_4818235

/-!
# Proof of mse-4818235: A 3D random walk visits infinitely many primes almost surely

We prove that a simple symmetric nearest-neighbor random walk on `ℤ × ℤ × ℤ` starting at the
origin almost surely visits `{(0, 0, p) | p prime}` infinitely often.

## Proof Overview

The argument is completely self-contained and elementary, structured in three parts:

1. **Number theory** (`sum_inv_prime_ge`, `short_interval_prime_bound`, `prime_second_moment_sum`):
   - An elementary Euler-product lower bound showing
     `∑_{p ≤ N} 1/p ≥ log(log(N + 1)) - 1`, so the reciprocal prime series diverges.
   - A Selberg upper-bound sieve proving the Brun-Titchmarsh-type short-interval bound
     `π(y + H) - π(y) ≤ 20 * H / log H` for all `y : ℕ` and `H ≥ 2`.
   - Dyadic decomposition of `|q - p|` using the short-interval bound to establish the
     second-moment kernel inequality
     `∑_{p, q ≤ X} 1 / (p * (|q - p| + 1)) ≤ 300000 * (∑_{p ≤ X} 1/p)^2`.

2. **3D random walk Green function bounds** (`green_lower`, `green_upper`):
   - Exact transition probabilities `p3 n (a, b, c)` decomposed by the 3-way multinomial
     split of `n = n1 + n2 + n3` steps along the three coordinate axes.
   - Elementary binomial-coefficient lower and upper bounds via induction and `log`/`exp`
     inequalities, yielding the diffusive Green lower bound `G_{10 c^2}(a, b, c) ≥ 1 / (400000 c)`
     for `c ≥ 100`, `|a|, |b| ≤ c`, and the universal upper bound
     `G_T(a, b, c) ≤ 1000000 / (|c| + 1)` for all `a, b, c, T`.

3. **Second-moment method, finite-prefix 0-1 boost, and measure bridge**
   (`uniform_hit_prob_ge`, `exists_miss_prob_le`, `mse_4818235_main`):
   - Combining Parts 1 and 2 in the Paley-Zygmund inequality shows that from ANY starting point
     `s0 : ℤ × ℤ × ℤ` and ANY prime cutoff `M`, there is a finite horizon `T` such that the walk
     hits some prime `(0, 0, p)` with `p ≥ M` before time `T` with probability at least `10^(-32)`.
   - Iterating this uniform bound over finite cylinder prefixes drives the probability of missing
     all primes `≥ M` below `(1 - 10^(-32))^j` for every `j`, hence to `0`.
   - Taking a countable union over `M : ℕ` concludes that almost every trajectory hits infinitely
     many primes along the positive z-axis.
-/

namespace OMA.Mse4818235

open scoped BigOperators
open MeasureTheory ProbabilityTheory OMA.S_mse_4818235

-- ============================================================================
-- Part 1: Number Theory (Euler lower bound, Selberg sieve, second-moment sum)
-- ============================================================================
open ArithmeticFunction

/-- Harmonic sum lower bound: `log (N + 1) ≤ ∑_{n=1}^N 1/n`. -/
lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hstep : Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      have hdiv : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = 1 / ((N : ℝ) + 1) := by
        field_simp; ring
      linarith [Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    linarith

/-- Smooth numbers up to `N` whose prime factors all lie in `S`. -/
def smoothSet (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ S)

lemma geom_sum_inv_prime_le (p N : ℕ) (hp : p.Prime) :
    ∑ e ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpos : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hr1
  rw [geom_sum_eq hr1.ne]
  have heq : ((p : ℝ)⁻¹ ^ (N + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
      (1 - (p : ℝ)⁻¹ ^ (N + 1)) / (1 - (p : ℝ)⁻¹) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [heq, div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  linarith [pow_nonneg hr0 (N + 1)]

lemma sum_inv_smooth_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ n ∈ smoothSet S N, (1 : ℝ) / (n : ℝ) ≤ ∏ p ∈ S, (1 - ((p : ℝ))⁻¹)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : smoothSet ∅ N ⊆ {1} := by
      intro n hn
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty] at hn
      simp only [Finset.mem_singleton]
      by_contra h1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
      rw [hn.2] at hmem
      exact Finset.notMem_empty q hmem
    calc ∑ n ∈ smoothSet ∅ N, (1 : ℝ) / (n : ℝ)
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | @insert p S hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    let f : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hmaps : ∀ n ∈ smoothSet (insert p S) N,
        f n ∈ Finset.range (N + 1) ×ˢ smoothSet S N := by
      intro n hn
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hpow_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hpow_le : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
      have he_lt : n.factorization p < N + 1 := by
        have h2 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
          Nat.pow_le_pow_left hp_prime.two_le _
        have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
        omega
      have hm_pos : 1 ≤ n / p ^ (n.factorization p) :=
        Nat.div_pos hpow_le (Nat.pos_of_ne_zero (pow_ne_zero _ hp_prime.ne_zero))
      have hm_le : n / p ^ (n.factorization p) ≤ N := le_trans (Nat.div_le_self _ _) hn.1.2
      have hm_smooth : (n / p ^ (n.factorization p)).primeFactors ⊆ S := by
        intro q hq_mem
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hqd : q ∣ n / p ^ (n.factorization p) := Nat.dvd_of_mem_primeFactors hq_mem
        have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hpow_dvd)
        have hq_in : q ∈ insert p S := hn.2 (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩)
        rcases Finset.mem_insert.mp hq_in with rfl | hqS
        · exfalso
          have hcop : Nat.Coprime q (n / q ^ (n.factorization q)) :=
            Nat.coprime_ordCompl hp_prime hn0
          exact hp_prime.not_dvd_one (Nat.dvd_gcd (dvd_refl q) hqd |>.trans (by rw [hcop]))
        · exact hqS
      simp only [f, Finset.mem_product, Finset.mem_range, smoothSet, Finset.mem_filter,
        Finset.mem_Icc]
      exact ⟨he_lt, ⟨hm_pos, hm_le⟩, hm_smooth⟩
    have hinj : Set.InjOn f (smoothSet (insert p S) N) := by
      intro n1 _ n2 _ heq
      simp only [f, Prod.mk.injEq] at heq
      have h1 : p ^ (n1.factorization p) ∣ n1 := Nat.ordProj_dvd n1 p
      have h2 : p ^ (n2.factorization p) ∣ n2 := Nat.ordProj_dvd n2 p
      calc n1 = p ^ (n1.factorization p) * (n1 / p ^ (n1.factorization p)) :=
              (Nat.mul_div_cancel' h1).symm
        _ = p ^ (n2.factorization p) * (n2 / p ^ (n2.factorization p)) := by
              rw [heq.2, heq.1]
        _ = n2 := Nat.mul_div_cancel' h2
    have hval : ∀ n ∈ smoothSet (insert p S) N,
        (1 : ℝ) / (n : ℝ) = ((p : ℝ)⁻¹) ^ (f n).1 * ((1 : ℝ) / ((f n).2 : ℝ)) := by
      intro n _
      have h1 : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hmul : (n : ℝ) = (p : ℝ) ^ (n.factorization p) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' h1).symm
      rw [hmul]
      simp only [f, one_div, mul_inv, inv_pow]
    have hsum_le :
        ∑ n ∈ smoothSet (insert p S) N, (1 : ℝ) / (n : ℝ) ≤
          ∑ x ∈ Finset.range (N + 1) ×ˢ smoothSet S N,
            ((p : ℝ)⁻¹) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
      calc ∑ n ∈ smoothSet (insert p S) N, (1 : ℝ) / (n : ℝ)
          = ∑ n ∈ smoothSet (insert p S) N, ((p : ℝ)⁻¹) ^ (f n).1 * ((1 : ℝ) / ((f n).2 : ℝ)) :=
            Finset.sum_congr rfl hval
        _ = ∑ x ∈ (smoothSet (insert p S) N).image f, ((p : ℝ)⁻¹) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
            rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        _ ≤ ∑ x ∈ Finset.range (N + 1) ×ˢ smoothSet S N,
              ((p : ℝ)⁻¹) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx
              rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
              exact hmaps n hn
            · intro x _ _; positivity
    rw [Finset.sum_product] at hsum_le
    simp only at hsum_le
    rw [← Finset.sum_mul_sum] at hsum_le
    calc ∑ n ∈ smoothSet (insert p S) N, (1 : ℝ) / (n : ℝ)
        ≤ (∑ e ∈ Finset.range (N + 1), ((p : ℝ)⁻¹) ^ e) *
            (∑ m ∈ smoothSet S N, (1 : ℝ) / (m : ℝ)) := hsum_le
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * ∏ q ∈ S, (1 - (q : ℝ)⁻¹)⁻¹ := by
          apply mul_le_mul (geom_sum_inv_prime_le p N hp_prime) (ih hS')
            (Finset.sum_nonneg (fun _ _ => by positivity))
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
          have : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
          positivity

/-- Euler's lower bound on the sum of reciprocals of primes. -/
lemma sum_inv_prime_ge (N : ℕ) (hN : 2 ≤ N) :
    Real.log (Real.log ((N : ℝ) + 1)) - 1 ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hsmooth : Finset.Icc 1 N ⊆ smoothSet P N := by
    intro n hn
    simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨hn, fun q hq_mem => ?_⟩
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hq.one_le, le_trans (Nat.le_of_dvd (by omega) hqd) hn.2⟩, hq⟩
  have h1 : Real.log ((N : ℝ) + 1) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc Real.log ((N : ℝ) + 1)
        ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := log_succ_le_harmonic N
      _ ≤ ∑ n ∈ smoothSet P N, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsmooth (fun _ _ _ => by positivity)
      _ ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ :=
          sum_inv_smooth_le P (fun p hp => (Finset.mem_filter.mp hp).2) N
  have h2 : ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      Real.exp (∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
      have : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
      positivity
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have heq : (1 - (p : ℝ)⁻¹)⁻¹ = 1 + 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [heq]
      linarith [Real.add_one_le_exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
  have hsum_val : ∀ K : ℕ, 2 ≤ K →
      ∑ k ∈ Finset.Icc 2 K, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (K : ℝ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ihK =>
      by_cases hK2 : 2 ≤ K
      · have hI : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ihK hK2]
        push_cast; ring
      · have hK1 : K = 1 := by omega
        subst hK1; norm_num
  have htail : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    have hPsub : P ⊆ Finset.Icc 2 N := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.2.two_le, hp.1.2⟩
    have htel : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
      have hterm : ∀ k ∈ Finset.Icc 2 N,
          (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk0 : (k : ℝ) ≠ 0 := by linarith
        have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [Finset.sum_congr rfl hterm, hsum_val N hN]
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    calc ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun k hk _ => by
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            positivity)
      _ ≤ 1 := htel
  rw [Finset.sum_add_distrib] at h2
  have h3 : Real.log ((N : ℝ) + 1) ≤ Real.exp (∑ p ∈ P, (1 : ℝ) / (p : ℝ) + 1) :=
    le_trans h1 (le_trans h2 (Real.exp_le_exp.mpr (by linarith)))
  have hlogpos : 0 < Real.log ((N : ℝ) + 1) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h4 := Real.log_le_log hlogpos h3
  rw [Real.log_exp] at h4
  linarith

/-- For squarefree `d`, `d / φ(d) = ∑_{r ∣ d} 1 / φ(r)`. -/
lemma div_totient_eq_sum_divisors {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ r ∈ d.divisors, (1 : ℝ) / (Nat.totient r : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  induction hcard : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra h1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
      rw [Finset.card_eq_zero.mp hcard] at this
      exact Finset.notMem_empty p this
    subst hd1; simp
  | succ k ih =>
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    set m := d / p with hm_def
    have hdm : d = p * m := (Nat.mul_div_cancel' hpd).symm
    have hsq_m : Squarefree m := hd.squarefree_of_dvd (by rw [hdm]; exact dvd_mul_left m p)
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hpp : p * p ∣ d := by rw [hdm]; exact mul_dvd_mul_left p hpm
      exact hp.not_isUnit (hd p hpp)
    have hm0 : m ≠ 0 := hsq_m.ne_zero
    have hpf : d.primeFactors = insert p m.primeFactors := by
      rw [hdm, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
      simp
    have hp_nmem : p ∉ m.primeFactors := by
      intro h
      exact hp.coprime_iff_not_dvd.mp hcop (Nat.dvd_of_mem_primeFactors h)
    have hcard_m : m.primeFactors.card = k := by
      rw [hpf, Finset.card_insert_of_notMem hp_nmem] at hcard
      omega
    have ihm := ih hsq_m hm0 hcard_m
    have htot_mul : Nat.totient d = Nat.totient p * Nat.totient m := by
      rw [hdm]; exact Nat.totient_mul hcop
    have htot_p : Nat.totient p = p - 1 := Nat.totient_prime hp
    have hdiv_eq : d.divisors = m.divisors ∪ m.divisors.image (p * ·) := by
      rw [hdm]
      ext x
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hx, _⟩
        by_cases hpx : p ∣ x
        · right
          refine ⟨x / p, ⟨?_, hm0⟩, Nat.mul_div_cancel' hpx⟩
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [Nat.mul_div_cancel' hpx])
        · left
          exact ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hx, hm0⟩
      · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hx p, mul_ne_zero hp.ne_zero hm0⟩
        · exact ⟨mul_dvd_mul_left p hy, mul_ne_zero hp.ne_zero hm0⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxm hxi
      rcases Finset.mem_image.mp hxi with ⟨y, _, rfl⟩
      have : p ∣ m := dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hxm).1
      exact hp.coprime_iff_not_dvd.mp hcop this
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hp.ne_zero h)]
    have himg : ∑ r ∈ m.divisors, (1 : ℝ) / (Nat.totient (p * r) : ℝ) =
        (1 / (Nat.totient p : ℝ)) * ∑ r ∈ m.divisors, (1 : ℝ) / (Nat.totient r : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hcop_r : Nat.Coprime p r :=
        hcop.coprime_dvd_right (Nat.mem_divisors.mp hr).1
      rw [Nat.totient_mul hcop_r]
      push_cast; ring
    rw [himg, ← ihm, htot_mul, hdm]
    have hp_pos : (0 : ℝ) < (Nat.totient p : ℝ) := by
      rw [htot_p]; exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
    have hm_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)
    have htp : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
      rw [htot_p]; exact_mod_cast Nat.cast_sub hp.one_le
    push_cast
    field_simp
    rw [htp]
    ring

/-- Radical of `n`: product of distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  have hprod_sq : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → Squarefree (∏ q ∈ S, q) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [Finset.prod_insert hq]
      have hqp : q.Prime := hS q (Finset.mem_insert_self q S)
      have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime q (∏ r ∈ S, r) := by
        apply Nat.Coprime.prod_right
        intro r hr
        have hrp := hS' r hr
        exact (Nat.coprime_primes hqp hrp).mpr (fun heq => hq (heq ▸ hr))
      exact (Nat.squarefree_mul hcop).mpr ⟨hqp.squarefree, ih hS'⟩
  exact hprod_sq n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma primeFactors_rad (n : ℕ) : (rad n).primeFactors = n.primeFactors := by
  unfold rad
  have hgen : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → (∏ q ∈ S, q).primeFactors = S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [Finset.prod_insert hq]
      have hqp := hS q (Finset.mem_insert_self q S)
      have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      have hprod0 : ∏ r ∈ S, r ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun r hr => (hS' r hr).ne_zero)
      rw [Nat.primeFactors_mul hqp.ne_zero hprod0, hqp.primeFactors, ih hS']
      simp
  exact hgen n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)

lemma totient_cast_real_eq (k : ℕ) :
    (Nat.totient k : ℝ) = (k : ℝ) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors k)
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] using h

/-- Squarefree integers in `[1, z]`. -/
def selbergQ (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter Squarefree

/-- Selberg normalization sum `S(z) = ∑_{k ∈ Q(z)} 1 / φ(k)`. -/
noncomputable def selbergS (z : ℕ) : ℝ :=
  ∑ k ∈ selbergQ z, (1 : ℝ) / (Nat.totient k : ℝ)

/-- Selberg's `S(z) ≥ log(z + 1)`. -/
lemma selbergS_ge_log (z : ℕ) : Real.log ((z : ℝ) + 1) ≤ selbergS z := by
  unfold selbergS
  have hmaps : ∀ n ∈ Finset.Icc 1 z, rad n ∈ selbergQ z := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [selbergQ, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨rad_pos n, le_trans (Nat.le_of_dvd (by omega) (rad_dvd n)) hn.2⟩,
      rad_squarefree n⟩
  calc Real.log ((z : ℝ) + 1)
      ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) := log_succ_le_harmonic z
    _ = ∑ k ∈ selbergQ z, ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / (n : ℝ) := by
        rw [Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ∑ k ∈ selbergQ z, (1 : ℝ) / (Nat.totient k : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hfib : ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / (n : ℝ) ≤
            ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ smoothSet k.primeFactors z, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]
          let g : ℕ → ℕ := fun n => n / k
          have hg_maps : ∀ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k),
              g n ∈ smoothSet k.primeFactors z := by
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            have hkn : k ∣ n := hn.2 ▸ rad_dvd n
            simp only [g, smoothSet, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hkn) (by omega),
              le_trans (Nat.div_le_self _ _) hn.1.2⟩, ?_⟩
            intro q hq_mem
            have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
            have hqd : q ∣ n / k := Nat.dvd_of_mem_primeFactors hq_mem
            have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hkn)
            rw [← hn.2, primeFactors_rad]
            exact Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩
          have hg_inj : Set.InjOn g ↑((Finset.Icc 1 z).filter (fun n => rad n = k)) := by
            intro n1 hn1 n2 hn2 heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
            have h1 : k ∣ n1 := hn1.2 ▸ rad_dvd n1
            have h2 : k ∣ n2 := hn2.2 ▸ rad_dvd n2
            dsimp only [g] at heq
            calc n1 = k * (n1 / k) := (Nat.mul_div_cancel' h1).symm
              _ = k * (n2 / k) := by rw [heq]
              _ = n2 := Nat.mul_div_cancel' h2
          calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k), (1 : ℝ) / (n : ℝ)
              = ∑ n ∈ (Finset.Icc 1 z).filter (fun n => rad n = k),
                  (1 : ℝ) / (k : ℝ) * ((1 : ℝ) / ((g n : ℕ) : ℝ)) := by
                apply Finset.sum_congr rfl
                intro n hn
                simp only [Finset.mem_filter, Finset.mem_Icc] at hn
                have h1 : k ∣ n := hn.2 ▸ rad_dvd n
                have hmul : (n : ℝ) = (k : ℝ) * ((g n : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.mul_div_cancel' h1).symm
                rw [hmul]; ring
            _ = ∑ m ∈ ((Finset.Icc 1 z).filter (fun n => rad n = k)).image g,
                  (1 : ℝ) / (k : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
                rw [Finset.sum_image (fun a ha b hb h => hg_inj ha hb h)]
            _ ≤ ∑ m ∈ smoothSet k.primeFactors z,
                  (1 : ℝ) / (k : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro m hm
                  rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
                  exact hg_maps n hn
                · intro m _ _; positivity
        have htot_eq : (1 : ℝ) / (Nat.totient k : ℝ) =
            ((1 : ℝ) / (k : ℝ)) * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
          rw [totient_cast_real_eq k, Finset.prod_inv_distrib]
          ring
        rw [htot_eq]
        exact le_trans hfib (mul_le_mul_of_nonneg_left
          (sum_inv_smooth_le k.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) z)
          (by positivity))

lemma selbergS_pos (z : ℕ) (hz : 2 ≤ z) : 0 < selbergS z := by
  have hlog : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  exact lt_of_lt_of_le hlog (selbergS_ge_log z)

/-- Möbius sum over divisors of a positive integer `m`: equals `1` if `m = 1`, else `0`. -/
lemma sum_moebius_divisors_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (moebius d : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe moebius_mul_coe_zeta) m
  simp only [ArithmeticFunction.mul_apply, natCoe_apply, zeta_apply, one_apply] at h
  have h1 : (∑ x ∈ m.divisorsAntidiagonal, (moebius x.1 : ℤ) * (if x.2 = 0 then 0 else 1)) =
      if m = 1 then 1 else 0 := by
    simpa using h
  have h2 : ∑ d ∈ m.divisors, (moebius d : ℤ) = if m = 1 then 1 else 0 := by
    rw [← h1]
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (moebius a : ℤ) * (if b = 0 then 0 else 1))]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1
    have hdiv_pos : m / d ≠ 0 := (Nat.div_pos hd_le (Nat.pos_of_mem_divisors hd)).ne'
    simp [hdiv_pos]
  exact_mod_cast h2

/-- Multiples of `m` in `Ioc y (y + H)` has count within `1` of `H / m` (upper and lower). -/
lemma abs_card_multiples_Ioc_sub_le (y H m : ℕ) (hm : 1 ≤ m) :
    |(((Finset.Ioc y (y + H)).filter (fun n => m ∣ n)).card : ℝ) - (H : ℝ) / (m : ℝ)| ≤ 1 := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcard_eq : ((Finset.Ioc y (y + H)).filter (fun n => m ∣ n)).card =
      (y + H) / m - y / m := by
    have hbij : ((Finset.Ioc y (y + H)).filter (fun n => m ∣ n)) =
        (Finset.Ioc (y / m) ((y + H) / m)).image (m * ·) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hyn, hnyH⟩, hmn⟩
        refine ⟨n / m, ⟨?_, Nat.div_le_div_right hnyH⟩, Nat.mul_div_cancel' hmn⟩
        have h1 : m * (n / m) = n := Nat.mul_div_cancel' hmn
        have h2 : (y / m) * m ≤ y := Nat.div_mul_le_self y m
        nlinarith
      · rintro ⟨q, ⟨hyq, hqyH⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right m q⟩
        · have h1 : y < (y / m + 1) * m := by
            have := Nat.div_add_mod y m
            have := Nat.mod_lt y (by omega : 0 < m)
            nlinarith
          nlinarith
        · have h1 : m * ((y + H) / m) ≤ y + H := Nat.mul_div_le (y + H) m
          nlinarith
    rw [hbij, Finset.card_image_of_injOn (fun a _ b _ h => mul_left_cancel₀ hm0 h), Nat.card_Ioc]
  rw [hcard_eq]
  have hle_div : y / m ≤ (y + H) / m := Nat.div_le_div_right (Nat.le_add_right y H)
  have hmul_sub : ((y + H) / m - y / m) * m + (y / m) * m = ((y + H) / m) * m := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle_div]
  have hup_nat : ((y + H) / m - y / m) * m ≤ H + m := by
    have h1 : ((y + H) / m) * m ≤ y + H := Nat.div_mul_le_self (y + H) m
    have h2 : y < (y / m + 1) * m := by
      have := Nat.div_add_mod y m; have := Nat.mod_lt y (by omega : 0 < m); nlinarith
    nlinarith
  have hlo_nat : H ≤ ((y + H) / m - y / m) * m + m := by
    have h1 : y + H < ((y + H) / m + 1) * m := by
      have := Nat.div_add_mod (y + H) m; have := Nat.mod_lt (y + H) (by omega : 0 < m); nlinarith
    have h2 : (y / m) * m ≤ y := Nat.div_mul_le_self y m
    nlinarith
  have hup_R : (((y + H) / m - y / m : ℕ) : ℝ) * (m : ℝ) ≤ (H : ℝ) + (m : ℝ) := by
    exact_mod_cast hup_nat
  have hlo_R : (H : ℝ) ≤ (((y + H) / m - y / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
    exact_mod_cast hlo_nat
  have hdiv_mul : ((H : ℝ) / (m : ℝ)) * (m : ℝ) = (H : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
  rw [abs_le]
  constructor <;> nlinarith

/-- Selberg sieve weights `λ_d`. -/
noncomputable def selbergLam (z d : ℕ) : ℝ :=
  ((d : ℝ) / selbergS z) * ∑ k ∈ (selbergQ z).filter (d ∣ ·),
    ((moebius (k / d) : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ)

lemma moebius_sq_of_squarefree {k : ℕ} (hk : Squarefree k) :
    (moebius k : ℝ) * (moebius k : ℝ) = 1 := by
  have h : (moebius k : ℤ) * (moebius k : ℤ) = 1 := by
    rw [moebius_apply_of_squarefree hk, ← mul_pow]; norm_num
  exact_mod_cast h

lemma selbergLam_one (z : ℕ) (hz : 2 ≤ z) : selbergLam z 1 = 1 := by
  have hS : selbergS z ≠ 0 := (selbergS_pos z hz).ne'
  simp only [selbergLam, Nat.cast_one, Nat.div_one]
  have hfilt : (selbergQ z).filter (1 ∣ ·) = selbergQ z :=
    Finset.filter_true_of_mem (fun _ _ => one_dvd _)
  rw [hfilt]
  have hterm : ∀ k ∈ selbergQ z,
      ((moebius k : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ) =
        (1 : ℝ) / (Nat.totient k : ℝ) := by
    intro k hk
    rw [moebius_sq_of_squarefree (Finset.mem_filter.mp hk).2]
  rw [Finset.sum_congr rfl hterm]
  change (1 / selbergS z) * selbergS z = 1
  field_simp

lemma abs_selbergLam_le_one (z d : ℕ) (hz : 2 ≤ z) (hd : d ∈ selbergQ z) :
    |selbergLam z d| ≤ 1 := by
  have hS_pos : 0 < selbergS z := selbergS_pos z hz
  have hd_sq : Squarefree d := (Finset.mem_filter.mp hd).2
  have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hd0 : d ≠ 0 := by omega
  let Mset := (selbergQ z).filter (fun m => d * m ≤ z ∧ Nat.Coprime d m)
  have hbij : (selbergQ z).filter (d ∣ ·) = Mset.image (d * ·) := by
    ext k
    simp only [Mset, selbergQ, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hk1, hkz⟩, hksq⟩, hdk⟩
      refine ⟨k / d, ?_, Nat.mul_div_cancel' hdk⟩
      have hm_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdk) (by omega)
      have hm_le : k / d ≤ z := le_trans (Nat.div_le_self _ _) hkz
      have hdm_eq : d * (k / d) = k := Nat.mul_div_cancel' hdk
      have hsq_m : Squarefree (k / d) := hksq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdk)
      have hcop : Nat.Coprime d (k / d) := (Nat.squarefree_mul_iff.mp (hdm_eq.symm ▸ hksq)).1
      exact ⟨⟨⟨hm_pos, hm_le⟩, hsq_m⟩, hdm_eq.symm ▸ hkz, hcop⟩
    · rintro ⟨m, ⟨⟨⟨hm1, _⟩, hmsq⟩, hdmz, hcop⟩, rfl⟩
      exact ⟨⟨⟨by nlinarith, hdmz⟩, (Nat.squarefree_mul hcop).mpr ⟨hd_sq, hmsq⟩⟩,
        dvd_mul_right d m⟩
  have hinner : ∑ k ∈ (selbergQ z).filter (d ∣ ·),
      ((moebius (k / d) : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ) =
      ((moebius d : ℝ) / (Nat.totient d : ℝ)) *
        ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ) := by
    rw [Finset.mul_sum, hbij, Finset.sum_image (fun a _ b _ h => mul_left_cancel₀ hd0 h)]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [Mset, selbergQ, Finset.mem_filter] at hm
    have hmsq : Squarefree m := hm.1.2
    have hcop : Nat.Coprime d m := hm.2.2
    rw [Nat.mul_div_cancel_left m (by omega : 0 < d), Nat.totient_mul hcop]
    have hmu_mul : (moebius (d * m) : ℝ) = (moebius d : ℝ) * (moebius m : ℝ) := by
      exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmu_mul]
    have hsq1 := moebius_sq_of_squarefree hmsq
    have hprod_mu : (moebius m : ℝ) * ((moebius d : ℝ) * (moebius m : ℝ)) = (moebius d : ℝ) := by
      linear_combination (moebius d : ℝ) * hsq1
    rw [hprod_mu]; push_cast; ring
  have hlam_eq : selbergLam z d = ((moebius d : ℝ) / selbergS z) *
      (((d : ℝ) / (Nat.totient d : ℝ)) * ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ)) := by
    unfold selbergLam; rw [hinner]; ring
  rw [hlam_eq, abs_mul, abs_div, abs_of_pos hS_pos]
  have habs_mu : |(moebius d : ℝ)| = 1 := by
    have : |(moebius d : ℤ)| = 1 := by rw [moebius_apply_of_squarefree hd_sq]; simp
    exact_mod_cast this
  rw [habs_mu, abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))]
  have hprod_le_S : ((d : ℝ) / (Nat.totient d : ℝ)) *
      ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ) ≤ selbergS z := by
    rw [div_totient_eq_sum_divisors hd_sq, Finset.sum_mul_sum, ← Finset.sum_product']
    let prodMap : ℕ × ℕ → ℕ := fun x => x.1 * x.2
    have hpm_maps : ∀ x ∈ d.divisors ×ˢ Mset, prodMap x ∈ selbergQ z := by
      intro x hx
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      have hrd : x.1 ∣ d := (Nat.mem_divisors.mp hx1).1
      rcases Finset.mem_filter.mp hx2 with ⟨hmQ, hdmz, hcop⟩
      have hm1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmQ).1).1
      have hmsq : Squarefree x.2 := (Finset.mem_filter.mp hmQ).2
      have hr_le_d : x.1 ≤ d := Nat.le_of_dvd (by omega) hrd
      have hr_pos : 1 ≤ x.1 := Nat.pos_of_dvd_of_pos hrd (by omega)
      have hrm_le : x.1 * x.2 ≤ z := le_trans (Nat.mul_le_mul_right x.2 hr_le_d) hdmz
      have hcop_rm : Nat.Coprime x.1 x.2 := hcop.coprime_dvd_left hrd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [prodMap]; nlinarith, hrm_le⟩,
        (Nat.squarefree_mul hcop_rm).mpr ⟨hd_sq.squarefree_of_dvd hrd, hmsq⟩⟩
    have hpm_inj : Set.InjOn prodMap ↑(d.divisors ×ˢ Mset) := by
      intro x1 hx1 x2 hx2 heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx1) with ⟨h1a, h1b⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp hx2) with ⟨h2a, h2b⟩
      have hrd1 : x1.1 ∣ d := (Nat.mem_divisors.mp h1a).1
      have hrd2 : x2.1 ∣ d := (Nat.mem_divisors.mp h2a).1
      have hcop1 : Nat.Coprime d x1.2 := (Finset.mem_filter.mp h1b).2.2
      have hcop2 : Nat.Coprime d x2.2 := (Finset.mem_filter.mp h2b).2.2
      have hr1 : Nat.gcd (x1.1 * x1.2) d = x1.1 := by
        rw [hcop1.symm.gcd_mul_right_cancel x1.1, Nat.gcd_eq_left hrd1]
      have hr2 : Nat.gcd (x2.1 * x2.2) d = x2.1 := by
        rw [hcop2.symm.gcd_mul_right_cancel x2.1, Nat.gcd_eq_left hrd2]
      have h1 : x1.1 = x2.1 := by rw [← hr1, ← hr2]; exact congrArg (Nat.gcd · d) heq
      have hr1_pos : x1.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hrd1 (by omega)).ne'
      have h2 : x1.2 = x2.2 := mul_left_cancel₀ hr1_pos (by dsimp only [prodMap] at heq; rwa [← h1] at heq)
      exact Prod.ext h1 h2
    calc ∑ x ∈ d.divisors ×ˢ Mset,
            ((1 : ℝ) / (Nat.totient x.1 : ℝ)) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))
        = ∑ x ∈ d.divisors ×ˢ Mset, (1 : ℝ) / (Nat.totient (prodMap x) : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
          have hcop_rm : Nat.Coprime x.1 x.2 :=
            (Finset.mem_filter.mp hx2).2.2.coprime_dvd_left (Nat.mem_divisors.mp hx1).1
          simp only [prodMap, Nat.totient_mul hcop_rm]; push_cast; ring
      _ = ∑ k ∈ (d.divisors ×ˢ Mset).image prodMap, (1 : ℝ) / (Nat.totient k : ℝ) := by
          rw [Finset.sum_image (fun a ha b hb h => hpm_inj ha hb h)]
      _ ≤ selbergS z := Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩; exact hpm_maps x hx)
            (fun _ _ _ => by positivity)
  calc (1 / selbergS z) * (((d : ℝ) / (Nat.totient d : ℝ)) *
          ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ))
      ≤ (1 / selbergS z) * selbergS z := mul_le_mul_of_nonneg_left hprod_le_S (by positivity)
    _ = 1 := by field_simp

lemma selberg_u_eq (z t : ℕ) (_hz : 2 ≤ z) (ht : t ∈ selbergQ z) :
    ∑ d ∈ (selbergQ z).filter (t ∣ ·), selbergLam z d / (d : ℝ) =
      (moebius t : ℝ) / ((Nat.totient t : ℝ) * selbergS z) := by
  let Q := selbergQ z
  have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
  have hterm : ∀ d ∈ Q.filter (t ∣ ·),
      selbergLam z d / (d : ℝ) = (1 / selbergS z) * ∑ k ∈ Q.filter (d ∣ ·),
        ((moebius (k / d) : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ) := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    simp only [selbergLam, Q]; field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hswap2 : ∑ d ∈ Q.filter (t ∣ ·), ∑ k ∈ Q.filter (d ∣ ·),
        ((moebius (k / d) : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ) =
      ∑ k ∈ Q.filter (t ∣ ·),
        ((moebius k : ℝ) / (Nat.totient k : ℝ)) *
          ∑ d ∈ Q.filter (fun d => t ∣ d ∧ d ∣ k), (moebius (k / d) : ℝ) := by
    have h1 : ∀ d ∈ Q.filter (t ∣ ·),
        ∑ k ∈ Q.filter (d ∣ ·),
          ((moebius (k / d) : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ) =
        ∑ k ∈ Q.filter (t ∣ ·),
          if d ∣ k then ((moebius (k / d) : ℝ) * (moebius k : ℝ)) / (Nat.totient k : ℝ)
          else 0 := by
      intro d hd
      have htd : t ∣ d := (Finset.mem_filter.mp hd).2
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hk, hdk⟩ => ⟨⟨hk, dvd_trans htd hdk⟩, hdk⟩, fun ⟨⟨hk, _⟩, hdk⟩ => ⟨hk, hdk⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hfilt_eq : (Q.filter (t ∣ ·)).filter (fun d => d ∣ k) =
        Q.filter (fun d => t ∣ d ∧ d ∣ k) := by ext d; simp only [Finset.mem_filter]; tauto
    rw [hfilt_eq]
    apply Finset.sum_congr rfl; intro d _; ring
  rw [hswap2]
  have hmob : ∀ k ∈ Q.filter (t ∣ ·),
      ∑ d ∈ Q.filter (fun d => t ∣ d ∧ d ∣ k), (moebius (k / d) : ℝ) =
        if k = t then 1 else 0 := by
    intro k hk
    have hkQ := (Finset.mem_filter.mp hk).1
    have htk : t ∣ k := (Finset.mem_filter.mp hk).2
    have hk_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hkQ).1
    have hk_sq : Squarefree k := (Finset.mem_filter.mp hkQ).2
    have hkt_pos : 1 ≤ k / t := Nat.div_pos (Nat.le_of_dvd (by omega) htk) (by omega)
    let imgMap : ℕ → ℕ := fun d => k / d
    have himg_eq : (Q.filter (fun d => t ∣ d ∧ d ∣ k)).image imgMap = (k / t).divisors := by
      ext r
      simp only [Finset.mem_image, Q, selbergQ, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisors, imgMap]
      constructor
      · rintro ⟨d, ⟨⟨⟨hd1, _⟩, _⟩, htd, hdk⟩, rfl⟩
        refine ⟨?_, by omega⟩
        rcases htd with ⟨a, rfl⟩
        rcases hdk with ⟨b, rfl⟩
        have h1 : t * a * b / (t * a) = b := Nat.mul_div_cancel_left b (by nlinarith)
        have h2 : t * a * b / t = a * b := by
          rw [mul_assoc, Nat.mul_div_cancel_left (a * b) (by omega)]
        rw [h1, h2]; exact dvd_mul_left b a
      · rintro ⟨hr, _⟩
        rcases hr with ⟨a, ha⟩
        have hkt : t * (k / t) = k := Nat.mul_div_cancel' htk
        have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
          subst h0; simp only [zero_mul] at ha; omega
        have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by
          subst h0; simp only [mul_zero] at ha; omega
        have hmul_eq : t * a * r = k := by rw [mul_assoc, mul_comm a r, ← ha, hkt]
        have hta_le : t * a ≤ k := by nlinarith
        have hta_dvd : t * a ∣ k := ⟨r, hmul_eq.symm⟩
        refine ⟨t * a, ⟨⟨⟨by nlinarith, le_trans hta_le hk_Icc.2⟩,
          hk_sq.squarefree_of_dvd hta_dvd⟩, dvd_mul_right t a, hta_dvd⟩, ?_⟩
        rw [← hmul_eq, Nat.mul_div_cancel_left r (by nlinarith)]
    have hinj2 : Set.InjOn imgMap (Q.filter (fun d => t ∣ d ∧ d ∣ k)) := by
      intro d1 hd1 d2 hd2 heq
      have h1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd1).1).1
      have h1_dvd := (Finset.mem_filter.mp hd1).2.2
      have h2_dvd := (Finset.mem_filter.mp hd2).2.2
      have h1 : d1 * (k / d1) = k := Nat.mul_div_cancel' h1_dvd
      have h2 : d2 * (k / d2) = k := Nat.mul_div_cancel' h2_dvd
      have hq_pos : 0 < k / d1 := Nat.div_pos (Nat.le_of_dvd (by omega) h1_dvd) (by omega)
      dsimp only [imgMap] at heq
      rw [← heq] at h2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    rw [← Finset.sum_image (f := fun r => (moebius r : ℝ)) (g := imgMap)
          (fun a ha b hb h => hinj2 ha hb h),
        himg_eq, sum_moebius_divisors_eq (k / t) hkt_pos]
    have hiff : k / t = 1 ↔ k = t := by
      constructor
      · intro h; rw [← Nat.mul_div_cancel' htk, h, mul_one]
      · intro h; subst h; exact Nat.div_self (by omega)
    simp [hiff]
  have hterm2 : ∀ k ∈ Q.filter (t ∣ ·),
      ((moebius k : ℝ) / (Nat.totient k : ℝ)) *
        ∑ d ∈ Q.filter (fun d => t ∣ d ∧ d ∣ k), (moebius (k / d) : ℝ) =
      if k = t then (moebius t : ℝ) / (Nat.totient t : ℝ) else 0 := by
    intro k hk; rw [hmob k hk]; split_ifs with hkt
    · subst hkt; ring
    · ring
  rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
  have ht_in : t ∈ Q.filter (t ∣ ·) := Finset.mem_filter.mpr ⟨ht, dvd_refl t⟩
  simp only [ht_in, ↓reduceIte]
  ring

lemma selberg_quad_eq (z : ℕ) (hz : 2 ≤ z) :
    ∑ d1 ∈ selbergQ z, ∑ d2 ∈ selbergQ z,
      (selbergLam z d1 * selbergLam z d2) / (Nat.lcm d1 d2 : ℝ) = 1 / selbergS z := by
  let Q := selbergQ z
  have hS_ne : selbergS z ≠ 0 := (selbergS_pos z hz).ne'
  have hlcm_eq : ∀ d1 ∈ Q, ∀ d2 ∈ Q,
      (selbergLam z d1 * selbergLam z d2) / (Nat.lcm d1 d2 : ℝ) =
        ∑ t ∈ Q, if t ∣ d1 ∧ t ∣ d2 then
          (Nat.totient t : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))
        else 0 := by
    intro d1 hd1 d2 hd2
    have hd1_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1
    have hd2_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1
    have hd1_sq : Squarefree d1 := (Finset.mem_filter.mp hd1).2
    have hdiv_sub : (Nat.gcd d1 d2).divisors = Q.filter (fun t => t ∣ d1 ∧ t ∣ d2) := by
      ext t
      simp only [Nat.mem_divisors, Q, selbergQ, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨ht1, ht2⟩, _⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos ht1 (by omega),
          le_trans (Nat.le_of_dvd (by omega) ht1) hd1_Icc.2⟩,
          hd1_sq.squarefree_of_dvd ht1⟩, ht1, ht2⟩
      · rintro ⟨_, ht1, ht2⟩
        exact ⟨⟨ht1, ht2⟩, (Nat.gcd_pos_of_pos_left d2 (by omega)).ne'⟩
    rw [← Finset.sum_filter, ← hdiv_sub]
    have hfactor : ∑ t ∈ (Nat.gcd d1 d2).divisors,
        (Nat.totient t : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) =
        ((∑ t ∈ (Nat.gcd d1 d2).divisors, Nat.totient t : ℕ) : ℝ) *
          (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hfactor, Nat.sum_totient]
    have hgl : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d1 d2
    have hd1_ne : (d1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d1 ≠ 0)
    have hd2_ne : (d2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : d2 ≠ 0)
    have hlcm_ne : (Nat.lcm d1 d2 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.lcm_ne_zero (by omega) (by omega))
    field_simp
    linear_combination -(selbergLam z d1 * selbergLam z d2) * hgl
  have hswap : ∑ d1 ∈ Q, ∑ d2 ∈ Q,
      (selbergLam z d1 * selbergLam z d2) / (Nat.lcm d1 d2 : ℝ) =
      ∑ t ∈ Q, (Nat.totient t : ℝ) * (∑ d ∈ Q.filter (t ∣ ·), selbergLam z d / (d : ℝ)) ^ 2 := by
    calc ∑ d1 ∈ Q, ∑ d2 ∈ Q, (selbergLam z d1 * selbergLam z d2) / (Nat.lcm d1 d2 : ℝ)
        = ∑ d1 ∈ Q, ∑ d2 ∈ Q, ∑ t ∈ Q,
            if t ∣ d1 ∧ t ∣ d2 then
              (Nat.totient t : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))
            else 0 := by
          apply Finset.sum_congr rfl; intro d1 hd1
          apply Finset.sum_congr rfl; intro d2 hd2
          exact hlcm_eq d1 hd1 d2 hd2
      _ = ∑ t ∈ Q, ∑ d1 ∈ Q, ∑ d2 ∈ Q,
            if t ∣ d1 ∧ t ∣ d2 then
              (Nat.totient t : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))
            else 0 := by
          trans (∑ d1 ∈ Q, ∑ t ∈ Q, ∑ d2 ∈ Q,
            if t ∣ d1 ∧ t ∣ d2 then
              (Nat.totient t : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))
            else 0)
          · apply Finset.sum_congr rfl; intro d1 _; exact Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ t ∈ Q, (Nat.totient t : ℝ) * (∑ d ∈ Q.filter (t ∣ ·), selbergLam z d / (d : ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl; intro t _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          have hstep1 : ∀ d1 ∈ Q,
              (∑ d2 ∈ Q, if t ∣ d1 ∧ t ∣ d2 then
                  (Nat.totient t : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))
                else 0) =
              if t ∣ d1 then
                (Nat.totient t : ℝ) *
                  ∑ d2 ∈ Q.filter (t ∣ ·), (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))
              else 0 := by
            intro d1 _
            by_cases htd1 : t ∣ d1
            · simp only [htd1, true_and, ↓reduceIte, Finset.mul_sum, ← Finset.sum_filter]
              apply Finset.sum_congr rfl; intro d2 _; ring
            · simp [htd1]
          rw [Finset.sum_congr rfl hstep1, ← Finset.sum_filter]
  rw [hswap]
  have hfinal_sum : ∀ t ∈ Q,
      (Nat.totient t : ℝ) * (∑ d ∈ Q.filter (t ∣ ·), selbergLam z d / (d : ℝ)) ^ 2 =
        (1 / selbergS z ^ 2) * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
    intro t ht
    rw [selberg_u_eq z t hz ht]
    have ht_sq : Squarefree t := (Finset.mem_filter.mp ht).2
    have ht_pos : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    have hphi_pos : (0 : ℝ) < (Nat.totient t : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hmu_sq : (moebius t : ℝ) ^ 2 = 1 := by
      rw [sq]; exact moebius_sq_of_squarefree ht_sq
    rw [div_pow, hmu_sq, mul_pow]
    field_simp
  rw [Finset.sum_congr rfl hfinal_sum, ← Finset.mul_sum]
  change (1 / selbergS z ^ 2) * selbergS z = 1 / selbergS z
  field_simp

/-- Selberg upper bound sieve for primes in an interval `(y, y + H]`. -/
lemma selberg_sieve_interval (y H z : ℕ) (hz : 2 ≤ z) :
    (((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)).card : ℝ) ≤
      (H : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 := by
  let Q := selbergQ z
  let I := Finset.Ioc y (y + H)
  have hlog_pos : 0 < Real.log ((z : ℝ) + 1) := by
    apply Real.log_pos
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hsieve1 : (((I.filter (fun p => p.Prime ∧ z < p)).card : ℝ)) ≤
      ∑ n ∈ I, (∑ d ∈ Q.filter (· ∣ n), selbergLam z d) ^ 2 := by
    rw [← Finset.sum_boole]
    apply Finset.sum_le_sum; intro n _
    split_ifs with hnp
    · have hfilt1 : Q.filter (· ∣ n) = {1} := by
        ext d; simp only [Q, selbergQ, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨hd1, hdz⟩, _⟩, hdn⟩
          rcases hnp.1.eq_one_or_self_of_dvd d hdn with rfl | rfl
          · rfl
          · omega
        · rintro rfl; exact ⟨⟨⟨le_refl 1, by omega⟩, squarefree_one⟩, one_dvd n⟩
      rw [hfilt1, Finset.sum_singleton, selbergLam_one z hz]; norm_num
    · positivity
  have hexpand : ∑ n ∈ I, (∑ d ∈ Q.filter (· ∣ n), selbergLam z d) ^ 2 =
      ∑ d1 ∈ Q, ∑ d2 ∈ Q,
        (selbergLam z d1 * selbergLam z d2) * ((I.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ I, (∑ d ∈ Q.filter (· ∣ n), selbergLam z d) ^ 2 =
        ∑ d1 ∈ Q, ∑ d2 ∈ Q, if Nat.lcm d1 d2 ∣ n then selbergLam z d1 * selbergLam z d2 else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum]
      trans (∑ d1 ∈ Q, ∑ d2 ∈ Q, if d1 ∣ n ∧ d2 ∣ n then selbergLam z d1 * selbergLam z d2 else 0)
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d1 _
        by_cases h1 : d1 ∣ n
        · simp only [h1, true_and, ↓reduceIte, Finset.sum_filter]
        · simp [h1]
      · apply Finset.sum_congr rfl; intro d1 _
        apply Finset.sum_congr rfl; intro d2 _
        simp [Nat.lcm_dvd_iff]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d2 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbound : ∑ d1 ∈ Q, ∑ d2 ∈ Q,
        (selbergLam z d1 * selbergLam z d2) * ((I.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
      (H : ℝ) / selbergS z + (∑ d ∈ Q, |selbergLam z d|) ^ 2 := by
    calc ∑ d1 ∈ Q, ∑ d2 ∈ Q,
            (selbergLam z d1 * selbergLam z d2) *
              ((I.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ)
        ≤ ∑ d1 ∈ Q, ∑ d2 ∈ Q,
            ((selbergLam z d1 * selbergLam z d2) * ((H : ℝ) / (Nat.lcm d1 d2 : ℝ)) +
              |selbergLam z d1| * |selbergLam z d2|) := by
          apply Finset.sum_le_sum; intro d1 hd1
          apply Finset.sum_le_sum; intro d2 hd2
          have hd1_pos : 1 ≤ d1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).1
          have hd2_pos : 1 ≤ d2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1
          have hlcm_pos : 1 ≤ Nat.lcm d1 d2 :=
            Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
          have hdiff := abs_card_multiples_Ioc_sub_le y H (Nat.lcm d1 d2) hlcm_pos
          have hkey : (selbergLam z d1 * selbergLam z d2) *
              (((I.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) - (H : ℝ) / (Nat.lcm d1 d2 : ℝ)) ≤
              |selbergLam z d1| * |selbergLam z d2| := by
            calc _ ≤ |(selbergLam z d1 * selbergLam z d2) *
                    (((I.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) -
                      (H : ℝ) / (Nat.lcm d1 d2 : ℝ))| := le_abs_self _
              _ = |selbergLam z d1| * |selbergLam z d2| *
                    |((I.filter (fun n => Nat.lcm d1 d2 ∣ n)).card : ℝ) -
                      (H : ℝ) / (Nat.lcm d1 d2 : ℝ)| := by rw [abs_mul, abs_mul]
              _ ≤ |selbergLam z d1| * |selbergLam z d2| * 1 :=
                    mul_le_mul_of_nonneg_left hdiff (by positivity)
              _ = |selbergLam z d1| * |selbergLam z d2| := mul_one _
          linarith
      _ = (H : ℝ) * (∑ d1 ∈ Q, ∑ d2 ∈ Q,
              (selbergLam z d1 * selbergLam z d2) / (Nat.lcm d1 d2 : ℝ)) +
            (∑ d ∈ Q, |selbergLam z d|) ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d1 _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d2 _; ring
          · rw [sq, Finset.sum_mul_sum]
      _ = (H : ℝ) / selbergS z + (∑ d ∈ Q, |selbergLam z d|) ^ 2 := by
          rw [selberg_quad_eq z hz]; ring
  have hsum_abs : ∑ d ∈ Q, |selbergLam z d| ≤ (z : ℝ) := by
    calc ∑ d ∈ Q, |selbergLam z d|
        ≤ ∑ _d ∈ Q, (1 : ℝ) := Finset.sum_le_sum (fun d hd => abs_selbergLam_le_one z d hz hd)
      _ = (Q.card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 z).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (z : ℝ) := by simp [Nat.card_Icc]
  have hsq_le : (∑ d ∈ Q, |selbergLam z d|) ^ 2 ≤ (z : ℝ) ^ 2 := by
    have h0 : 0 ≤ ∑ d ∈ Q, |selbergLam z d| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith
  have hH_le : (H : ℝ) / selbergS z ≤ (H : ℝ) / Real.log ((z : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by positivity) hlog_pos (selbergS_ge_log z)
  linarith

/-- Uniform short-interval prime bound: `π(y + H) - π(y) ≤ 20 * H / log H` for `H ≥ 2`. -/
lemma short_interval_prime_bound (y H : ℕ) (hH : 2 ≤ H) :
    (((Finset.Ioc y (y + H)).filter Nat.Prime).card : ℝ) ≤ 20 * (H : ℝ) / Real.log (H : ℝ) := by
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hH)
  by_cases hbig : 16 ≤ H
  · let z := Nat.sqrt (Nat.sqrt H)
    have hz2 : 2 ≤ z := by
      have h1 : 4 ≤ Nat.sqrt H := by
        rw [Nat.le_sqrt]; omega
      rw [show z = Nat.sqrt (Nat.sqrt H) from rfl, Nat.le_sqrt]; omega
    have hz4_le : z ^ 4 ≤ H := by
      have h1 : z * z ≤ Nat.sqrt H := Nat.sqrt_le (Nat.sqrt H)
      have h2 : Nat.sqrt H * Nat.sqrt H ≤ H := Nat.sqrt_le H
      have h3 : z ^ 4 = (z * z) * (z * z) := by ring
      rw [h3]
      exact le_trans (Nat.mul_le_mul h1 h1) h2
    have hH_le_succ4 : H ≤ (z + 1) ^ 4 := by
      have h1 : Nat.sqrt H < (z + 1) * (z + 1) := Nat.lt_succ_sqrt (Nat.sqrt H)
      have h2 : H < (Nat.sqrt H + 1) * (Nat.sqrt H + 1) := Nat.lt_succ_sqrt H
      have h3 : Nat.sqrt H + 1 ≤ (z + 1) * (z + 1) := h1
      have h4 : (z + 1) ^ 4 = ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) := by ring
      rw [h4]
      exact le_of_lt (lt_of_lt_of_le h2 (Nat.mul_le_mul h3 h3))
    have hsplit : ((Finset.Ioc y (y + H)).filter Nat.Prime).card ≤
        ((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)).card + z := by
      have hsub : (Finset.Ioc y (y + H)).filter Nat.Prime ⊆
          ((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)) ∪ Finset.Icc 1 z := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hp ⊢
        by_cases hzp : z < p
        · left; exact ⟨hp.1, hp.2, hzp⟩
        · right; exact ⟨hp.2.one_le, by omega⟩
      calc ((Finset.Ioc y (y + H)).filter Nat.Prime).card
          ≤ (((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)) ∪ Finset.Icc 1 z).card :=
            Finset.card_le_card hsub
        _ ≤ ((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)).card +
              (Finset.Icc 1 z).card := Finset.card_union_le _ _
        _ = ((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)).card + z := by
            simp [Nat.card_Icc]
    have hsplitR : (((Finset.Ioc y (y + H)).filter Nat.Prime).card : ℝ) ≤
        (H : ℝ) / Real.log ((z : ℝ) + 1) + (z : ℝ) ^ 2 + (z : ℝ) := by
      have h1 : (((Finset.Ioc y (y + H)).filter Nat.Prime).card : ℝ) ≤
          (((Finset.Ioc y (y + H)).filter (fun p => p.Prime ∧ z < p)).card : ℝ) + (z : ℝ) := by
        exact_mod_cast hsplit
      linarith [selberg_sieve_interval y H z hz2]
    have hlog_comp : Real.log (H : ℝ) ≤ 4 * Real.log ((z : ℝ) + 1) := by
      have h1 : (H : ℝ) ≤ ((z : ℝ) + 1) ^ 4 := by exact_mod_cast hH_le_succ4
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (H : ℝ)) h1
      rw [Real.log_pow] at h2
      simpa using h2
    have hlogz_pos : 0 < Real.log ((z : ℝ) + 1) := by
      apply Real.log_pos
      have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      linarith
    have hterm1 : (H : ℝ) / Real.log ((z : ℝ) + 1) ≤ 4 * (H : ℝ) / Real.log (H : ℝ) := by
      rw [div_le_div_iff₀ hlogz_pos hlogH_pos]
      nlinarith
    have hz2_le : (z : ℝ) ^ 2 + (z : ℝ) ≤ 16 * (H : ℝ) / Real.log (H : ℝ) := by
      have hz2_sq : ((z : ℝ) ^ 2) ^ 2 ≤ (H : ℝ) := by
        have : (z ^ 4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hz4_le
        linarith [show ((z : ℝ) ^ 2) ^ 2 = (z : ℝ) ^ 4 by ring]
      have hz_ge2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
      have hlog_le_z2 : Real.log (H : ℝ) ≤ 2 * (z : ℝ) ^ 2 := by
        have h3 : Real.log ((z : ℝ) + 1) ≤ (z : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (z : ℝ) + 1)]
        nlinarith
      rw [le_div_iff₀ hlogH_pos]
      have hsum_le : (z : ℝ) ^ 2 + (z : ℝ) ≤ 2 * (z : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hcomb : 4 * (H : ℝ) / Real.log (H : ℝ) + 16 * (H : ℝ) / Real.log (H : ℝ) =
        20 * (H : ℝ) / Real.log (H : ℝ) := by ring
    linarith
  · -- Small H: 2 ≤ H < 16, trivially card ≤ H ≤ 20 * H / log H since log H ≤ log 16 < 16 < 20
    have hcard_le : ((Finset.Ioc y (y + H)).filter Nat.Prime).card ≤ H := by
      calc ((Finset.Ioc y (y + H)).filter Nat.Prime).card
          ≤ (Finset.Ioc y (y + H)).card := Finset.card_filter_le _ _
        _ = H := by simp [Nat.card_Ioc]
    have hcardR : (((Finset.Ioc y (y + H)).filter Nat.Prime).card : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast hcard_le
    have hlog_le : Real.log (H : ℝ) ≤ 20 := by
      have h1 : (H : ℝ) ≤ 16 := by exact_mod_cast (by omega : H ≤ 16)
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (H : ℝ))]
    rw [le_div_iff₀ hlogH_pos]
    nlinarith

/-- Harmonic sum upper bound: `∑_{k=1}^N 1/k ≤ 1 + log N` for `N ≥ 1`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h1 : 1 ≤ N
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hposN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast h1
      have hposN1 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hstep : 1 / ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hposN hposN1)
        rw [Real.log_div hposN.ne' hposN1.ne'] at h
        have hdiv : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by field_simp; ring
        linarith
      push_cast
      linarith [ih h1]
    · have hN0 : N = 0 := by omega
      subst hN0; simp

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [le_inv_comm₀ (by norm_num) hpos] at h1
    norm_num at h1
    exact h1
  have h := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (by linarith)

/-- Near-prime reciprocal sum for a fixed prime `p ∈ [2^m, 2^{m+1})`. -/
lemma near_prime_sum_le (X m p : ℕ) (hm : 1 ≤ m) (hp_hi : p < 2 ^ (m + 1)) :
    ∑ q ∈ ((Finset.Icc 1 X).filter Nat.Prime).filter (fun q => q < 2 * p ∧ p < 2 * q),
      (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) ≤
    85 + 80 * Real.log (m : ℝ) := by
  let P := (Finset.Icc 1 X).filter Nat.Prime
  let Near := P.filter (fun q => q < 2 * p ∧ p < 2 * q)
  let upShell (j : ℕ) :=
    (Finset.Ioc (p + 2 ^ j - 1) (p + 2 ^ j - 1 + 2 ^ j)).filter Nat.Prime
  let loShell (j : ℕ) :=
    (Finset.Ioc (p - 2 ^ (j + 1)) (p - 2 ^ (j + 1) + 2 ^ j)).filter (fun q => q.Prime ∧ q + 2 ^ j ≤ p)
  have hsub : Near ⊆ {p} ∪ (Finset.range (m + 1)).biUnion (fun j => upShell j ∪ loShell j) := by
    intro q hq
    simp only [Near, P, Finset.mem_filter, Finset.mem_Icc] at hq
    rcases lt_trichotomy q p with hlt | rfl | hgt
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      let d := p - q
      have hd_lt : d < 2 ^ (m + 1) := by omega
      let j := Nat.log 2 d
      have hj_lt : j < m + 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hd_lt
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_union_right _ ?_⟩
      simp only [loShell, Finset.mem_filter, Finset.mem_Ioc]
      have h1 : 2 ^ j ≤ d := Nat.pow_log_le_self 2 (by omega)
      have h2 : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) d
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      exact ⟨⟨by omega, by omega⟩, hq.1.2, by omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      let d := q - p
      have hd_lt : d < 2 ^ (m + 1) := by omega
      let j := Nat.log 2 d
      have hj_lt : j < m + 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hd_lt
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_union_left _ ?_⟩
      simp only [upShell, Finset.mem_filter, Finset.mem_Ioc]
      have h1 : 2 ^ j ≤ d := Nat.pow_log_le_self 2 (by omega)
      have h2 : d < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) d
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
      exact ⟨⟨by omega, by omega⟩, hq.1.2⟩
  have hcard_shell : ∀ y j : ℕ,
      (((Finset.Ioc y (y + 2 ^ j)).filter Nat.Prime).card : ℝ) * ((1 : ℝ) / (2 ^ j : ℝ)) ≤
      if j = 0 then 1 else 40 / (j : ℝ) := by
    intro y j
    split_ifs with hj0
    · subst hj0
      have hle : ((Finset.Ioc y (y + 2 ^ 0)).filter Nat.Prime).card ≤ 1 := by
        calc _ ≤ (Finset.Ioc y (y + 2 ^ 0)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      have hleR : (((Finset.Ioc y (y + 2 ^ 0)).filter Nat.Prime).card : ℝ) ≤ 1 := by
        exact_mod_cast hle
      simpa using hleR
    · have hj1 : 1 ≤ j := by omega
      have h2j : 2 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hj1)
      have hsb := short_interval_prime_bound y (2 ^ j) h2j
      have hlog_ge : (j : ℝ) / 2 ≤ Real.log ((2 ^ j : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow]
        have := half_le_log_two
        have hjpos : (0 : ℝ) ≤ (j : ℝ) := by positivity
        nlinarith
      have hlog_pos : 0 < Real.log ((2 ^ j : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlog_ge
      have hbound : 20 * ((2 ^ j : ℕ) : ℝ) / Real.log ((2 ^ j : ℕ) : ℝ) ≤
          40 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hlog_pos (by positivity)]
        nlinarith
      have h2j_ne : (2 ^ j : ℝ) ≠ 0 := by positivity
      calc _ ≤ (40 * ((2 ^ j : ℕ) : ℝ) / (j : ℝ)) * (1 / (2 ^ j : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_trans hsb hbound) (by positivity)
        _ = 40 / (j : ℝ) := by push_cast; field_simp
  have hup : ∀ j : ℕ,
      ∑ q ∈ upShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) ≤
      if j = 0 then 1 else 40 / (j : ℝ) := by
    intro j
    calc ∑ q ∈ upShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)
        ≤ ∑ _q ∈ upShell j, (1 : ℝ) / (2 ^ j : ℝ) := by
          apply Finset.sum_le_sum; intro q hq
          have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
          have hge : (2 ^ j : ℝ) ≤ (|(q : ℤ) - (p : ℤ)| : ℝ) + 1 := by
            have h1 : ((2 ^ j : ℕ) : ℤ) ≤ (q : ℤ) - (p : ℤ) := by omega
            have h2 : ((2 ^ j : ℕ) : ℤ) ≤ |(q : ℤ) - (p : ℤ)| := le_trans h1 (le_abs_self _)
            have h3 : ((2 ^ j : ℕ) : ℝ) ≤ (|(q : ℤ) - (p : ℤ)| : ℝ) := by exact_mod_cast h2
            push_cast at h3 ⊢; linarith
          exact one_div_le_one_div_of_le (by positivity) hge
      _ = ((upShell j).card : ℝ) * ((1 : ℝ) / (2 ^ j : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ if j = 0 then 1 else 40 / (j : ℝ) := hcard_shell (p + 2 ^ j - 1) j
  have hlo : ∀ j : ℕ,
      ∑ q ∈ loShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) ≤
      if j = 0 then 1 else 40 / (j : ℝ) := by
    intro j
    have hcard_le : ((loShell j).card : ℝ) ≤
        (((Finset.Ioc (p - 2 ^ (j + 1)) (p - 2 ^ (j + 1) + 2 ^ j)).filter Nat.Prime).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun q hq => by
        simp only [loShell, Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩)
    calc ∑ q ∈ loShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)
        ≤ ∑ _q ∈ loShell j, (1 : ℝ) / (2 ^ j : ℝ) := by
          apply Finset.sum_le_sum; intro q hq
          have hqp : q + 2 ^ j ≤ p := (Finset.mem_filter.mp hq).2.2
          have hge : (2 ^ j : ℝ) ≤ (|(q : ℤ) - (p : ℤ)| : ℝ) + 1 := by
            have h1 : ((2 ^ j : ℕ) : ℤ) ≤ (p : ℤ) - (q : ℤ) := by omega
            have h2 : ((2 ^ j : ℕ) : ℤ) ≤ |(q : ℤ) - (p : ℤ)| := by
              rw [abs_sub_comm]; exact le_trans h1 (le_abs_self _)
            have h3 : ((2 ^ j : ℕ) : ℝ) ≤ (|(q : ℤ) - (p : ℤ)| : ℝ) := by exact_mod_cast h2
            push_cast at h3 ⊢; linarith
          exact one_div_le_one_div_of_le (by positivity) hge
      _ = ((loShell j).card : ℝ) * ((1 : ℝ) / (2 ^ j : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Finset.Ioc (p - 2 ^ (j + 1)) (p - 2 ^ (j + 1) + 2 ^ j)).filter Nat.Prime).card : ℝ) *
            ((1 : ℝ) / (2 ^ j : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ if j = 0 then 1 else 40 / (j : ℝ) := hcard_shell (p - 2 ^ (j + 1)) j
  have hnonneg : ∀ q : ℕ, 0 ≤ (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) := fun _ => by positivity
  calc ∑ q ∈ Near, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)
      ≤ ∑ q ∈ ({p} ∪ (Finset.range (m + 1)).biUnion (fun j => upShell j ∪ loShell j)),
          (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hnonneg q)
    _ ≤ (∑ q ∈ ({p} : Finset ℕ), (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) +
        ∑ q ∈ (Finset.range (m + 1)).biUnion (fun j => upShell j ∪ loShell j),
          (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) :=
        sum_union_le_of_nonneg hnonneg
    _ ≤ 1 + ∑ j ∈ Finset.range (m + 1),
          ((∑ q ∈ upShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) +
           (∑ q ∈ loShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))) := by
        have hp1 : ∑ q ∈ ({p} : Finset ℕ), (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) = 1 := by
          simp
        rw [hp1]
        have hbu := sum_biUnion_le_of_nonneg (s := Finset.range (m + 1))
          (t := fun j => upShell j ∪ loShell j) hnonneg
        have hstep : ∑ j ∈ Finset.range (m + 1),
              ∑ q ∈ upShell j ∪ loShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) ≤
            ∑ j ∈ Finset.range (m + 1),
              ((∑ q ∈ upShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) +
               (∑ q ∈ loShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))) :=
          Finset.sum_le_sum (fun j _ => sum_union_le_of_nonneg hnonneg)
        linarith
    _ ≤ 1 + ∑ j ∈ Finset.range (m + 1), (if j = 0 then (2 : ℝ) else 80 / (j : ℝ)) := by
        have hle : ∑ j ∈ Finset.range (m + 1),
              ((∑ q ∈ upShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) +
               (∑ q ∈ loShell j, (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))) ≤
            ∑ j ∈ Finset.range (m + 1), (if j = 0 then (2 : ℝ) else 80 / (j : ℝ)) := by
          apply Finset.sum_le_sum; intro j _
          have hu := hup j; have hl := hlo j
          split_ifs at hu hl ⊢
          · linarith
          · have h80 : 40 / (j : ℝ) + 40 / (j : ℝ) = 80 / (j : ℝ) := by ring
            linarith
        linarith
    _ = 3 + 80 * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
        have hr : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        have hrest : ∑ j ∈ Finset.Icc 1 m, (if j = 0 then (2 : ℝ) else 80 / (j : ℝ)) =
            80 * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
          simp only [hj0, ↓reduceIte]; ring
        rw [hrest]; simp; ring
    _ ≤ 85 + 80 * Real.log (m : ℝ) := by
        linarith [harmonic_le_one_add_log m hm]

/-- Main Part 1 theorem: second-moment prime kernel sum is `O((∑_{p ≤ X} 1/p)^2)`. -/
theorem prime_second_moment_sum (X : ℕ) (hX : 100 ≤ X) :
    ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime,
      ∑ q ∈ (Finset.Icc 1 X).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) ≤
    300000 * (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 2 := by
  let P := (Finset.Icc 1 X).filter Nat.Prime
  let S := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have h2P : 2 ∈ P := by simp [P]; exact ⟨by omega, Nat.prime_two⟩
  have hS_half : (1 : ℝ) / 2 ≤ S := by
    have hle : ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr h2P)
        (fun _ _ _ => by positivity)
    simpa using hle
  have hS_pos : 0 < S := by linarith
  -- Split into far pairs (2*p ≤ q or 2*q ≤ p) and near pairs (q < 2*p ∧ p < 2*q)
  have hsplit_inner : ∀ p ∈ P,
      ∑ q ∈ P, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) ≤
        (4 / (p : ℝ)) * S +
        (1 / (p : ℝ)) * ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
          (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hpart := (Finset.sum_filter_add_sum_filter_not P (fun q => q < 2 * p ∧ p < 2 * q)
      (fun q => (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)))).symm
    rw [hpart]
    have hnear_eq : ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
          (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) =
        (1 / (p : ℝ)) * ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
          (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _
      rw [one_div_mul_one_div]
    have hfar_le : ∑ q ∈ P.filter (fun q => ¬ (q < 2 * p ∧ p < 2 * q)),
          (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) ≤
        (4 / (p : ℝ)) * S := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ q ∈ P.filter (fun q => ¬ (q < 2 * p ∧ p < 2 * q)),
                (4 / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
            apply Finset.sum_le_sum; intro q hq
            have hq_not := (Finset.mem_filter.mp hq).2
            have hq_pos : (0 : ℝ) < (q : ℝ) := by
              exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.pos
            have hq2 : (q : ℝ) / 2 ≤ (|(q : ℤ) - (p : ℤ)| : ℝ) + 1 := by
              by_cases h1 : 2 * p ≤ q
              · have h1z : (q : ℤ) ≤ 2 * ((q : ℤ) - (p : ℤ)) := by omega
                have h2z : (q : ℤ) ≤ 2 * |(q : ℤ) - (p : ℤ)| :=
                  le_trans h1z (by linarith [le_abs_self ((q : ℤ) - (p : ℤ))])
                have h2r : (q : ℝ) ≤ 2 * (|(q : ℤ) - (p : ℤ)| : ℝ) := by exact_mod_cast h2z
                linarith
              · have h2 : 2 * q ≤ p := by omega
                have h1z : (q : ℤ) ≤ (p : ℤ) - (q : ℤ) := by omega
                have h2z : (q : ℤ) ≤ |(q : ℤ) - (p : ℤ)| := by
                  rw [abs_sub_comm]; exact le_trans h1z (le_abs_self _)
                have h2r : (q : ℝ) ≤ (|(q : ℤ) - (p : ℤ)| : ℝ) := by exact_mod_cast h2z
                linarith
            have hmul : (p : ℝ) * ((q : ℝ) / 2) ≤ (p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hq2 hp_pos.le
            have hinv : (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) ≤
                (1 : ℝ) / ((p : ℝ) * ((q : ℝ) / 2)) :=
              one_div_le_one_div_of_le (by positivity) hmul
            have heq : (1 : ℝ) / ((p : ℝ) * ((q : ℝ) / 2)) = (2 / (p : ℝ)) * (1 / (q : ℝ)) := by
              field_simp
            have h4 : (2 / (p : ℝ)) * (1 / (q : ℝ)) ≤ (4 / (p : ℝ)) * (1 / (q : ℝ)) := by
              have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
              have : 2 / (p : ℝ) ≤ 4 / (p : ℝ) := by
                exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le
              nlinarith
            linarith
        _ ≤ ∑ q ∈ P, (4 / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
    linarith
  have houter : ∑ p ∈ P, ∑ q ∈ P, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) ≤
      4 * S ^ 2 + ∑ p ∈ P, (1 / (p : ℝ)) *
        ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
          (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) := by
    calc _ ≤ ∑ p ∈ P, ((4 / (p : ℝ)) * S + (1 / (p : ℝ)) *
              ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
                (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) := Finset.sum_le_sum hsplit_inner
      _ = (∑ p ∈ P, (4 / (p : ℝ)) * S) + ∑ p ∈ P, (1 / (p : ℝ)) *
            ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
              (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) := Finset.sum_add_distrib
      _ = 4 * S ^ 2 + _ := by
          congr 1
          have : ∑ p ∈ P, (4 / (p : ℝ)) * S = 4 * S * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          rw [this]; ring
  -- Group near sum by dyadic scale m = Nat.log 2 p ∈ Icc 1 M
  let M := Nat.log 2 X
  have hM1 : 1 ≤ M := by
    have : 2 ^ 1 ≤ X := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  have hP_sub : P ⊆ (Finset.Icc 1 M).biUnion (fun m =>
      (Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_biUnion]
    let m := Nat.log 2 p
    have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by omega) hp.2.two_le
    have hmM : m ≤ M := Nat.log_mono_right hp.1.2
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmM⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have h1 : 2 ^ m ≤ p := Nat.pow_log_le_self 2 hp.2.ne_zero
    have h2 : p < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) p
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hnear_total : ∑ p ∈ P, (1 / (p : ℝ)) *
        ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
          (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) ≤
      40 * (85 + 80 * Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) := by
    let g (p : ℕ) : ℝ := (1 / (p : ℝ)) *
      ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
        (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)
    have hg_nonneg : ∀ p, 0 ≤ g p := fun p =>
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
    calc ∑ p ∈ P, g p
        ≤ ∑ p ∈ (Finset.Icc 1 M).biUnion (fun m =>
            (Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime), g p :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun p _ _ => hg_nonneg p)
      _ ≤ ∑ m ∈ Finset.Icc 1 M,
            ∑ p ∈ (Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime, g p :=
          sum_biUnion_le_of_nonneg hg_nonneg
      _ ≤ ∑ m ∈ Finset.Icc 1 M, (40 / (m : ℝ)) * (85 + 80 * Real.log (M : ℝ)) := by
          apply Finset.sum_le_sum; intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
          have hterm_m : ∀ p ∈ (Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime,
              g p ≤ (1 / (2 ^ m : ℝ)) * (85 + 80 * Real.log (M : ℝ)) := by
            intro p hp
            have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            have hp_lo : 2 ^ m ≤ p := by omega
            have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
            have hp_hi : p < 2 ^ (m + 1) := by omega
            have hinv_p : (1 : ℝ) / (p : ℝ) ≤ 1 / (2 ^ m : ℝ) :=
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp_lo)
            have hnear_p := near_prime_sum_le X m p hm1 hp_hi
            have hlog_mono : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
              Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmM)
            have hbound_p : ∑ q ∈ P.filter (fun q => q < 2 * p ∧ p < 2 * q),
                (1 : ℝ) / ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1) ≤ 85 + 80 * Real.log (M : ℝ) := by
              linarith
            exact mul_le_mul hinv_p hbound_p
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          have h2m_ge2 : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hm1)
          have hsb := short_interval_prime_bound (2 ^ m - 1) (2 ^ m) h2m_ge2
          have hlog_ge : (m : ℝ) / 2 ≤ Real.log ((2 ^ m : ℕ) : ℝ) := by
            push_cast; rw [Real.log_pow]
            have := half_le_log_two
            have hmpos : (0 : ℝ) ≤ (m : ℝ) := by positivity
            nlinarith
          have hlog_pos : 0 < Real.log ((2 ^ m : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hlog_ge
          have hcard_le : (((Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime).card : ℝ) ≤
              40 * ((2 ^ m : ℕ) : ℝ) / (m : ℝ) := by
            refine le_trans hsb ?_
            rw [div_le_div_iff₀ hlog_pos (by positivity)]
            nlinarith
          have h85_pos : 0 ≤ 85 + 80 * Real.log (M : ℝ) := by
            have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
            linarith
          have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
          calc ∑ p ∈ (Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime, g p
              ≤ ∑ _p ∈ (Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime,
                  (1 / (2 ^ m : ℝ)) * (85 + 80 * Real.log (M : ℝ)) := Finset.sum_le_sum hterm_m
            _ = (((Finset.Ioc (2 ^ m - 1) (2 ^ m - 1 + 2 ^ m)).filter Nat.Prime).card : ℝ) *
                  ((1 / (2 ^ m : ℝ)) * (85 + 80 * Real.log (M : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (40 * ((2 ^ m : ℕ) : ℝ) / (m : ℝ)) *
                  ((1 / (2 ^ m : ℝ)) * (85 + 80 * Real.log (M : ℝ))) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (40 / (m : ℝ)) * (85 + 80 * Real.log (M : ℝ)) := by push_cast; field_simp
      _ = 40 * (85 + 80 * Real.log (M : ℝ)) * ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ 40 * (85 + 80 * Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) := by
          have h85_pos : 0 ≤ 85 + 80 * Real.log (M : ℝ) := by
            have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
            linarith
          exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M hM1) (by linarith)
  -- Compare log M with S using Euler's lower bound
  have hlogM_le : 1 + Real.log (M : ℝ) ≤ 8 * S := by
    have h2M_le : (2 ^ M : ℝ) ≤ (X : ℝ) + 1 := by
      have : 2 ^ M ≤ X := Nat.pow_log_le_self 2 (by omega)
      have : (2 ^ M : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith
    have hM_le_logX : (M : ℝ) ≤ 2 * Real.log ((X : ℝ) + 1) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 ^ M : ℝ)) h2M_le
      rw [Real.log_pow] at h1
      have h2 := half_le_log_two
      have hMpos : (0 : ℝ) ≤ (M : ℝ) := by positivity
      nlinarith
    have hlogX_pos : 0 < Real.log ((X : ℝ) + 1) := by
      apply Real.log_pos
      have hXR : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have hlogM_step : Real.log (M : ℝ) ≤ Real.log 2 + Real.log (Real.log ((X : ℝ) + 1)) := by
      have h1 := Real.log_le_log (by exact_mod_cast hM1) hM_le_logX
      rw [Real.log_mul (by norm_num) hlogX_pos.ne'] at h1
      exact h1
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heuler := sum_inv_prime_ge X (by omega)
    linarith
  have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have h85 : 85 + 80 * Real.log (M : ℝ) ≤ 85 * (1 + Real.log (M : ℝ)) := by linarith
  have hnear_S : 40 * (85 + 80 * Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) ≤ 299996 * S ^ 2 := by
    have h1 : 40 * (85 + 80 * Real.log (M : ℝ)) * (1 + Real.log (M : ℝ)) ≤
        40 * 85 * (1 + Real.log (M : ℝ)) ^ 2 := by nlinarith
    have h2 : (1 + Real.log (M : ℝ)) ^ 2 ≤ (8 * S) ^ 2 := by nlinarith
    nlinarith
  linarith


-- ============================================================================
-- Part 2: 3D Simple Random Walk Transition Probabilities and Green Bounds
-- ============================================================================
/-- Exact `n`-step transition probability of the 3D simple random walk. -/
noncomputable def p3 : ℕ → ℤ × ℤ × ℤ → ℝ
  | 0, v => if v = (0, 0, 0) then 1 else 0
  | n + 1, v =>
    (1 / 6 : ℝ) * ∑ s ∈ OMA.S_mse_4818235.stepSet, p3 n (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2)

lemma p3_nonneg (n : ℕ) : ∀ v : ℤ × ℤ × ℤ, 0 ≤ p3 n v := by
  induction n with
  | zero => intro v; simp only [p3]; split_ifs <;> norm_num
  | succ n ih =>
    intro v; simp only [p3]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun s _ => ih _))

lemma p3_succ_expand (n : ℕ) (x y z : ℤ) :
    p3 (n + 1) (x, y, z) =
      (1 / 6 : ℝ) * (p3 n (x - 1, y, z) + p3 n (x + 1, y, z) +
                     p3 n (x, y - 1, z) + p3 n (x, y + 1, z) +
                     p3 n (x, y, z - 1) + p3 n (x, y, z + 1)) := by
  simp only [p3, OMA.S_mse_4818235.stepSet]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [sub_zero, sub_neg_eq_add]
  ring

lemma p3_eq_zero_of_lt_abs_z (n : ℕ) : ∀ (x y z : ℤ), (n : ℤ) < |z| → p3 n (x, y, z) = 0 := by
  induction n with
  | zero =>
    intro x y z hz
    simp only [p3, Prod.mk.injEq]
    have hz0 : z ≠ 0 := by
      intro h; subst h; simp at hz
    simp [hz0]
  | succ n ih =>
    intro x y z hz
    rw [p3_succ_expand]
    have h1 : (n : ℤ) < |z| := by omega
    have h2 : (n : ℤ) < |z - 1| := by
      rcases le_or_gt 0 z with hzp | hzn
      · rw [abs_of_nonneg hzp] at hz; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg hzn] at hz; rw [abs_of_neg (by omega)]; omega
    have h3 : (n : ℤ) < |z + 1| := by
      rcases le_or_gt 0 z with hzp | hzn
      · rw [abs_of_nonneg hzp] at hz; rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg hzn] at hz; rw [abs_of_neg (by omega)]; omega
    rw [ih (x - 1) y z h1, ih (x + 1) y z h1, ih x (y - 1) z h1, ih x (y + 1) z h1,
        ih x y (z - 1) h2, ih x y (z + 1) h3]
    ring

/-- 1D simple random walk transition probability. -/
noncomputable def q1 : ℕ → ℤ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => (1 / 2 : ℝ) * (q1 m (d - 1) + q1 m (d + 1))

lemma q1_nonneg (m : ℕ) : ∀ d : ℤ, 0 ≤ q1 m d := by
  induction m with
  | zero => intro d; simp only [q1]; split_ifs <;> norm_num
  | succ m ih => intro d; simp only [q1]; linarith [ih (d - 1), ih (d + 1)]

lemma q1_neg (m : ℕ) : ∀ d : ℤ, q1 m (-d) = q1 m d := by
  induction m with
  | zero => intro d; simp [q1]
  | succ m ih =>
    intro d; simp only [q1]
    have h1 : -d - 1 = -(d + 1) := by ring
    have h2 : -d + 1 = -(d - 1) := by ring
    rw [h1, h2, ih (d + 1), ih (d - 1)]; ring

lemma q1_le_one (m : ℕ) : ∀ d : ℤ, q1 m d ≤ 1 := by
  induction m with
  | zero => intro d; simp only [q1]; split_ifs <;> norm_num
  | succ m ih => intro d; simp only [q1]; linarith [ih (d - 1), ih (d + 1)]

/-- Explicit binomial formula for `q1`. -/
lemma q1_eq_choose (m : ℕ) :
    ∀ d : ℤ, q1 m d =
      if -(m : ℤ) ≤ d ∧ d ≤ (m : ℤ) ∧ ((m : ℤ) + d) % 2 = 0 then
        (Nat.choose m ((m + d).toNat / 2) : ℝ) / (2 : ℝ) ^ m
      else 0 := by
  induction m with
  | zero =>
    intro d
    simp only [q1, Nat.cast_zero, neg_zero, zero_add, pow_zero, div_one]
    by_cases hd : d = 0
    · subst hd; simp
    · have : ¬ (0 ≤ d ∧ d ≤ 0 ∧ d % 2 = 0) := by omega
      rw [if_neg hd, if_neg this]
  | succ m ih =>
    intro d
    simp only [q1, ih]
    by_cases hcond : -((m + 1 : ℕ) : ℤ) ≤ d ∧ d ≤ ((m + 1 : ℕ) : ℤ) ∧
        (((m + 1 : ℕ) : ℤ) + d) % 2 = 0
    · rw [if_pos hcond]
      have hpar1 : ((m : ℤ) + (d - 1)) % 2 = 0 := by omega
      have hpar2 : ((m : ℤ) + (d + 1)) % 2 = 0 := by omega
      by_cases hd_lo : d = -((m + 1 : ℕ) : ℤ)
      · have hc1 : ¬ (-(m : ℤ) ≤ d - 1 ∧ d - 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d - 1)) % 2 = 0) := by omega
        have hc2 : -(m : ℤ) ≤ d + 1 ∧ d + 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d + 1)) % 2 = 0 := by omega
        rw [if_neg hc1, if_pos hc2]
        have hidx1 : ((m + 1 : ℕ) + d).toNat / 2 = 0 := by omega
        have hidx2 : ((m : ℤ) + (d + 1)).toNat / 2 = 0 := by omega
        rw [hidx1, hidx2, Nat.choose_zero_right, Nat.choose_zero_right, pow_succ]
        ring
      · by_cases hd_hi : d = ((m + 1 : ℕ) : ℤ)
        · have hc1 : -(m : ℤ) ≤ d - 1 ∧ d - 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d - 1)) % 2 = 0 := by omega
          have hc2 : ¬ (-(m : ℤ) ≤ d + 1 ∧ d + 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d + 1)) % 2 = 0) := by omega
          rw [if_pos hc1, if_neg hc2]
          have hidx1 : ((m + 1 : ℕ) + d).toNat / 2 = m + 1 := by omega
          have hidx2 : ((m : ℤ) + (d - 1)).toNat / 2 = m := by omega
          rw [hidx1, hidx2, Nat.choose_self, Nat.choose_self, pow_succ]
          ring
        · have hc1 : -(m : ℤ) ≤ d - 1 ∧ d - 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d - 1)) % 2 = 0 := by omega
          have hc2 : -(m : ℤ) ≤ d + 1 ∧ d + 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d + 1)) % 2 = 0 := by omega
          rw [if_pos hc1, if_pos hc2]
          set k := ((m : ℤ) + (d - 1)).toNat / 2
          have hk1 : ((m : ℤ) + (d + 1)).toNat / 2 = k + 1 := by omega
          have hk2 : (((m + 1 : ℕ) : ℤ) + d).toNat / 2 = k + 1 := by omega
          rw [hk1, hk2, Nat.choose_succ_succ, pow_succ]
          push_cast; ring
    · rw [if_neg hcond]
      have hc1 : ¬ (-(m : ℤ) ≤ d - 1 ∧ d - 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d - 1)) % 2 = 0) := by omega
      have hc2 : ¬ (-(m : ℤ) ≤ d + 1 ∧ d + 1 ≤ (m : ℤ) ∧ ((m : ℤ) + (d + 1)) % 2 = 0) := by omega
      rw [if_neg hc1, if_neg hc2]; ring

/-- Trinomial probability weight for splitting `n` steps across 3 coordinates. -/
noncomputable def tri (n m1 m2 m3 : ℕ) : ℝ :=
  if m1 + m2 + m3 = n then
    (n.factorial : ℝ) /
      ((m1.factorial : ℝ) * (m2.factorial : ℝ) * (m3.factorial : ℝ) * (3 : ℝ) ^ n)
  else 0

lemma tri_nonneg (n m1 m2 m3 : ℕ) : 0 ≤ tri n m1 m2 m3 := by
  unfold tri; split_ifs <;> positivity

lemma tri_succ (n m1 m2 m3 : ℕ) :
    tri (n + 1) m1 m2 m3 =
      (1 / 3 : ℝ) * ((if 1 ≤ m1 then tri n (m1 - 1) m2 m3 else 0) +
                     (if 1 ≤ m2 then tri n m1 (m2 - 1) m3 else 0) +
                     (if 1 ≤ m3 then tri n m1 m2 (m3 - 1) else 0)) := by
  unfold tri
  by_cases hsum : m1 + m2 + m3 = n + 1
  · rw [if_pos hsum]
    have h1 : (if 1 ≤ m1 then
          if m1 - 1 + m2 + m3 = n then
            (n.factorial : ℝ) / (((m1 - 1).factorial : ℝ) * (m2.factorial : ℝ) *
              (m3.factorial : ℝ) * (3 : ℝ) ^ n)
          else 0
        else 0) =
        (m1 : ℝ) * (n.factorial : ℝ) /
          ((m1.factorial : ℝ) * (m2.factorial : ℝ) * (m3.factorial : ℝ) * (3 : ℝ) ^ n) := by
      cases m1 with
      | zero => simp
      | succ k =>
        have hk : k + m2 + m3 = n := by omega
        simp only [Nat.add_sub_cancel, hk, ↓reduceIte, Nat.factorial_succ]
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hfm2 : (m2.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m2
        have hfm3 : (m3.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m3
        push_cast; field_simp
    have h2 : (if 1 ≤ m2 then
          if m1 + (m2 - 1) + m3 = n then
            (n.factorial : ℝ) / ((m1.factorial : ℝ) * ((m2 - 1).factorial : ℝ) *
              (m3.factorial : ℝ) * (3 : ℝ) ^ n)
          else 0
        else 0) =
        (m2 : ℝ) * (n.factorial : ℝ) /
          ((m1.factorial : ℝ) * (m2.factorial : ℝ) * (m3.factorial : ℝ) * (3 : ℝ) ^ n) := by
      cases m2 with
      | zero => simp
      | succ k =>
        have hk : m1 + k + m3 = n := by omega
        simp only [Nat.add_sub_cancel, hk, ↓reduceIte, Nat.factorial_succ]
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hfm1 : (m1.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m1
        have hfm3 : (m3.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m3
        push_cast; field_simp
    have h3 : (if 1 ≤ m3 then
          if m1 + m2 + (m3 - 1) = n then
            (n.factorial : ℝ) / ((m1.factorial : ℝ) * (m2.factorial : ℝ) *
              ((m3 - 1).factorial : ℝ) * (3 : ℝ) ^ n)
          else 0
        else 0) =
        (m3 : ℝ) * (n.factorial : ℝ) /
          ((m1.factorial : ℝ) * (m2.factorial : ℝ) * (m3.factorial : ℝ) * (3 : ℝ) ^ n) := by
      cases m3 with
      | zero => simp
      | succ k =>
        have hk : m1 + m2 + k = n := by omega
        simp only [Nat.add_sub_cancel, hk, ↓reduceIte, Nat.factorial_succ]
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
        have hfm1 : (m1.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m1
        have hfm2 : (m2.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m2
        push_cast; field_simp
    rw [h1, h2, h3, Nat.factorial_succ, pow_succ]
    have hsumR : (m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hsum
    have hfm1 : (m1.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m1
    have hfm2 : (m2.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m2
    have hfm3 : (m3.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m3
    push_cast
    field_simp
    rw [← hsumR]
  · rw [if_neg hsum]
    have h1 : (if 1 ≤ m1 then if m1 - 1 + m2 + m3 = n then
          (n.factorial : ℝ) / (((m1 - 1).factorial : ℝ) * (m2.factorial : ℝ) *
            (m3.factorial : ℝ) * (3 : ℝ) ^ n) else 0 else 0) = 0 := by
      split_ifs with ha hb
      · omega
      · rfl
      · rfl
    have h2 : (if 1 ≤ m2 then if m1 + (m2 - 1) + m3 = n then
          (n.factorial : ℝ) / ((m1.factorial : ℝ) * ((m2 - 1).factorial : ℝ) *
            (m3.factorial : ℝ) * (3 : ℝ) ^ n) else 0 else 0) = 0 := by
      split_ifs with ha hb
      · omega
      · rfl
      · rfl
    have h3 : (if 1 ≤ m3 then if m1 + m2 + (m3 - 1) = n then
          (n.factorial : ℝ) / ((m1.factorial : ℝ) * (m2.factorial : ℝ) *
            ((m3 - 1).factorial : ℝ) * (3 : ℝ) ^ n) else 0 else 0) = 0 := by
      split_ifs with ha hb
      · omega
      · rfl
      · rfl
    rw [h1, h2, h3]; ring

/-- Extending range of a sum with `tri n` does not change it. -/
lemma sum_tri_range_extend (n K : ℕ) (hK : n < K) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ m1 ∈ Finset.range K, ∑ m2 ∈ Finset.range K, ∑ m3 ∈ Finset.range K,
        tri n m1 m2 m3 * f m1 m2 m3 =
      ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        tri n m1 m2 m3 * f m1 m2 m3 := by
  have hsub : Finset.range (n + 1) ⊆ Finset.range K := Finset.range_mono (by omega)
  have h1 : ∀ m1 m2,
      ∑ m3 ∈ Finset.range K, tri n m1 m2 m3 * f m1 m2 m3 =
        ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f m1 m2 m3 := by
    intro m1 m2
    symm
    apply Finset.sum_subset hsub
    intro m3 _ hm3
    simp only [Finset.mem_range] at hm3
    simp [tri, show m1 + m2 + m3 ≠ n by omega]
  have h2 : ∀ m1,
      ∑ m2 ∈ Finset.range K, ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f m1 m2 m3 =
        ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f m1 m2 m3 := by
    intro m1
    symm
    apply Finset.sum_subset hsub
    intro m2 _ hm2
    simp only [Finset.mem_range] at hm2
    apply Finset.sum_eq_zero; intro m3 _
    simp [tri, show m1 + m2 + m3 ≠ n by omega]
  simp_rw [h1, h2]
  symm
  apply Finset.sum_subset hsub
  intro m1 _ hm1
  simp only [Finset.mem_range] at hm1
  apply Finset.sum_eq_zero; intro m2 _
  apply Finset.sum_eq_zero; intro m3 _
  simp [tri, show m1 + m2 + m3 ≠ n by omega]

/-- Key recursion for sums weighted by `tri (n + 1)`. -/
lemma sum_tri_succ (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ m1 ∈ Finset.range (n + 2), ∑ m2 ∈ Finset.range (n + 2), ∑ m3 ∈ Finset.range (n + 2),
        tri (n + 1) m1 m2 m3 * f m1 m2 m3 =
      (1 / 3 : ℝ) *
        ((∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
            tri n m1 m2 m3 * f (m1 + 1) m2 m3) +
         (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
            tri n m1 m2 m3 * f m1 (m2 + 1) m3) +
         (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
            tri n m1 m2 m3 * f m1 m2 (m3 + 1))) := by
  have h1 : ∀ m1 m2 m3,
      tri (n + 1) m1 m2 m3 * f m1 m2 m3 =
        (1 / 3 : ℝ) * ((if 1 ≤ m1 then tri n (m1 - 1) m2 m3 * f m1 m2 m3 else 0) +
                       (if 1 ≤ m2 then tri n m1 (m2 - 1) m3 * f m1 m2 m3 else 0) +
                       (if 1 ≤ m3 then tri n m1 m2 (m3 - 1) * f m1 m2 m3 else 0)) := by
    intro m1 m2 m3
    rw [tri_succ]
    split_ifs <;> ring
  simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 1; congr 1
  · congr 1
    · rw [Finset.sum_range_succ']
      simp only [Nat.le_zero, Nat.one_ne_zero, ↓reduceIte, Finset.sum_const_zero, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
      have hsub : Finset.range (n + 1) ⊆ Finset.range (n + 2) := Finset.range_mono (by omega)
      apply Finset.sum_congr rfl; intro m1 _
      have ha : ∀ m2,
          ∑ m3 ∈ Finset.range (n + 2), tri n m1 m2 m3 * f (m1 + 1) m2 m3 =
            ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f (m1 + 1) m2 m3 := by
        intro m2; symm; apply Finset.sum_subset hsub; intro m3 _ hm3
        simp only [Finset.mem_range] at hm3
        simp [tri, show m1 + m2 + m3 ≠ n by omega]
      simp_rw [ha]
      symm; apply Finset.sum_subset hsub; intro m2 _ hm2
      simp only [Finset.mem_range] at hm2
      apply Finset.sum_eq_zero; intro m3 _
      simp [tri, show m1 + m2 + m3 ≠ n by omega]
    · have hshift : ∀ m1,
          ∑ m2 ∈ Finset.range (n + 2), ∑ m3 ∈ Finset.range (n + 2),
              (if 1 ≤ m2 then tri n m1 (m2 - 1) m3 * f m1 m2 m3 else 0) =
            ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * f m1 (m2 + 1) m3 := by
        intro m1
        rw [Finset.sum_range_succ']
        simp only [Nat.le_zero, Nat.one_ne_zero, ↓reduceIte, Finset.sum_const_zero, add_zero,
          Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
        apply Finset.sum_congr rfl; intro m2 _
        symm; apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ n + 2))
        intro m3 _ hm3; simp only [Finset.mem_range] at hm3
        simp [tri, show m1 + m2 + m3 ≠ n by omega]
      simp_rw [hshift]
      symm; apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ n + 2))
      intro m1 _ hm1; simp only [Finset.mem_range] at hm1
      apply Finset.sum_eq_zero; intro m2 _; apply Finset.sum_eq_zero; intro m3 _
      simp [tri, show m1 + m2 + m3 ≠ n by omega]
  · have hshift3 : ∀ m1 m2,
        ∑ m3 ∈ Finset.range (n + 2),
            (if 1 ≤ m3 then tri n m1 m2 (m3 - 1) * f m1 m2 m3 else 0) =
          ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f m1 m2 (m3 + 1) := by
      intro m1 m2
      rw [Finset.sum_range_succ']
      simp only [Nat.le_zero, Nat.one_ne_zero, ↓reduceIte, add_zero,
        Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
    simp_rw [hshift3]
    have hsub := Finset.range_mono (by omega : n + 1 ≤ n + 2)
    have h2 : ∀ m1,
        ∑ m2 ∈ Finset.range (n + 2), ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f m1 m2 (m3 + 1) =
          ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1), tri n m1 m2 m3 * f m1 m2 (m3 + 1) := by
      intro m1; symm; apply Finset.sum_subset hsub; intro m2 _ hm2
      simp only [Finset.mem_range] at hm2
      apply Finset.sum_eq_zero; intro m3 _; simp [tri, show m1 + m2 + m3 ≠ n by omega]
    simp_rw [h2]
    symm; apply Finset.sum_subset hsub; intro m1 _ hm1
    simp only [Finset.mem_range] at hm1
    apply Finset.sum_eq_zero; intro m2 _; apply Finset.sum_eq_zero; intro m3 _
    simp [tri, show m1 + m2 + m3 ≠ n by omega]

/-- Decomposition of 3D simple random walk into trinomial coordinate counts and 1D walks. -/
lemma p3_eq_sum_tri (n : ℕ) : ∀ (x y z : ℤ),
    p3 n (x, y, z) =
      ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        tri n m1 m2 m3 * (q1 m1 x * q1 m2 y * q1 m3 z) := by
  induction n with
  | zero =>
    intro x y z
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
      simp [p3, tri, q1, hx, hy, hz]
  | succ n ih =>
    intro x y z
    rw [p3_succ_expand, sum_tri_succ n (fun m1 m2 m3 => q1 m1 x * q1 m2 y * q1 m3 z)]
    rw [ih (x - 1) y z, ih (x + 1) y z, ih x (y - 1) z, ih x (y + 1) z,
        ih x y (z - 1), ih x y (z + 1)]
    have h1 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (q1 (m1 + 1) x * q1 m2 y * q1 m3 z) =
        (1 / 2 : ℝ) *
          ((∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * (q1 m1 (x - 1) * q1 m2 y * q1 m3 z)) +
           (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * (q1 m1 (x + 1) * q1 m2 y * q1 m3 z))) := by
      simp_rw [q1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m1 _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m2 _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m3 _; ring
    have h2 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (q1 m1 x * q1 (m2 + 1) y * q1 m3 z) =
        (1 / 2 : ℝ) *
          ((∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * (q1 m1 x * q1 m2 (y - 1) * q1 m3 z)) +
           (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * (q1 m1 x * q1 m2 (y + 1) * q1 m3 z))) := by
      simp_rw [q1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m1 _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m2 _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m3 _; ring
    have h3 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (q1 m1 x * q1 m2 y * q1 (m3 + 1) z) =
        (1 / 2 : ℝ) *
          ((∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * (q1 m1 x * q1 m2 y * q1 m3 (z - 1))) +
           (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
              tri n m1 m2 m3 * (q1 m1 x * q1 m2 y * q1 m3 (z + 1)))) := by
      simp_rw [q1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m1 _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m2 _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m3 _; ring
    rw [h1, h2, h3]; ring

/-- Trinomial generating function: `∑ tri n m1 m2 m3 * a^m1 * b^m2 * c^m3 = ((a + b + c) / 3)^n`. -/
lemma trinomial_pow (n : ℕ) (a b c : ℝ) :
    ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
      tri n m1 m2 m3 * (a ^ m1 * b ^ m2 * c ^ m3) = ((a + b + c) / 3) ^ n := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    rw [sum_tri_succ n (fun m1 m2 m3 => a ^ m1 * b ^ m2 * c ^ m3)]
    have h1 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (a ^ (m1 + 1) * b ^ m2 * c ^ m3) =
        a * ((a + b + c) / 3) ^ n := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m2 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m3 _; rw [pow_succ]; ring
    have h2 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (a ^ m1 * b ^ (m2 + 1) * c ^ m3) =
        b * ((a + b + c) / 3) ^ n := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m2 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m3 _; rw [pow_succ]; ring
    have h3 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (a ^ m1 * b ^ m2 * c ^ (m3 + 1)) =
        c * ((a + b + c) / 3) ^ n := by
      rw [← ih, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m1 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m2 _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m3 _; rw [pow_succ]; ring
    rw [h1, h2, h3, pow_succ]; ring

/-- Central binomial upper bound: `(C(2r, r) / 4^r)^2 ≤ 1 / (2r + 1)` for `r ≥ 1`. -/
lemma central_binom_upper (r : ℕ) (hr : 1 ≤ r) :
    ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ 2 ≤ 1 / (2 * (r : ℝ) + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr1 : 1 ≤ r
    · have hrec : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) / (4 : ℝ) ^ (r + 1) =
          ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) *
            ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) := by
        have hnat : (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) =
            2 * (2 * r + 1) * Nat.choose (2 * r) r := by
          have h3 : (2 * (r + 1)).choose (r + 1) = (2 * r + 1).choose r + (2 * r + 1).choose (r + 1) := by
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ]
          have h4 : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
            rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]
            congr 1; omega
          rw [h3, h4]
          have h6 := Nat.add_one_mul_choose_eq (2 * r) r
          rw [h4] at h6
          linarith
        have hreal : ((r : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
            2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by exact_mod_cast hnat
        rw [pow_succ]
        have hr_ne : (r : ℝ) + 1 ≠ 0 := by positivity
        have h2r_ne : 2 * (r : ℝ) + 2 ≠ 0 := by positivity
        have h4_ne : (4 : ℝ) ^ r ≠ 0 := by positivity
        field_simp
        nlinarith
      rw [hrec, mul_pow]
      have h1 := ih hr1
      have hpos : 0 ≤ ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 := by positivity
      have hstep : ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 * (1 / (2 * (r : ℝ) + 1)) ≤
          1 / (2 * ((r + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        have hp1 : 0 < 2 * (r : ℝ) + 1 := by positivity
        have hp2 : 0 < 2 * (r : ℝ) + 2 := by positivity
        have hp3 : 0 < 2 * ((r : ℝ) + 1) + 1 := by positivity
        rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) hp3]
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 hpos) hstep
    · have hr0 : r = 0 := by omega
      subst hr0; norm_num

/-- Central binomial lower bound: `1 / (4 * r) ≤ (C(2r, r) / 4^r)^2` for `r ≥ 1`. -/
lemma central_binom_lower (r : ℕ) (hr : 1 ≤ r) :
    1 / (4 * (r : ℝ)) ≤ ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr1 : 1 ≤ r
    · have hrec : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) / (4 : ℝ) ^ (r + 1) =
          ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) *
            ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) := by
        have hnat : (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) =
            2 * (2 * r + 1) * Nat.choose (2 * r) r := by
          have h3 : (2 * (r + 1)).choose (r + 1) = (2 * r + 1).choose r + (2 * r + 1).choose (r + 1) := by
            rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ]
          have h4 : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
            rw [← Nat.choose_symm (by omega : r ≤ 2 * r + 1)]; congr 1; omega
          rw [h3, h4]
          have h6 := Nat.add_one_mul_choose_eq (2 * r) r
          rw [h4] at h6
          linarith
        have hreal : ((r : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
            2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by exact_mod_cast hnat
        rw [pow_succ]
        have hr_ne : (r : ℝ) + 1 ≠ 0 := by positivity
        have h2r_ne : 2 * (r : ℝ) + 2 ≠ 0 := by positivity
        have h4_ne : (4 : ℝ) ^ r ≠ 0 := by positivity
        field_simp; nlinarith
      rw [hrec, mul_pow]
      have h1 := ih hr1
      have hpos : 0 ≤ ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 := by positivity
      have hstep : 1 / (4 * ((r + 1 : ℕ) : ℝ)) ≤
          ((2 * (r : ℝ) + 1) / (2 * (r : ℝ) + 2)) ^ 2 * (1 / (4 * (r : ℝ))) := by
        push_cast
        have hpr : 0 < (r : ℝ) := by exact_mod_cast hr1
        have hp2 : 0 < 2 * (r : ℝ) + 2 := by positivity
        have hp4 : 0 < 4 * ((r : ℝ) + 1) := by positivity
        rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ hp4 (by positivity)]
        nlinarith
      exact le_trans hstep (mul_le_mul_of_nonneg_left h1 hpos)
    · have hr0 : r = 0 := by omega
      subst hr0; norm_num

/-- Ratio of `C(2r, r + s)` to `C(2r, r)` as a product over `j < s`. -/
lemma choose_shift_eq_prod (r s : ℕ) (hs : s ≤ r) :
    (Nat.choose (2 * r) (r + s) : ℝ) =
      (Nat.choose (2 * r) r : ℝ) *
        ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
    have hnat : (r + s + 1) * Nat.choose (2 * r) (r + s + 1) =
        (r - s) * Nat.choose (2 * r) (r + s) := by
      have h := Nat.add_one_mul_choose_eq (2 * r) (r + s)
      -- Wait: (2r - (r+s)) * C(2r, r+s) = (r+s+1) * C(2r, r+s+1)
      have h2 := Nat.choose_succ_right_eq (2 * r) (r + s)
      have hsub : 2 * r - (r + s) = r - s := by omega
      rw [hsub] at h2
      linarith
    have hreal : ((r : ℝ) + (s : ℝ) + 1) * (Nat.choose (2 * r) (r + s + 1) : ℝ) =
        ((r : ℝ) - (s : ℝ)) * (Nat.choose (2 * r) (r + s) : ℝ) := by
      have hcast : ((r - s : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this
      rw [hcast] at this
      exact this
    have hden : (r : ℝ) + 1 + (s : ℝ) ≠ 0 := by positivity
    rw [show r + (s + 1) = r + s + 1 by omega]
    field_simp
    linarith

/-- Sum of first `s` odd numbers equals `s^2`. -/
lemma sum_range_odd (s : ℕ) : ∑ j ∈ Finset.range s, (2 * (j : ℝ) + 1) = (s : ℝ) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Even-step 1D Gaussian upper bound. -/
lemma q1_even_le (r : ℕ) (hr : 1 ≤ r) (d : ℤ) :
    q1 (2 * r) d ≤ (1 / Real.sqrt (2 * (r : ℝ))) * Real.exp (-(d : ℝ) ^ 2 / (8 * (r : ℝ))) := by
  wlog hd0 : 0 ≤ d generalizing d
  · have h := this (-d) (by omega)
    rw [q1_neg] at h
    simpa using h
  rw [q1_eq_choose]
  split_ifs with hcond
  · set s := d.toNat / 2
    have hd_eq : d = (2 * s : ℕ) := by omega
    have hs_le : s ≤ r := by omega
    have hidx : ((2 * r : ℕ) + d).toNat / 2 = r + s := by omega
    rw [hidx, choose_shift_eq_prod r s hs_le, mul_div_right_comm]
    have h0 : (Nat.choose (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r) ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by
      have hpow : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
        rw [pow_mul]; norm_num
      rw [hpow]
      have hsq := central_binom_upper r hr
      have hle : ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ 2 ≤ (1 / Real.sqrt (2 * (r : ℝ))) ^ 2 := by
        rw [one_div_pow, Real.sq_sqrt (by positivity)]
        exact le_trans hsq (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hnonneg : 0 ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r := by positivity
      have hrhs : 0 ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by positivity
      nlinarith
    have hprod : ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) ≤
        Real.exp (-(d : ℝ) ^ 2 / (8 * (r : ℝ))) := by
      have hfac : ∀ j ∈ Finset.range s,
          ((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ)) ≤
            Real.exp (-(2 * (j : ℝ) + 1) / (2 * (r : ℝ))) := by
        intro j hj
        have hj_lt : j < s := Finset.mem_range.mp hj
        have hden : 0 < (r : ℝ) + 1 + (j : ℝ) := by positivity
        have hden_le : (r : ℝ) + 1 + (j : ℝ) ≤ 2 * (r : ℝ) := by
          have : j + 1 ≤ r := by omega
          have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
          linarith
        have h1 : ((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ)) =
            1 - (2 * (j : ℝ) + 1) / ((r : ℝ) + 1 + (j : ℝ)) := by field_simp; ring
        have h2 : (2 * (j : ℝ) + 1) / (2 * (r : ℝ)) ≤
            (2 * (j : ℝ) + 1) / ((r : ℝ) + 1 + (j : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hden hden_le
        have h3 := Real.add_one_le_exp (-(2 * (j : ℝ) + 1) / (2 * (r : ℝ)))
        rw [neg_div] at h3 ⊢
        linarith
      calc ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ)))
          ≤ ∏ j ∈ Finset.range s, Real.exp (-(2 * (j : ℝ) + 1) / (2 * (r : ℝ))) := by
            apply Finset.prod_le_prod
            · intro j hj
              have hj_lt : j < s := Finset.mem_range.mp hj
              have : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : j ≤ r)
              exact div_nonneg (by linarith) (by positivity)
            · exact hfac
        _ = Real.exp (∑ j ∈ Finset.range s, (-(2 * (j : ℝ) + 1) / (2 * (r : ℝ)))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(d : ℝ) ^ 2 / (8 * (r : ℝ))) := by
            congr 1
            have hsum : ∑ j ∈ Finset.range s, (-(2 * (j : ℝ) + 1) / (2 * (r : ℝ))) =
                -(∑ j ∈ Finset.range s, (2 * (j : ℝ) + 1)) / (2 * (r : ℝ)) := by
              rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
            rw [hsum, sum_range_odd s]
            have hdR : (d : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hd_eq
            rw [hdR]; ring
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) :=
      Finset.prod_nonneg (fun j hj => by
        have : j < s := Finset.mem_range.mp hj
        have : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : j ≤ r)
        exact div_nonneg (by linarith) (by positivity))
    exact mul_le_mul h0 hprod hprod_nonneg (by positivity)
  · positivity

/-- General 1D Gaussian upper bound for all `m ≥ 1`. -/
lemma q1_le (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    q1 m d ≤ (2 / Real.sqrt (m : ℝ)) * Real.exp (-(d : ℝ) ^ 2 / (16 * (m : ℝ))) := by
  rcases Nat.even_or_odd m with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
  · have hr : 1 ≤ r := by omega
    rw [hr_eq, show r + r = 2 * r by omega]
    have h := q1_even_le r hr d
    have hsqrt : (1 : ℝ) / Real.sqrt (2 * (r : ℝ)) ≤ 2 / Real.sqrt ((2 * r : ℕ) : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    have hexp : Real.exp (-(d : ℝ) ^ 2 / (8 * (r : ℝ))) ≤
        Real.exp (-(d : ℝ) ^ 2 / (16 * ((2 * r : ℕ) : ℝ))) := by
      apply Real.exp_le_exp.mpr
      push_cast
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hsq : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
      have h1 : (d : ℝ) ^ 2 / (16 * (2 * (r : ℝ))) ≤ (d : ℝ) ^ 2 / (8 * (r : ℝ)) :=
        div_le_div_of_nonneg_left hsq (by positivity) (by linarith)
      rw [neg_div, neg_div]; linarith
    exact le_trans h (mul_le_mul hsqrt hexp (Real.exp_pos _).le (by positivity))
  · subst hr_eq
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.mul_zero, zero_add, Nat.cast_one, Real.sqrt_one, div_one, mul_one]
      by_cases hd1 : |d| ≤ 1
      · have hd_cases : d = -1 ∨ d = 0 ∨ d = 1 := by
          have := abs_le.mp hd1; omega
        have hq : q1 1 d ≤ 1 / 2 := by
          rcases hd_cases with rfl | rfl | rfl <;> norm_num [q1]
        have hd_sq : (d : ℝ) ^ 2 ≤ 1 := by
          rcases hd_cases with rfl | rfl | rfl <;> norm_num
        have hexp : (1 : ℝ) / 2 ≤ 2 * Real.exp (-(d : ℝ) ^ 2 / 16) := by
          have h1 : 1 - (d : ℝ) ^ 2 / 16 ≤ Real.exp (-(d : ℝ) ^ 2 / 16) := by
            have := Real.add_one_le_exp (-(d : ℝ) ^ 2 / 16)
            rw [neg_div] at this ⊢; linarith
          linarith
        linarith
      · have hq0 : q1 1 d = 0 := by
          rw [q1_eq_choose]; split_ifs with hc
          · exfalso; apply hd1; rw [abs_le]; omega
          · rfl
        rw [hq0]; positivity
    · have hr1 : 1 ≤ r := by omega
      simp only [q1]
      have h1 := q1_even_le r hr1 (d - 1)
      have h2 := q1_even_le r hr1 (d + 1)
      have hsqrt_le : 1 / Real.sqrt (2 * (r : ℝ)) ≤ (3 / 2 : ℝ) / Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := by
        have hpos1 : 0 < Real.sqrt (2 * (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have hpos2 : 0 < Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_div_iff₀ hpos1 hpos2]
        have hsq : ((2 * r + 1 : ℕ) : ℝ) ≤ (9 / 4 : ℝ) * (2 * (r : ℝ)) := by
          push_cast
          have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          linarith
        have hroot := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (by norm_num)] at hroot
        have h94 : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
          rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h94] at hroot; linarith
      by_cases hd2 : |d| ≤ 1
      · have hd_cases : d = -1 ∨ d = 0 ∨ d = 1 := by
          have := abs_le.mp hd2; omega
        have hd_sq : (d : ℝ) ^ 2 ≤ 1 := by
          rcases hd_cases with rfl | rfl | rfl <;> norm_num
        have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-(d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ))) := by
          have h3 := Real.add_one_le_exp (-(d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ)))
          have hden : (16 : ℝ) ≤ 16 * ((2 * r + 1 : ℕ) : ℝ) := by
            push_cast
            have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            linarith
          have hfrac : (d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ)) ≤ 1 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          rw [neg_div] at h3 ⊢; linarith
        have hb1 : q1 (2 * r) (d - 1) ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by
          have hex : Real.exp (-((d - 1 : ℤ) : ℝ) ^ 2 / (8 * (r : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have hpos_s : 0 ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by positivity
          nlinarith
        have hb2 : q1 (2 * r) (d + 1) ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by
          have hex : Real.exp (-((d + 1 : ℤ) : ℝ) ^ 2 / (8 * (r : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          have hpos_s : 0 ≤ 1 / Real.sqrt (2 * (r : ℝ)) := by positivity
          nlinarith
        have havg : (1 / 2 : ℝ) * (q1 (2 * r) (d - 1) + q1 (2 * r) (d + 1)) ≤
            (3 / 2 : ℝ) / Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := by linarith
        calc (1 / 2 : ℝ) * (q1 (2 * r) (d - 1) + q1 (2 * r) (d + 1))
            ≤ (3 / 2 : ℝ) / Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := havg
          _ = (2 / Real.sqrt ((2 * r + 1 : ℕ) : ℝ)) * (3 / 4) := by ring
          _ ≤ (2 / Real.sqrt ((2 * r + 1 : ℕ) : ℝ)) *
                Real.exp (-(d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      · have hd_ge2 : (2 : ℝ) ≤ |(d : ℝ)| := by
          have : (2 : ℤ) ≤ |d| := by omega
          exact_mod_cast this
        have hdm1 : (d : ℝ) ^ 2 / 4 ≤ ((d - 1 : ℤ) : ℝ) ^ 2 := by
          push_cast
          rcases le_or_gt 0 (d : ℝ) with hp | hn
          · rw [abs_of_nonneg hp] at hd_ge2; nlinarith
          · rw [abs_of_neg hn] at hd_ge2; nlinarith
        have hdp1 : (d : ℝ) ^ 2 / 4 ≤ ((d + 1 : ℤ) : ℝ) ^ 2 := by
          push_cast
          rcases le_or_gt 0 (d : ℝ) with hp | hn
          · rw [abs_of_nonneg hp] at hd_ge2; nlinarith
          · rw [abs_of_neg hn] at hd_ge2; nlinarith
        have hden_cmp : 8 * (r : ℝ) ≤ 4 * ((2 * r + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hexp1 : Real.exp (-((d - 1 : ℤ) : ℝ) ^ 2 / (8 * (r : ℝ))) ≤
            Real.exp (-(d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hle1 : (d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ)) ≤
              ((d - 1 : ℤ) : ℝ) ^ 2 / (8 * (r : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [neg_div, neg_div]; linarith
        have hexp2 : Real.exp (-((d + 1 : ℤ) : ℝ) ^ 2 / (8 * (r : ℝ))) ≤
            Real.exp (-(d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hle2 : (d : ℝ) ^ 2 / (16 * ((2 * r + 1 : ℕ) : ℝ)) ≤
              ((d + 1 : ℤ) : ℝ) ^ 2 / (8 * (r : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [neg_div, neg_div]; linarith
        have hsqrt2 : 1 / Real.sqrt (2 * (r : ℝ)) ≤ 2 / Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := by
          have : (3 / 2 : ℝ) / Real.sqrt ((2 * r + 1 : ℕ) : ℝ) ≤ 2 / Real.sqrt ((2 * r + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
          linarith
        have hb1 := le_trans h1 (mul_le_mul hsqrt2 hexp1 (Real.exp_pos _).le (by positivity))
        have hb2 := le_trans h2 (mul_le_mul hsqrt2 hexp2 (Real.exp_pos _).le (by positivity))
        linarith

/-- Lower bound `1 - u ≥ exp(-2u)` for `0 ≤ u ≤ 1/2`. -/
lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-(2 * u)) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have hpos : 0 < 1 + 2 * u := by linarith
  have h2 : Real.exp (-(2 * u)) ≤ (1 + 2 * u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : (1 + 2 * u)⁻¹ ≤ 1 - u := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  exact le_trans h2 h3

/-- Even-step 1D lower bound for `|d| ≤ √(2r)` and `r ≥ 8`. -/
lemma q1_even_ge (r : ℕ) (hr : 8 ≤ r) (d : ℤ) (hd : (d : ℝ) ^ 2 ≤ 2 * (r : ℝ))
    (hpar : ((2 * r : ℕ) + d) % 2 = 0) :
    1 / (8 * Real.sqrt (2 * (r : ℝ))) ≤ q1 (2 * r) d := by
  wlog hd0 : 0 ≤ d generalizing d
  · have h := this (-d) (by simpa using hd) (by omega) (by omega)
    rwa [q1_neg] at h
  have hd_le_2r : d ≤ (2 * r : ℕ) := by
    have hrR : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsq : (d : ℝ) ^ 2 ≤ (2 * (r : ℝ)) ^ 2 := by nlinarith
    have hle : (d : ℝ) ≤ 2 * (r : ℝ) := by nlinarith [show (0 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd0]
    exact_mod_cast hle
  rw [q1_eq_choose, if_pos ⟨by omega, hd_le_2r, hpar⟩]
  set s := d.toNat / 2
  have hd_eq : d = (2 * s : ℕ) := by omega
  have hdR : (d : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hd_eq
  have hs_sq : 4 * (s : ℝ) ^ 2 ≤ 2 * (r : ℝ) := by rw [hdR] at hd; nlinarith
  have hs_le_r4 : 4 * (s : ℝ) ≤ (r : ℝ) := by
    have hrR : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hs_le : s ≤ r := by
    have : (s : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hidx : ((2 * r : ℕ) + d).toNat / 2 = r + s := by omega
  rw [hidx, choose_shift_eq_prod r s hs_le, mul_div_right_comm]
  have h0 : 1 / (2 * Real.sqrt (2 * (r : ℝ))) ≤ (Nat.choose (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r) := by
    have hpow : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by rw [pow_mul]; norm_num
    rw [hpow]
    have hsq := central_binom_lower r (by omega)
    have hle : (1 / (2 * Real.sqrt (2 * (r : ℝ)))) ^ 2 ≤
        ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have : (1 : ℝ) / (4 * (2 * (r : ℝ))) ≤ 1 / (4 * (r : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [show (2 : ℝ) ^ 2 * (2 * (r : ℝ)) = 4 * (2 * (r : ℝ)) by ring]
    have hnonneg : 0 ≤ (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r := by positivity
    nlinarith [Real.sqrt_nonneg (2 * (r : ℝ))]
  have hprod_ge : (1 / 4 : ℝ) ≤
      ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) := by
    have hfac : ∀ j ∈ Finset.range s,
        Real.exp (-2 * ((2 * (j : ℝ) + 1) / (r : ℝ))) ≤
          ((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ)) := by
      intro j hj
      have hj_lt : j < s := Finset.mem_range.mp hj
      have hu0 : 0 ≤ (2 * (j : ℝ) + 1) / (r : ℝ) := by positivity
      have hu1 : (2 * (j : ℝ) + 1) / (r : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hj_lt
        linarith
      have hexp := exp_neg_two_mul_le_one_sub hu0 hu1
      have hden_ge : (r : ℝ) ≤ (r : ℝ) + 1 + (j : ℝ) := by linarith
      have hdiv_le : (2 * (j : ℝ) + 1) / ((r : ℝ) + 1 + (j : ℝ)) ≤
          (2 * (j : ℝ) + 1) / (r : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have heq : ((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ)) =
          1 - (2 * (j : ℝ) + 1) / ((r : ℝ) + 1 + (j : ℝ)) := by field_simp; ring
      have hneg : -(2 * ((2 * (j : ℝ) + 1) / (r : ℝ))) = -2 * ((2 * (j : ℝ) + 1) / (r : ℝ)) := by ring
      rw [hneg] at hexp
      rw [heq]; linarith
    have hprod_exp : Real.exp (-(1 : ℝ)) ≤
        ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) := by
      calc Real.exp (-(1 : ℝ))
          ≤ Real.exp (∑ j ∈ Finset.range s, (-2 * ((2 * (j : ℝ) + 1) / (r : ℝ)))) := by
            apply Real.exp_le_exp.mpr
            have hsum : ∑ j ∈ Finset.range s, (-2 * ((2 * (j : ℝ) + 1) / (r : ℝ))) =
                -(2 * (s : ℝ) ^ 2 / (r : ℝ)) := by
              rw [← Finset.mul_sum, ← Finset.sum_div, sum_range_odd s]; ring
            rw [hsum]
            have hle1 : 2 * (s : ℝ) ^ 2 / (r : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith
        _ = ∏ j ∈ Finset.range s, Real.exp (-2 * ((2 * (j : ℝ) + 1) / (r : ℝ))) :=
            Real.exp_sum _ _
        _ ≤ ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) :=
            Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hfac
    have he4 : (1 / 4 : ℝ) ≤ Real.exp (-(1 : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hsq : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(1 : ℝ)) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    exact le_trans he4 hprod_exp
  calc 1 / (8 * Real.sqrt (2 * (r : ℝ)))
      = (1 / (2 * Real.sqrt (2 * (r : ℝ)))) * (1 / 4) := by ring
    _ ≤ ((Nat.choose (2 * r) r : ℝ) / (2 : ℝ) ^ (2 * r)) *
          ∏ j ∈ Finset.range s, (((r : ℝ) - (j : ℝ)) / ((r : ℝ) + 1 + (j : ℝ))) :=
        mul_le_mul h0 hprod_ge (by norm_num) (by positivity)

/-- General 1D lower bound for `m ≥ 16`, `d^2 ≤ m`, and `m + d` even. -/
lemma q1_ge (m : ℕ) (hm : 16 ≤ m) (d : ℤ) (hd : (d : ℝ) ^ 2 ≤ (m : ℝ))
    (hpar : ((m : ℤ) + d) % 2 = 0) :
    1 / (16 * Real.sqrt (m : ℝ)) ≤ q1 m d := by
  rcases Nat.even_or_odd m with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
  · have hr8 : 8 ≤ r := by omega
    rw [hr_eq, show r + r = 2 * r by omega] at hd hpar ⊢
    have h := q1_even_ge r hr8 d (by push_cast at hd; exact hd) hpar
    have h2 : 1 / (16 * Real.sqrt ((2 * r : ℕ) : ℝ)) ≤ 1 / (8 * Real.sqrt (2 * (r : ℝ))) := by
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.sqrt_nonneg (2 * (r : ℝ))])
    exact le_trans h2 h
  · subst hr_eq
    have hr8 : 8 ≤ r := by omega
    simp only [q1]
    have hd_ne0 : d ≠ 0 := by omega
    by_cases hd_pos : 0 < d
    · have hdm1_sq : ((d - 1 : ℤ) : ℝ) ^ 2 ≤ 2 * (r : ℝ) := by
        push_cast at hd ⊢
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        nlinarith
      have hpar' : ((2 * r : ℕ) + (d - 1)) % 2 = 0 := by omega
      have hge := q1_even_ge r hr8 (d - 1) hdm1_sq hpar'
      have hsqrt_le : Real.sqrt (2 * (r : ℝ)) ≤ Real.sqrt ((2 * r + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have h1 : 1 / (16 * Real.sqrt ((2 * r + 1 : ℕ) : ℝ)) ≤
          (1 / 2 : ℝ) * (1 / (8 * Real.sqrt (2 * (r : ℝ)))) := by
        rw [show (1 / 2 : ℝ) * (1 / (8 * Real.sqrt (2 * (r : ℝ)))) =
          1 / (16 * Real.sqrt (2 * (r : ℝ))) by ring]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [q1_nonneg (2 * r) (d + 1)]
    · have hd_neg : d < 0 := by omega
      have hdp1_sq : ((d + 1 : ℤ) : ℝ) ^ 2 ≤ 2 * (r : ℝ) := by
        push_cast at hd ⊢
        have hd1 : (d : ℝ) ≤ -1 := by exact_mod_cast (by omega : d ≤ -1)
        nlinarith
      have hpar' : ((2 * r : ℕ) + (d + 1)) % 2 = 0 := by omega
      have hge := q1_even_ge r hr8 (d + 1) hdp1_sq hpar'
      have hsqrt_le : Real.sqrt (2 * (r : ℝ)) ≤ Real.sqrt ((2 * r + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have h1 : 1 / (16 * Real.sqrt ((2 * r + 1 : ℕ) : ℝ)) ≤
          (1 / 2 : ℝ) * (1 / (8 * Real.sqrt (2 * (r : ℝ)))) := by
        rw [show (1 / 2 : ℝ) * (1 / (8 * Real.sqrt (2 * (r : ℝ)))) =
          1 / (16 * Real.sqrt (2 * (r : ℝ))) by ring]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [q1_nonneg (2 * r) (d - 1)]

/-- Exponential upper bound on a single coordinate exceeding `n / 2`. -/
lemma tri_tail_hi_1 (n : ℕ) :
    ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
      (if n < 2 * m1 then tri n m1 m2 m3 else 0) ≤ Real.exp (-(n : ℝ) / 20) := by
  have h1 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m1 then tri n m1 m2 m3 * (2 : ℝ) ^ ((n : ℝ) / 2) else 0) ≤
      ((4 : ℝ) / 3) ^ n := by
    have hgen := trinomial_pow n 2 1 1
    simp only [one_pow, mul_one] at hgen
    have h43 : ((2 : ℝ) + 1 + 1) / 3 = 4 / 3 := by norm_num
    rw [h43] at hgen
    rw [← hgen]
    apply Finset.sum_le_sum; intro m1 _
    apply Finset.sum_le_sum; intro m2 _
    apply Finset.sum_le_sum; intro m3 _
    split_ifs with hm
    · apply mul_le_mul_of_nonneg_left _ (tri_nonneg n m1 m2 m3)
      rw [← Real.rpow_natCast (2 : ℝ) m1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (n : ℝ) ≤ 2 * (m1 : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m1)
        linarith)
    · exact mul_nonneg (tri_nonneg n m1 m2 m3) (by positivity)
  have hfactor : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m1 then tri n m1 m2 m3 * (2 : ℝ) ^ ((n : ℝ) / 2) else 0) =
      (2 : ℝ) ^ ((n : ℝ) / 2) *
        ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if n < 2 * m1 then tri n m1 m2 m3 else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m3 _
    split_ifs <;> ring
  rw [hfactor] at h1
  have hpow2_pos : 0 < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hle : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m1 then tri n m1 m2 m3 else 0) ≤
      ((4 : ℝ) / 3) ^ n / (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [le_div_iff₀ hpow2_pos]; linarith
  -- Compare ((4/3)^n / 2^(n/2))^2 = (8/9)^n ≤ exp(-n/10) = (exp(-n/20))^2
  have hbase : ((4 : ℝ) / 3) ^ n / (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.exp (-(n : ℝ) / 20) := by
    have hsq1 : (((4 : ℝ) / 3) ^ n / (2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = ((8 : ℝ) / 9) ^ n := by
      rw [div_pow, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num)]
      have h2n : ((n : ℝ) / 2) * (2 : ℕ) = (n : ℝ) := by push_cast; ring
      rw [h2n, Real.rpow_natCast, show n * 2 = 2 * n by ring, pow_mul, ← div_pow]
      congr 1; norm_num
    have hsq2 : (Real.exp (-(n : ℝ) / 20)) ^ 2 = Real.exp (-(n : ℝ) / 10) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h89 : (8 : ℝ) / 9 ≤ Real.exp (-(1 : ℝ) / 10) := by
      have := Real.add_one_le_exp (-(1 : ℝ) / 10)
      linarith
    have hpow89 : ((8 : ℝ) / 9) ^ n ≤ Real.exp (-(n : ℝ) / 10) := by
      calc ((8 : ℝ) / 9) ^ n
          ≤ (Real.exp (-(1 : ℝ) / 10)) ^ n := pow_le_pow_left₀ (by norm_num) h89 n
        _ = Real.exp ((n : ℝ) * (-(1 : ℝ) / 10)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-(n : ℝ) / 10) := by congr 1; ring
    have hnonneg : 0 ≤ ((4 : ℝ) / 3) ^ n / (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    nlinarith [Real.exp_pos (-(n : ℝ) / 20)]
  exact le_trans hle hbase

/-- Exponential upper bound on a single coordinate below `n / 4`. -/
lemma tri_tail_lo_1 (n : ℕ) :
    ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
      (if 4 * m1 < n then tri n m1 m2 m3 else 0) ≤ Real.exp (-(n : ℝ) / 200) := by
  have h1 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m1 < n then tri n m1 m2 m3 * ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) else 0) ≤
      ((5 : ℝ) / 6) ^ n := by
    have hgen := trinomial_pow n (1 / 2) 1 1
    simp only [one_pow, mul_one] at hgen
    have h56 : ((1 / 2 : ℝ) + 1 + 1) / 3 = 5 / 6 := by norm_num
    rw [h56] at hgen
    rw [← hgen]
    apply Finset.sum_le_sum; intro m1 _
    apply Finset.sum_le_sum; intro m2 _
    apply Finset.sum_le_sum; intro m3 _
    split_ifs with hm
    · apply mul_le_mul_of_nonneg_left _ (tri_nonneg n m1 m2 m3)
      rw [← Real.rpow_natCast (1 / 2 : ℝ) m1]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
        have : 4 * (m1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * m1 ≤ n)
        linarith)
    · exact mul_nonneg (tri_nonneg n m1 m2 m3) (by positivity)
  have hfactor : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m1 < n then tri n m1 m2 m3 * ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) else 0) =
      ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) *
        ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if 4 * m1 < n then tri n m1 m2 m3 else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m1 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m2 _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m3 _
    split_ifs <;> ring
  rw [hfactor] at h1
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ ((n : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hle : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m1 < n then tri n m1 m2 m3 else 0) ≤
      ((5 : ℝ) / 6) ^ n / ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) := by
    rw [le_div_iff₀ hpow_pos]; linarith
  -- Compare 4th powers: ((5/6)^n / (1/2)^(n/4))^4 = (1250/1296)^n ≤ exp(-n/50) = (exp(-n/200))^4
  have hbase : ((5 : ℝ) / 6) ^ n / ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) ≤ Real.exp (-(n : ℝ) / 200) := by
    have h4a : (((5 : ℝ) / 6) ^ n / ((1 / 2 : ℝ) ^ ((n : ℝ) / 4))) ^ 4 = ((1250 : ℝ) / 1296) ^ n := by
      rw [div_pow, ← pow_mul, ← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) 4,
          ← Real.rpow_mul (by norm_num)]
      have h4n : ((n : ℝ) / 4) * (4 : ℕ) = (n : ℝ) := by push_cast; ring
      rw [h4n, Real.rpow_natCast, show n * 4 = 4 * n by ring, pow_mul, ← div_pow]
      congr 1; norm_num
    have h4b : (Real.exp (-(n : ℝ) / 200)) ^ 4 = Real.exp (-(n : ℝ) / 50) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1250 : (1250 : ℝ) / 1296 ≤ Real.exp (-(1 : ℝ) / 50) := by
      have hpos : (0 : ℝ) < Real.exp (-(1 : ℝ) / 50) := Real.exp_pos _
      -- exp(-1/50) = 1 / exp(1/50), wait: exp(-1/50) ≥ 1 - 1/50 = 49/50 = 0.98 > 1250/1296 = 0.9645!
      have := Real.add_one_le_exp (-(1 : ℝ) / 50)
      linarith
    have hpow : ((1250 : ℝ) / 1296) ^ n ≤ Real.exp (-(n : ℝ) / 50) := by
      calc ((1250 : ℝ) / 1296) ^ n
          ≤ (Real.exp (-(1 : ℝ) / 50)) ^ n := pow_le_pow_left₀ (by norm_num) h1250 n
        _ = Real.exp ((n : ℝ) * (-(1 : ℝ) / 50)) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (-(n : ℝ) / 50) := by congr 1; ring
    have hnonneg : 0 ≤ ((5 : ℝ) / 6) ^ n / ((1 / 2 : ℝ) ^ ((n : ℝ) / 4)) := by positivity
    have h4le : (((5 : ℝ) / 6) ^ n / ((1 / 2 : ℝ) ^ ((n : ℝ) / 4))) ^ 4 ≤
        (Real.exp (-(n : ℝ) / 200)) ^ 4 := by rw [h4a, h4b]; exact hpow
    have hsq_le : (((5 : ℝ) / 6) ^ n / ((1 / 2 : ℝ) ^ ((n : ℝ) / 4))) ^ 2 ≤
        (Real.exp (-(n : ℝ) / 200)) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos (-(n : ℝ) / 200)]
  exact le_trans hle hbase

/-- Symmetry of `tri`: swapping coordinates preserves `tri`. -/
lemma tri_swap12 (n m1 m2 m3 : ℕ) : tri n m1 m2 m3 = tri n m2 m1 m3 := by
  unfold tri
  have h : m1 + m2 + m3 = n ↔ m2 + m1 + m3 = n := by omega
  simp only [h]; split_ifs <;> ring

lemma tri_swap13 (n m1 m2 m3 : ℕ) : tri n m1 m2 m3 = tri n m3 m2 m1 := by
  unfold tri
  have h : m1 + m2 + m3 = n ↔ m3 + m2 + m1 = n := by omega
  simp only [h]; split_ifs <;> ring

/-- Total bad-tail weight: any `m_i ∉ [n/4, n/2]` has combined weight `≤ 6 * exp(-n/200)`. -/
lemma tri_bad_tail_le (n : ℕ) :
    ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
      (if ¬ (n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n)
       then tri n m1 m2 m3 else 0) ≤
    6 * Real.exp (-(n : ℝ) / 200) := by
  have hhi_le : Real.exp (-(n : ℝ) / 20) ≤ Real.exp (-(n : ℝ) / 200) :=
    Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  have hpoint : ∀ m1 m2 m3,
      (if ¬ (n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n)
       then tri n m1 m2 m3 else 0) ≤
      (if 4 * m1 < n then tri n m1 m2 m3 else 0) +
      (if n < 2 * m1 then tri n m1 m2 m3 else 0) +
      (if 4 * m2 < n then tri n m1 m2 m3 else 0) +
      (if n < 2 * m2 then tri n m1 m2 m3 else 0) +
      (if 4 * m3 < n then tri n m1 m2 m3 else 0) +
      (if n < 2 * m3 then tri n m1 m2 m3 else 0) := by
    intro m1 m2 m3
    have ht := tri_nonneg n m1 m2 m3
    by_cases hgood : n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n
    · rw [if_neg (not_not.mpr hgood)]
      positivity
    · rw [if_pos hgood]
      have hor : 4 * m1 < n ∨ n < 2 * m1 ∨ 4 * m2 < n ∨ n < 2 * m2 ∨ 4 * m3 < n ∨ n < 2 * m3 := by omega
      rcases hor with h | h | h | h | h | h <;>
        (split_ifs <;> linarith)
  have hlo2 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m2 < n then tri n m1 m2 m3 else 0) ≤ Real.exp (-(n : ℝ) / 200) := by
    rw [Finset.sum_comm]
    have heq : ∑ m2 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if 4 * m2 < n then tri n m1 m2 m3 else 0) =
        ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if 4 * m1 < n then tri n m1 m2 m3 else 0) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _; rw [tri_swap12]
    rw [heq]; exact tri_tail_lo_1 n
  have hhi2 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m2 then tri n m1 m2 m3 else 0) ≤ Real.exp (-(n : ℝ) / 20) := by
    rw [Finset.sum_comm]
    have heq : ∑ m2 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if n < 2 * m2 then tri n m1 m2 m3 else 0) =
        ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if n < 2 * m1 then tri n m1 m2 m3 else 0) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _; rw [tri_swap12]
    rw [heq]; exact tri_tail_hi_1 n
  have hlo3 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m3 < n then tri n m1 m2 m3 else 0) ≤ Real.exp (-(n : ℝ) / 200) := by
    have hsw : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if 4 * m3 < n then tri n m1 m2 m3 else 0) =
        ∑ m3 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (n + 1),
          (if 4 * m3 < n then tri n m3 m2 m1 else 0) := by
      trans (∑ m1 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1),
        (if 4 * m3 < n then tri n m1 m2 m3 else 0))
      · apply Finset.sum_congr rfl; intro m1 _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m3 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m2 _
        apply Finset.sum_congr rfl; intro m1 _; rw [tri_swap13]
    rw [hsw]; exact tri_tail_lo_1 n
  have hhi3 : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m3 then tri n m1 m2 m3 else 0) ≤ Real.exp (-(n : ℝ) / 20) := by
    have hsw : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if n < 2 * m3 then tri n m1 m2 m3 else 0) =
        ∑ m3 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m1 ∈ Finset.range (n + 1),
          (if n < 2 * m3 then tri n m3 m2 m1 else 0) := by
      trans (∑ m1 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1),
        (if n < 2 * m3 then tri n m1 m2 m3 else 0))
      · apply Finset.sum_congr rfl; intro m1 _; exact Finset.sum_comm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m3 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m2 _
        apply Finset.sum_congr rfl; intro m1 _; rw [tri_swap13]
    rw [hsw]; exact tri_tail_hi_1 n
  have hsum_le : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if ¬ (n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n)
         then tri n m1 m2 m3 else 0) ≤
      (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m1 < n then tri n m1 m2 m3 else 0)) +
      (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m1 then tri n m1 m2 m3 else 0)) +
      (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m2 < n then tri n m1 m2 m3 else 0)) +
      (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m2 then tri n m1 m2 m3 else 0)) +
      (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if 4 * m3 < n then tri n m1 m2 m3 else 0)) +
      (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if n < 2 * m3 then tri n m1 m2 m3 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro m1 _
    apply Finset.sum_le_sum; intro m2 _
    apply Finset.sum_le_sum; intro m3 _
    exact hpoint m1 m2 m3
  linarith [tri_tail_lo_1 n, tri_tail_hi_1 n, hlo2, hhi2, hlo3, hhi3]

/-- Parity weight of `tri n`: any prescribed parity of `(m1, m2)` has weight `≥ 1/5` for `n ≥ 3`. -/
lemma tri_parity_ge (n : ℕ) (hn : 3 ≤ n) (a b : ℤ) :
    (1 / 5 : ℝ) ≤
      ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0 then tri n m1 m2 m3 else 0) := by
  let s1 : ℝ := if a % 2 = 0 then 1 else -1
  let s2 : ℝ := if b % 2 = 0 then 1 else -1
  have hind : ∀ m1 m2 : ℕ,
      (if ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0 then (1 : ℝ) else 0) =
      (1 / 4 : ℝ) * (1 + s1 * (-1 : ℝ) ^ m1 + s2 * (-1 : ℝ) ^ m2 +
        (s1 * s2) * ((-1 : ℝ) ^ m1 * (-1 : ℝ) ^ m2)) := by
    intro m1 m2
    have hm1 : (-1 : ℝ) ^ m1 = if m1 % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd m1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmod : (k + k) % 2 = 0 := by omega
        rw [if_pos hmod, show k + k = 2 * k by omega, pow_mul]; norm_num
      · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        rw [if_neg hmod, pow_add, pow_mul]; norm_num
    have hm2 : (-1 : ℝ) ^ m2 = if m2 % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd m2 with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmod : (k + k) % 2 = 0 := by omega
        rw [if_pos hmod, show k + k = 2 * k by omega, pow_mul]; norm_num
      · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
        rw [if_neg hmod, pow_add, pow_mul]; norm_num
    rw [hm1, hm2]
    dsimp only [s1, s2]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have h1 : m1 % 2 = 0 ∨ m1 % 2 = 1 := by omega
    have h2 : m2 % 2 = 0 ∨ m2 % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      (simp only [ha, hb, h1, h2, ↓reduceIte, one_ne_zero];
       by_cases hc : ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0 <;>
       simp only [hc, ↓reduceIte] <;> first | (norm_num; done) | (exfalso; omega))
  have hsum_eq :
      ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0 then tri n m1 m2 m3 else 0) =
      (1 / 4 : ℝ) * (((1 + 1 + 1) / 3 : ℝ) ^ n + s1 * (((-1) + 1 + 1) / 3 : ℝ) ^ n +
        s2 * ((1 + (-1) + 1) / 3 : ℝ) ^ n + (s1 * s2) * (((-1) + (-1) + 1) / 3 : ℝ) ^ n) := by
    rw [← trinomial_pow n 1 1 1, ← trinomial_pow n (-1) 1 1,
        ← trinomial_pow n 1 (-1) 1, ← trinomial_pow n (-1) (-1) 1]
    simp only [one_pow, mul_one, one_mul]
    have hmul_sum : ∀ (c : ℝ) (f : ℕ → ℕ → ℕ → ℝ),
        c * ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          f m1 m2 m3 =
        ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          c * f m1 m2 m3 := by
      intro c f
      simp_rw [Finset.mul_sum]
    rw [hmul_sum s1, hmul_sum s2, hmul_sum (s1 * s2)]
    simp_rw [← Finset.sum_add_distrib]
    rw [hmul_sum (1 / 4 : ℝ)]
    apply Finset.sum_congr rfl; intro m1 _
    apply Finset.sum_congr rfl; intro m2 _
    apply Finset.sum_congr rfl; intro m3 _
    have hi := hind m1 m2
    by_cases hc : ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0
    · rw [if_pos hc] at hi ⊢; linear_combination tri n m1 m2 m3 * hi
    · rw [if_neg hc] at hi ⊢; linear_combination tri n m1 m2 m3 * hi
  rw [hsum_eq]
  have hs1 : |s1| = 1 := by dsimp only [s1]; split_ifs <;> norm_num
  have hs2 : |s2| = 1 := by dsimp only [s2]; split_ifs <;> norm_num
  have hpow3 : (1 / 3 : ℝ) ^ n ≤ 1 / 27 := by
    calc (1 / 3 : ℝ) ^ n ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 27 := by norm_num
  have ht1 : -(1 / 27 : ℝ) ≤ s1 * (((-1 : ℝ) + 1 + 1) / 3) ^ n := by
    rw [show ((-1 : ℝ) + 1 + 1) / 3 = 1 / 3 by norm_num]
    have h1 : |s1 * (1 / 3 : ℝ) ^ n| ≤ 1 / 27 := by
      rw [abs_mul, hs1, one_mul, abs_of_nonneg (by positivity)]; exact hpow3
    linarith [(abs_le.mp h1).1]
  have ht2 : -(1 / 27 : ℝ) ≤ s2 * ((1 + (-1 : ℝ) + 1) / 3) ^ n := by
    rw [show (1 + (-1 : ℝ) + 1) / 3 = 1 / 3 by norm_num]
    have h1 : |s2 * (1 / 3 : ℝ) ^ n| ≤ 1 / 27 := by
      rw [abs_mul, hs2, one_mul, abs_of_nonneg (by positivity)]; exact hpow3
    linarith [(abs_le.mp h1).1]
  have ht3 : -(1 / 27 : ℝ) ≤ (s1 * s2) * (((-1 : ℝ) + (-1) + 1) / 3) ^ n := by
    rw [show ((-1 : ℝ) + (-1) + 1) / 3 = -(1 / 3) by norm_num]
    have h1 : |(s1 * s2) * (-(1 / 3 : ℝ)) ^ n| ≤ 1 / 27 := by
      rw [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul, abs_pow, abs_neg,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      exact hpow3
    linarith [(abs_le.mp h1).1]
  have hone : ((1 + 1 + 1 : ℝ) / 3) ^ n = 1 := by norm_num
  linarith

/-- Lower bound on `p3 n (a, b, c)` in the diffusive window `4 c^2 ≤ n ≤ 8 c^2`. -/
lemma p3_diffusive_lower (a b c : ℤ) (n : ℕ) (hc : 100 ≤ c) (ha : |a| ≤ c) (hb : |b| ≤ c)
    (hn_lo : 4 * c.toNat ^ 2 ≤ n) (hn_hi : n ≤ 8 * c.toNat ^ 2)
    (hpar : ((n : ℤ) + a + b + c) % 2 = 0) :
    (1 : ℝ) / (400000 * (c : ℝ) ^ 3) ≤ p3 n (a, b, c) := by
  classical
  rw [p3_eq_sum_tri]
  have hn_big : 40000 ≤ n := by
    have : 100 ≤ c.toNat := by omega
    nlinarith
  have hbad_small : 6 * Real.exp (-(n : ℝ) / 200) ≤ 1 / 10 := by
    have h1 : (200 : ℝ) ≤ (n : ℝ) / 200 := by
      have : (40000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
      linarith
    have h2 : Real.exp (-(n : ℝ) / 200) ≤ Real.exp (-(200 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-(200 : ℝ)) ≤ 1 / 201 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (200 : ℝ)
      linarith
    linarith
  let good (m1 m2 m3 : ℕ) : Prop :=
    n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n ∧
    ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0
  have hgood_wt : (1 / 10 : ℝ) ≤
      ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
        (if good m1 m2 m3 then tri n m1 m2 m3 else 0) := by
    have hpar_ge := tri_parity_ge n (by omega) a b
    have hbad_le := tri_bad_tail_le n
    have hpt : ∀ m1 m2 m3 : ℕ,
        (if ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0 then tri n m1 m2 m3 else 0) ≤
        (if good m1 m2 m3 then tri n m1 m2 m3 else 0) +
        (if ¬ (n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n)
         then tri n m1 m2 m3 else 0) := by
      intro m1 m2 m3
      have ht := tri_nonneg n m1 m2 m3
      dsimp only [good]
      by_cases h1 : n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n
      · by_cases h2 : ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0
        · rw [if_pos h2, if_pos ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h2.1, h2.2⟩,
              if_neg (not_not.mpr h1)]; linarith
        · rw [if_neg h2, if_neg (by tauto), if_neg (not_not.mpr h1)]; linarith
      · by_cases h2 : ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0
        · rw [if_pos h2, if_neg (by tauto), if_pos h1]; linarith
        · rw [if_neg h2, if_neg (by tauto), if_pos h1]; linarith
    have hsum : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if ((m1 : ℤ) + a) % 2 = 0 ∧ ((m2 : ℤ) + b) % 2 = 0 then tri n m1 m2 m3 else 0) ≤
        (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if good m1 m2 m3 then tri n m1 m2 m3 else 0)) +
        (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if ¬ (n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n)
           then tri n m1 m2 m3 else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro m1 _
      apply Finset.sum_le_sum; intro m2 _
      apply Finset.sum_le_sum; intro m3 _
      exact hpt m1 m2 m3
    linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < c)
  have hterm_ge : ∀ m1 m2 m3,
      (if good m1 m2 m3 then tri n m1 m2 m3 else 0) * ((1 : ℝ) / (40000 * (c : ℝ) ^ 3)) ≤
      tri n m1 m2 m3 * (q1 m1 a * q1 m2 b * q1 m3 c) := by
    intro m1 m2 m3
    by_cases hsum : m1 + m2 + m3 = n
    · by_cases hg : good m1 m2 m3
      · rw [if_pos hg]
        apply mul_le_mul_of_nonneg_left _ (tri_nonneg n m1 m2 m3)
        rcases hg with ⟨hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm3_lo, hm3_hi, hp1, hp2⟩
        have hp3 : ((m3 : ℤ) + c) % 2 = 0 := by omega
        have hc_eq : (c.toNat : ℝ) = (c : ℝ) := by
          have : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hc2_le : (c : ℝ) ^ 2 ≤ (n : ℝ) / 4 := by
          have : (4 * c.toNat ^ 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
          rw [hc_eq] at this; linarith
        have hn_le : (n : ℝ) ≤ 8 * (c : ℝ) ^ 2 := by
          have : (n : ℝ) ≤ (8 * c.toNat ^ 2 : ℝ) := by exact_mod_cast hn_hi
          rw [hc_eq] at this; linarith
        have ha2 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by
          have : |(a : ℝ)| ≤ (c : ℝ) := by exact_mod_cast ha
          nlinarith [abs_nonneg (a : ℝ), sq_abs (a : ℝ)]
        have hb2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := by
          have : |(b : ℝ)| ≤ (c : ℝ) := by exact_mod_cast hb
          nlinarith [abs_nonneg (b : ℝ), sq_abs (b : ℝ)]
        have hq1 := q1_ge m1 (by omega) a (by
          have : (n : ℝ) ≤ 4 * (m1 : ℝ) := by exact_mod_cast hm1_lo
          linarith) hp1
        have hq2 := q1_ge m2 (by omega) b (by
          have : (n : ℝ) ≤ 4 * (m2 : ℝ) := by exact_mod_cast hm2_lo
          linarith) hp2
        have hq3 := q1_ge m3 (by omega) c (by
          have : (n : ℝ) ≤ 4 * (m3 : ℝ) := by exact_mod_cast hm3_lo
          linarith) hp3
        have hs1 : Real.sqrt (m1 : ℝ) ≤ 2 * (c : ℝ) := by
          have : 2 * (m1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm1_hi
          calc Real.sqrt (m1 : ℝ) ≤ Real.sqrt ((2 * (c : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * (c : ℝ) := Real.sqrt_sq (by linarith)
        have hs2 : Real.sqrt (m2 : ℝ) ≤ 2 * (c : ℝ) := by
          have : 2 * (m2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm2_hi
          calc Real.sqrt (m2 : ℝ) ≤ Real.sqrt ((2 * (c : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * (c : ℝ) := Real.sqrt_sq (by linarith)
        have hs3 : Real.sqrt (m3 : ℝ) ≤ 2 * (c : ℝ) := by
          have : 2 * (m3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm3_hi
          calc Real.sqrt (m3 : ℝ) ≤ Real.sqrt ((2 * (c : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * (c : ℝ) := Real.sqrt_sq (by linarith)
        have hm1_pos : (0 : ℝ) < Real.sqrt (m1 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m1))
        have hm2_pos : (0 : ℝ) < Real.sqrt (m2 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m2))
        have hm3_pos : (0 : ℝ) < Real.sqrt (m3 : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m3))
        have hb1 : 1 / (32 * (c : ℝ)) ≤ q1 m1 a :=
          le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hq1
        have hb2 : 1 / (32 * (c : ℝ)) ≤ q1 m2 b :=
          le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hq2
        have hb3 : 1 / (32 * (c : ℝ)) ≤ q1 m3 c :=
          le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hq3
        have hprod : (1 / (32 * (c : ℝ))) * (1 / (32 * (c : ℝ))) * (1 / (32 * (c : ℝ))) ≤
            q1 m1 a * q1 m2 b * q1 m3 c :=
          mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (q1_nonneg m1 a)) hb3
            (by positivity) (mul_nonneg (q1_nonneg m1 a) (q1_nonneg m2 b))
        have h32 : (1 : ℝ) / (40000 * (c : ℝ) ^ 3) ≤
            (1 / (32 * (c : ℝ))) * (1 / (32 * (c : ℝ))) * (1 / (32 * (c : ℝ))) := by
          rw [show (1 / (32 * (c : ℝ))) * (1 / (32 * (c : ℝ))) * (1 / (32 * (c : ℝ))) =
            1 / (32768 * (c : ℝ) ^ 3) by ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hc_pos 3])
        exact le_trans h32 hprod
      · rw [if_neg hg, zero_mul]
        exact mul_nonneg (tri_nonneg n m1 m2 m3)
          (mul_nonneg (mul_nonneg (q1_nonneg m1 a) (q1_nonneg m2 b)) (q1_nonneg m3 c))
    · have htri0 : tri n m1 m2 m3 = 0 := by unfold tri; rw [if_neg hsum]
      rw [htri0]; split_ifs <;> simp
  calc (1 : ℝ) / (400000 * (c : ℝ) ^ 3)
      = (1 / 10 : ℝ) * ((1 : ℝ) / (40000 * (c : ℝ) ^ 3)) := by ring
    _ ≤ (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if good m1 m2 m3 then tri n m1 m2 m3 else 0)) * ((1 : ℝ) / (40000 * (c : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_right hgood_wt (by positivity)
    _ = ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if good m1 m2 m3 then tri n m1 m2 m3 else 0) * ((1 : ℝ) / (40000 * (c : ℝ) ^ 3)) := by
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (q1 m1 a * q1 m2 b * q1 m3 c) := by
        apply Finset.sum_le_sum; intro m1 _
        apply Finset.sum_le_sum; intro m2 _
        apply Finset.sum_le_sum; intro m3 _
        exact hterm_ge m1 m2 m3

/-- 3D Green's function lower bound on `[0, 10 * c^2)`. -/
theorem green_lower (a b c : ℤ) (hc : 100 ≤ c) (ha : |a| ≤ c) (hb : |b| ≤ c) :
    (1 : ℝ) / (400000 * (c : ℝ)) ≤ ∑ n ∈ Finset.range (10 * c.toNat ^ 2), p3 n (a, b, c) := by
  let N := c.toNat
  have hN100 : 100 ≤ N := by omega
  have hc_eq : (N : ℝ) = (c : ℝ) := by
    have : (N : ℤ) = c := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  -- Pick the `N^2` values `n = 4 * N^2 + 2 * k + r` for `k ∈ range (N^2)` matching parity
  let r : ℕ := if ((a + b + c) % 2 = 0) then 0 else 1
  let f : ℕ → ℕ := fun k => 4 * N ^ 2 + 2 * k + r
  have hf_maps : ∀ k ∈ Finset.range (N ^ 2), f k ∈ Finset.range (10 * N ^ 2) := by
    intro k hk
    have hk_lt : k < N ^ 2 := Finset.mem_range.mp hk
    have hr_le : r ≤ 1 := by dsimp only [r]; split_ifs <;> omega
    rw [Finset.mem_range]; dsimp only [f]; nlinarith
  have hf_inj : Set.InjOn f ↑(Finset.range (N ^ 2)) := by
    intro k1 _ k2 _ heq; dsimp only [f] at heq; omega
  have hsub : (Finset.range (N ^ 2)).image f ⊆ Finset.range (10 * N ^ 2) := by
    intro n hn; rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩; exact hf_maps k hk
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < c)
  calc (1 : ℝ) / (400000 * (c : ℝ))
      = ((N ^ 2 : ℕ) : ℝ) * ((1 : ℝ) / (400000 * (c : ℝ) ^ 3)) := by
        push_cast; rw [hc_eq]; field_simp
    _ = ∑ _k ∈ Finset.range (N ^ 2), (1 : ℝ) / (400000 * (c : ℝ) ^ 3) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range (N ^ 2), p3 (f k) (a, b, c) := by
        apply Finset.sum_le_sum; intro k hk
        have hk_lt : k < N ^ 2 := Finset.mem_range.mp hk
        have hr_le : r ≤ 1 := by dsimp only [r]; split_ifs <;> omega
        have hpar : (((f k : ℕ) : ℤ) + a + b + c) % 2 = 0 := by
          have hN_eq : (N : ℤ) = c := Int.toNat_of_nonneg (by omega)
          dsimp only [f, r]; split_ifs <;> omega
        exact p3_diffusive_lower a b c (f k) hc ha hb (by dsimp only [f, N]; omega)
          (by dsimp only [f, N]; nlinarith) hpar
    _ = ∑ n ∈ (Finset.range (N ^ 2)).image f, p3 n (a, b, c) := by
        rw [Finset.sum_image (fun a ha b hb h => hf_inj ha hb h)]
    _ ≤ ∑ n ∈ Finset.range (10 * N ^ 2), p3 n (a, b, c) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => p3_nonneg n _)

/-- Pointwise upper bound on `p3 n (a, b, c)` for `n ≥ 1`. -/
lemma p3_upper (n : ℕ) (hn : 1 ≤ n) (a b c : ℤ) :
    p3 n (a, b, c) ≤
      (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) +
      6 * Real.exp (-(n : ℝ) / 200) := by
  rw [p3_eq_sum_tri]
  let good (m1 m2 m3 : ℕ) : Prop :=
    n ≤ 4 * m1 ∧ 2 * m1 ≤ n ∧ n ≤ 4 * m2 ∧ 2 * m2 ≤ n ∧ n ≤ 4 * m3 ∧ 2 * m3 ≤ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpt : ∀ m1 m2 m3,
      tri n m1 m2 m3 * (q1 m1 a * q1 m2 b * q1 m3 c) ≤
      tri n m1 m2 m3 * ((64 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
        Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) +
      (if ¬ good m1 m2 m3 then tri n m1 m2 m3 else 0) := by
    intro m1 m2 m3
    have ht := tri_nonneg n m1 m2 m3
    by_cases hg : good m1 m2 m3
    · rw [if_neg (not_not.mpr hg), add_zero]
      apply mul_le_mul_of_nonneg_left _ ht
      rcases hg with ⟨hm1_lo, hm1_hi, hm2_lo, hm2_hi, hm3_lo, hm3_hi⟩
      have hm1_pos : 1 ≤ m1 := by omega
      have hm2_pos : 1 ≤ m2 := by omega
      have hm3_pos : 1 ≤ m3 := by omega
      have hq1 := q1_le m1 hm1_pos a
      have hq2 := q1_le m2 hm2_pos b
      have hq3 := q1_le m3 hm3_pos c
      have he1 : Real.exp (-(a : ℝ) ^ 2 / (16 * (m1 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have he2 : Real.exp (-(b : ℝ) ^ 2 / (16 * (m2 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      have hs1 : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (m1 : ℝ) := by
        have hm1R : (n : ℝ) ≤ 4 * (m1 : ℝ) := by exact_mod_cast hm1_lo
        have hdiv : (n : ℝ) / 4 ≤ (m1 : ℝ) := by linarith
        calc Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
              rw [Real.sqrt_div hn_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (m1 : ℝ) := Real.sqrt_le_sqrt hdiv
      have hs2 : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (m2 : ℝ) := by
        have hm2R : (n : ℝ) ≤ 4 * (m2 : ℝ) := by exact_mod_cast hm2_lo
        have hdiv : (n : ℝ) / 4 ≤ (m2 : ℝ) := by linarith
        calc Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
              rw [Real.sqrt_div hn_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (m2 : ℝ) := Real.sqrt_le_sqrt hdiv
      have hs3 : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt (m3 : ℝ) := by
        have hm3R : (n : ℝ) ≤ 4 * (m3 : ℝ) := by exact_mod_cast hm3_lo
        have hdiv : (n : ℝ) / 4 ≤ (m3 : ℝ) := by linarith
        calc Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
              rw [Real.sqrt_div hn_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (m3 : ℝ) := Real.sqrt_le_sqrt hdiv
      have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hb1 : q1 m1 a ≤ 4 / Real.sqrt (n : ℝ) := by
        have h1 : q1 m1 a ≤ 2 / Real.sqrt (m1 : ℝ) := by
          calc q1 m1 a ≤ (2 / Real.sqrt (m1 : ℝ)) * 1 :=
                le_trans hq1 (mul_le_mul_of_nonneg_left he1 (by positivity))
            _ = 2 / Real.sqrt (m1 : ℝ) := mul_one _
        have h2 : 2 / Real.sqrt (m1 : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_n_pos]; linarith
        exact le_trans h1 h2
      have hb2 : q1 m2 b ≤ 4 / Real.sqrt (n : ℝ) := by
        have h1 : q1 m2 b ≤ 2 / Real.sqrt (m2 : ℝ) := by
          calc q1 m2 b ≤ (2 / Real.sqrt (m2 : ℝ)) * 1 :=
                le_trans hq2 (mul_le_mul_of_nonneg_left he2 (by positivity))
            _ = 2 / Real.sqrt (m2 : ℝ) := mul_one _
        have h2 : 2 / Real.sqrt (m2 : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_n_pos]; linarith
        exact le_trans h1 h2
      have he3 : Real.exp (-(c : ℝ) ^ 2 / (16 * (m3 : ℝ))) ≤
          Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hm3_hiR : 2 * (m3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm3_hi
        have hm3_le_n : (m3 : ℝ) ≤ (n : ℝ) := by linarith
        have h1 : (c : ℝ) ^ 2 / (16 * (n : ℝ)) ≤ (c : ℝ) ^ 2 / (16 * (m3 : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        rw [neg_div, neg_div]; linarith
      have hb3 : q1 m3 c ≤ (4 / Real.sqrt (n : ℝ)) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) := by
        have h2 : 2 / Real.sqrt (m3 : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_n_pos]; linarith
        exact le_trans hq3 (mul_le_mul h2 he3 (Real.exp_pos _).le (by positivity))
      have hprod : q1 m1 a * q1 m2 b * q1 m3 c ≤
          (4 / Real.sqrt (n : ℝ)) * (4 / Real.sqrt (n : ℝ)) *
            ((4 / Real.sqrt (n : ℝ)) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) :=
        mul_le_mul (mul_le_mul hb1 hb2 (q1_nonneg m2 b) (by positivity)) hb3
          (q1_nonneg m3 c) (by positivity)
      have heq : (4 / Real.sqrt (n : ℝ)) * (4 / Real.sqrt (n : ℝ)) *
            ((4 / Real.sqrt (n : ℝ)) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) =
          (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) := by
        have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp
        rw [hsq]; ring
      linarith
    · rw [if_pos hg]
      have hq_le1 : q1 m1 a * q1 m2 b * q1 m3 c ≤ 1 := by
        have h1 := q1_le_one m1 a
        have h2 := q1_le_one m2 b
        have h3 := q1_le_one m3 c
        have h12 : q1 m1 a * q1 m2 b ≤ 1 := by
          nlinarith [q1_nonneg m1 a, q1_nonneg m2 b]
        nlinarith [q1_nonneg m1 a, q1_nonneg m2 b, q1_nonneg m3 c]
      have hnonneg : 0 ≤ tri n m1 m2 m3 * ((64 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
          Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) :=
        mul_nonneg ht (by positivity)
      nlinarith
  have htot : ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
      tri n m1 m2 m3 = 1 := by
    have h := trinomial_pow n 1 1 1
    simp only [one_pow, mul_one] at h
    norm_num at h
    exact h
  calc ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3 * (q1 m1 a * q1 m2 b * q1 m3 c)
      ≤ ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (tri n m1 m2 m3 * ((64 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
            Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) +
          (if ¬ good m1 m2 m3 then tri n m1 m2 m3 else 0)) := by
        apply Finset.sum_le_sum; intro m1 _
        apply Finset.sum_le_sum; intro m2 _
        apply Finset.sum_le_sum; intro m3 _
        exact hpt m1 m2 m3
    _ = (∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          tri n m1 m2 m3) * ((64 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
            Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) +
        ∑ m1 ∈ Finset.range (n + 1), ∑ m2 ∈ Finset.range (n + 1), ∑ m3 ∈ Finset.range (n + 1),
          (if ¬ good m1 m2 m3 then tri n m1 m2 m3 else 0) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) +
        6 * Real.exp (-(n : ℝ) / 200) := by
        rw [htot, one_mul]
        linarith [tri_bad_tail_le n]

/-- Telescoping bound: `∑_{n=K}^{T} 1 / (n √n) ≤ 2 / √(K - 1)` for `K ≥ 2`. -/
lemma sum_inv_mul_sqrt_le (K T : ℕ) (hK : 2 ≤ K) :
    ∑ n ∈ Finset.Icc K T, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      2 / Real.sqrt ((K : ℝ) - 1) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
        2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hs1 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hs2 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hnm1_pos
    have hdiff : 2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ) =
        2 * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) /
          (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ)) := by field_simp
    have hconj : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
      have h1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have h2 : Real.sqrt ((n : ℝ) - 1) ^ 2 = (n : ℝ) - 1 := Real.sq_sqrt hnm1_pos.le
      nlinarith
    have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      linarith [Real.sqrt_le_sqrt (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))]
    have hsub_ge : 1 / (2 * Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_le_sqrt (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))]
    have hden_le : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ 2 * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      have := mul_le_mul_of_nonneg_left hsub_ge (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (n : ℝ))
      rwa [mul_one_div_cancel (by positivity)] at this
    nlinarith
  have htel : ∀ M : ℕ, K ≤ M →
      ∑ n ∈ Finset.Icc K M, (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ)) =
        2 / Real.sqrt ((K : ℝ) - 1) - 2 / Real.sqrt (M : ℝ) := by
    intro M hKM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases hle : K ≤ M
      · have hIcc : Finset.Icc K (M + 1) = insert (M + 1) (Finset.Icc K M) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hle]
        push_cast; ring
      · have hKM_eq : K = M + 1 := by omega
        subst hKM_eq; simp
  by_cases hKT : K ≤ T
  · calc ∑ n ∈ Finset.Icc K T, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc K T, (2 / Real.sqrt ((n : ℝ) - 1) - 2 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum (fun n hn => hstep n (le_trans hK (Finset.mem_Icc.mp hn).1))
      _ = 2 / Real.sqrt ((K : ℝ) - 1) - 2 / Real.sqrt (T : ℝ) := htel T hKT
      _ ≤ 2 / Real.sqrt ((K : ℝ) - 1) := by
          have : (0 : ℝ) ≤ 2 / Real.sqrt (T : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc K T = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Geometric sum bound for `exp(-n / 200)` starting at `k`. -/
lemma sum_exp_tail_le (k T : ℕ) :
    ∑ n ∈ Finset.Icc k T, Real.exp (-(n : ℝ) / 200) ≤ 300 * Real.exp (-(k : ℝ) / 200) := by
  let r : ℝ := Real.exp (-(1 : ℝ) / 200)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1mr : (1 : ℝ) / 300 ≤ 1 - r := by
    have h1 : 1 + (1 : ℝ) / 200 ≤ Real.exp ((1 : ℝ) / 200) := by
      linarith [Real.add_one_le_exp ((1 : ℝ) / 200)]
    have h2 : r ≤ (1 + (1 : ℝ) / 200)⁻¹ := by
      dsimp only [r]; rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (by norm_num) h1
    norm_num at h2
    linarith
  by_cases hkT : k ≤ T
  · have hbij : Finset.Icc k T = (Finset.range (T - k + 1)).image (k + ·) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨n - k, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
    have hterm : ∀ j ∈ Finset.range (T - k + 1),
        Real.exp (-((k + j : ℕ) : ℝ) / 200) = Real.exp (-(k : ℝ) / 200) * r ^ j := by
      intro j _
      dsimp only [r]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
    have hgeom : (r ^ (T - k + 1) - 1) / (r - 1) ≤ 300 := by
      have heq : (r ^ (T - k + 1) - 1) / (r - 1) = (1 - r ^ (T - k + 1)) / (1 - r) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [heq, div_le_iff₀ (by linarith)]
      have h0 : 0 ≤ r ^ (T - k + 1) := pow_nonneg hr_pos.le _
      nlinarith
    calc Real.exp (-(k : ℝ) / 200) * ((r ^ (T - k + 1) - 1) / (r - 1))
        ≤ Real.exp (-(k : ℝ) / 200) * 300 :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = 300 * Real.exp (-(k : ℝ) / 200) := mul_comm _ _
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- 3D Green's function upper bound: `∑_{n < T} p3 n (a, b, c) ≤ 10^6 / (|c| + 1)`. -/
theorem green_upper (a b c : ℤ) (T : ℕ) :
    ∑ n ∈ Finset.range T, p3 n (a, b, c) ≤ 1000000 / ((|c| : ℝ) + 1) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [abs_zero, Int.cast_zero, zero_add, div_one]
    have hsplit : ∑ n ∈ Finset.range T, p3 n (a, b, 0) ≤
        p3 0 (a, b, 0) + p3 1 (a, b, 0) + ∑ n ∈ Finset.Icc 2 T, p3 n (a, b, 0) := by
      have hsub : Finset.range T ⊆ {0, 1} ∪ Finset.Icc 2 T := by
        intro n hn; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc] at hn ⊢; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 T) := by
        rw [Finset.disjoint_left]; intro n hn1 hn2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hn1 hn2; omega
      calc ∑ n ∈ Finset.range T, p3 n (a, b, 0)
          ≤ ∑ n ∈ ({0, 1} ∪ Finset.Icc 2 T), p3 n (a, b, 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => p3_nonneg n _)
        _ = p3 0 (a, b, 0) + p3 1 (a, b, 0) + ∑ n ∈ Finset.Icc 2 T, p3 n (a, b, 0) := by
            rw [Finset.sum_union hdisj, Finset.sum_pair (by omega)]
    have hp0 : p3 0 (a, b, 0) ≤ 1 := by simp only [p3]; split_ifs <;> norm_num
    have hp1 : p3 1 (a, b, 0) ≤ 1 := by
      rw [p3_succ_expand]
      have hle : ∀ x y z, p3 0 (x, y, z) ≤ 1 := fun x y z => by simp only [p3]; split_ifs <;> norm_num
      have h1 := hle (a - 1) b 0
      have h2 := hle (a + 1) b 0
      have h3 := hle a (b - 1) 0
      have h4 := hle a (b + 1) 0
      have h5 := hle a b (0 - 1)
      have h6 := hle a b (0 + 1)
      have hsum6 : p3 0 (a - 1, b, 0) + p3 0 (a + 1, b, 0) + p3 0 (a, b - 1, 0) +
          p3 0 (a, b + 1, 0) + p3 0 (a, b, 0 - 1) + p3 0 (a, b, 0 + 1) ≤ 6 := by linarith
      calc (1 / 6 : ℝ) * (p3 0 (a - 1, b, 0) + p3 0 (a + 1, b, 0) + p3 0 (a, b - 1, 0) +
              p3 0 (a, b + 1, 0) + p3 0 (a, b, 0 - 1) + p3 0 (a, b, 0 + 1))
          ≤ (1 / 6 : ℝ) * 6 := mul_le_mul_of_nonneg_left hsum6 (by norm_num)
        _ = 1 := by norm_num
    have hrest : ∑ n ∈ Finset.Icc 2 T, p3 n (a, b, 0) ≤ 64 * 2 + 6 * 300 := by
      calc ∑ n ∈ Finset.Icc 2 T, p3 n (a, b, 0)
          ≤ ∑ n ∈ Finset.Icc 2 T, (64 / ((n : ℝ) * Real.sqrt (n : ℝ)) +
              6 * Real.exp (-(n : ℝ) / 200)) := by
            apply Finset.sum_le_sum; intro n hn
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have h := p3_upper n (by omega) a b 0
            simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              neg_zero, zero_div, Real.exp_zero, mul_one] at h
            exact h
        _ = 64 * ∑ n ∈ Finset.Icc 2 T, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) +
            6 * ∑ n ∈ Finset.Icc 2 T, Real.exp (-(n : ℝ) / 200) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro n _; ring
        _ ≤ 64 * (2 / Real.sqrt ((2 : ℝ) - 1)) + 6 * (300 * Real.exp (-(2 : ℝ) / 200)) := by
            have h1 := sum_inv_mul_sqrt_le 2 T (le_refl 2)
            have h2 := sum_exp_tail_le 2 T
            push_cast at h1 h2
            linarith
        _ ≤ 64 * 2 + 6 * 300 := by
            have hs : Real.sqrt ((2 : ℝ) - 1) = 1 := by norm_num
            have he : Real.exp (-(2 : ℝ) / 200) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
            rw [hs]; linarith
    linarith
  · -- c ≠ 0: let k = |c|.toNat ≥ 1
    let k := (|c|).toNat
    have hca : 1 ≤ |c| := Int.one_le_abs hc0
    have hk1 : 1 ≤ k := by omega
    have hk_eq : (k : ℝ) = (|c| : ℝ) := by
      have : (k : ℤ) = |c| := Int.toNat_of_nonneg (abs_nonneg c)
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hc_sq : (c : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
      rw [hk_eq]; exact (sq_abs (c : ℝ)).symm
    have hred : ∑ n ∈ Finset.range T, p3 n (a, b, c) ≤ ∑ n ∈ Finset.Icc k T, p3 n (a, b, c) := by
      have h1 : ∑ n ∈ Finset.range T, p3 n (a, b, c) =
          ∑ n ∈ (Finset.range T).filter (fun n => k ≤ n), p3 n (a, b, c) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hnot
        have hlt : n < k := by
          rw [Finset.mem_filter] at hnot
          push Not at hnot
          exact hnot hn
        have hk_int : (k : ℤ) = |c| := Int.toNat_of_nonneg (abs_nonneg c)
        have hlt_z : (n : ℤ) < |c| := by rw [← hk_int]; exact_mod_cast hlt
        exact p3_eq_zero_of_lt_abs_z n a b c hlt_z
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => p3_nonneg n _)
      intro n hn; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    -- Bound each term by p3_upper, split Icc k T into [k, k^2] and [k^2 + 1, T]
    have hbad : ∑ n ∈ Finset.Icc k T, 6 * Real.exp (-(n : ℝ) / 200) ≤ 360000 / ((k : ℝ) + 1) := by
      rw [← Finset.mul_sum]
      have h1 := sum_exp_tail_le k T
      have hexp : Real.exp (-(k : ℝ) / 200) ≤ 200 / ((k : ℝ) + 1) := by
        rw [neg_div, Real.exp_neg, le_div_iff₀ (by positivity)]
        have hpos : 0 < Real.exp ((k : ℝ) / 200) := Real.exp_pos _
        rw [inv_mul_le_iff₀ hpos]
        have := Real.add_one_le_exp ((k : ℝ) / 200)
        linarith
      calc 6 * ∑ n ∈ Finset.Icc k T, Real.exp (-(n : ℝ) / 200)
          ≤ 6 * (300 * Real.exp (-(k : ℝ) / 200)) := by linarith
        _ ≤ 6 * (300 * (200 / ((k : ℝ) + 1))) := by linarith
        _ = 360000 / ((k : ℝ) + 1) := by ring
    have hgood : ∑ n ∈ Finset.Icc k T,
          (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) ≤
        600000 / ((k : ℝ) + 1) := by
      -- Split Icc k T into sub1 = Icc k (k^2) and sub2 = Icc (k^2 + 1) T
      have hsub : Finset.Icc k T ⊆ Finset.Icc k (k ^ 2) ∪ Finset.Icc (k ^ 2 + 1) T := by
        intro n hn; simp only [Finset.mem_Icc, Finset.mem_union] at hn ⊢; omega
      have hdisj : Disjoint (Finset.Icc k (k ^ 2)) (Finset.Icc (k ^ 2 + 1) T) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      have hpart1 : ∑ n ∈ Finset.Icc k (k ^ 2),
            (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) ≤
          65536 / (k : ℝ) := by
        have hterm : ∀ n ∈ Finset.Icc k (k ^ 2),
            (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) ≤
              65536 / ((k : ℝ) ^ 3) := by
          intro n hn
          have hn1 : 1 ≤ n := le_trans hk1 (Finset.mem_Icc.mp hn).1
          have hn_le : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (Finset.mem_Icc.mp hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          -- Use exp(-u) ≤ 2 / u^2 for u = k^2 / (16 * n) > 0!
          -- Wait: exp(u) ≥ u^2 / 2 comes from exp(u/2) ≥ 1 + u/2 ≥ u/2, squaring gives exp(u) ≥ u^2/4!
          -- So exp(-u) ≤ 4 / u^2 = 4 * 256 * n^2 / k^4 = 1024 * n^2 / k^4!
          have hu_pos : 0 < (k : ℝ) ^ 2 / (16 * (n : ℝ)) := by positivity
          have hexp_u : ((k : ℝ) ^ 2 / (32 * (n : ℝ))) ^ 2 ≤ Real.exp ((k : ℝ) ^ 2 / (16 * (n : ℝ))) := by
            have hhalf : (k : ℝ) ^ 2 / (32 * (n : ℝ)) ≤ Real.exp ((k : ℝ) ^ 2 / (32 * (n : ℝ))) := by
              linarith [Real.add_one_le_exp ((k : ℝ) ^ 2 / (32 * (n : ℝ)))]
            have hsq : (Real.exp ((k : ℝ) ^ 2 / (32 * (n : ℝ)))) ^ 2 =
                Real.exp ((k : ℝ) ^ 2 / (16 * (n : ℝ))) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [← hsq]
            exact pow_le_pow_left₀ (by positivity) hhalf 2
          have hexp_neg : Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) ≤
              1024 * (n : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
            rw [hc_sq, neg_div, Real.exp_neg]
            have hinv := inv_anti₀ (by positivity) hexp_u
            refine le_trans hinv ?_
            have hden_eq : (((k : ℝ) ^ 2 / (32 * (n : ℝ))) ^ 2)⁻¹ =
                1024 * (n : ℝ) ^ 2 / (k : ℝ) ^ 4 := by field_simp; ring
            linarith
          have hsqrt_le : Real.sqrt (n : ℝ) ≤ (k : ℝ) := by
            calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hn_le
              _ = (k : ℝ) := Real.sqrt_sq hk_pos.le
          calc (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))
              ≤ (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * (1024 * (n : ℝ) ^ 2 / (k : ℝ) ^ 4) :=
                mul_le_mul_of_nonneg_left hexp_neg (by positivity)
            _ = 65536 * Real.sqrt (n : ℝ) / (k : ℝ) ^ 4 := by
                have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
                have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
                field_simp
                rw [hsq]; ring
            _ ≤ 65536 * (k : ℝ) / (k : ℝ) ^ 4 :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = 65536 / (k : ℝ) ^ 3 := by field_simp
        calc ∑ n ∈ Finset.Icc k (k ^ 2),
                (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))
            ≤ ∑ _n ∈ Finset.Icc k (k ^ 2), 65536 / (k : ℝ) ^ 3 := Finset.sum_le_sum hterm
          _ = ((Finset.Icc k (k ^ 2)).card : ℝ) * (65536 / (k : ℝ) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k ^ 2 : ℕ) : ℝ) * (65536 / (k : ℝ) ^ 3) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have : (Finset.Icc k (k ^ 2)).card ≤ k ^ 2 := by
                rw [Nat.card_Icc]; omega
              exact_mod_cast this
          _ = 65536 / (k : ℝ) := by push_cast; field_simp
      have hpart2 : ∑ n ∈ Finset.Icc (k ^ 2 + 1) T,
            (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) ≤
          128 / (k : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.Icc (k ^ 2 + 1) T, 64 * ((1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
              apply Finset.sum_le_sum; intro n _
              have he1 : Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
              have h1 := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ 64 / ((n : ℝ) * Real.sqrt (n : ℝ)))
              linarith [show 64 / ((n : ℝ) * Real.sqrt (n : ℝ)) * 1 =
                64 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) by ring]
          _ = 64 * ∑ n ∈ Finset.Icc (k ^ 2 + 1) T, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 64 * (2 / Real.sqrt (((k ^ 2 + 1 : ℕ) : ℝ) - 1)) := by
              have hge2 : 2 ≤ k ^ 2 + 1 := by nlinarith
              exact mul_le_mul_of_nonneg_left (sum_inv_mul_sqrt_le (k ^ 2 + 1) T hge2) (by norm_num)
          _ = 128 / (k : ℝ) := by
              push_cast
              rw [add_sub_cancel_right, Real.sqrt_sq hk_pos.le]; ring
      have hsum_k : 65536 / (k : ℝ) + 128 / (k : ℝ) ≤ 600000 / ((k : ℝ) + 1) := by
        rw [show 65536 / (k : ℝ) + 128 / (k : ℝ) = 65664 / (k : ℝ) by ring,
            div_le_div_iff₀ hk_pos (by positivity)]
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      calc ∑ n ∈ Finset.Icc k T,
              (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))
          ≤ ∑ n ∈ Finset.Icc k (k ^ 2) ∪ Finset.Icc (k ^ 2 + 1) T,
              (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ n ∈ Finset.Icc k (k ^ 2),
              (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) +
            (∑ n ∈ Finset.Icc (k ^ 2 + 1) T,
              (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) :=
            Finset.sum_union hdisj
        _ ≤ 600000 / ((k : ℝ) + 1) := by linarith
    have htotal : ∑ n ∈ Finset.Icc k T, p3 n (a, b, c) ≤
        (∑ n ∈ Finset.Icc k T,
          (64 / ((n : ℝ) * Real.sqrt (n : ℝ))) * Real.exp (-(c : ℝ) ^ 2 / (16 * (n : ℝ)))) +
        ∑ n ∈ Finset.Icc k T, 6 * Real.exp (-(n : ℝ) / 200) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro n hn
      exact p3_upper n (le_trans hk1 (Finset.mem_Icc.mp hn).1) a b c
    rw [← hk_eq]
    have h1000 : 600000 / ((k : ℝ) + 1) + 360000 / ((k : ℝ) + 1) ≤ 1000000 / ((k : ℝ) + 1) := by
      rw [show 600000 / ((k : ℝ) + 1) + 360000 / ((k : ℝ) + 1) = 960000 / ((k : ℝ) + 1) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith


-- ============================================================================
-- Part 3: Finite Counting, Paley-Zygmund, 0-1 Boost, and Measure Bridge
-- ============================================================================

/-- The finite type of the 6 nearest-neighbor steps. -/
abbrev Step := {v : ℤ × ℤ × ℤ // v ∈ stepSet}

lemma card_step : Fintype.card Step = 6 := by
  rw [Fintype.card_coe]
  decide

lemma card_walk_univ (r : ℕ) : (Finset.univ : Finset (Fin r → Step)).card = 6 ^ r := by
  rw [Finset.card_univ, Fintype.card_fun, card_step, Fintype.card_fin]

/-- Position after `n` steps of a finite walk `w : Fin T → Step`. -/
def walkPos {T : ℕ} (w : Fin T → Step) (n : ℕ) : ℤ × ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val < n), (w i).val

lemma walkPos_zero {T : ℕ} (w : Fin T → Step) : walkPos w 0 = (0, 0, 0) := by
  simp [walkPos]; rfl

/-- Splitting a walk of length `K1 + K2` into its prefix of length `K1` and suffix of length `K2`. -/
def walkSplitEquiv (K1 K2 : ℕ) :
    (Fin (K1 + K2) → Step) ≃ (Fin K1 → Step) × (Fin K2 → Step) where
  toFun w := (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨K1 + j.val, by omega⟩)
  invFun p i := if h : i.val < K1 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - K1, by omega⟩
  left_inv w := by
    funext i
    by_cases h : i.val < K1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv p := by
    ext i <;> simp

lemma walkPos_split_left {K1 K2 : ℕ} (w : Fin (K1 + K2) → Step) (n : ℕ) (hn : n ≤ K1) :
    walkPos w n = walkPos (walkSplitEquiv K1 K2 w).1 n := by
  unfold walkPos
  refine Finset.sum_bij (fun i _ => ⟨i.val, by
      have hi := (Finset.mem_filter.mp ‹_›).2; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ heq
    have hv : i1.val = i2.val := congrArg (Fin.val (n := K1)) heq
    exact Fin.ext hv
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
    simp [hj]
  · intro i _; rfl

lemma walkPos_split_add {K1 K2 : ℕ} (w : Fin (K1 + K2) → Step) (m : ℕ) :
    walkPos w (K1 + m) = walkPos (walkSplitEquiv K1 K2 w).1 K1 +
      walkPos (walkSplitEquiv K1 K2 w).2 m := by
  unfold walkPos
  have hpart : Finset.univ.filter (fun i : Fin (K1 + K2) => i.val < K1 + m) =
      Finset.univ.filter (fun i : Fin (K1 + K2) => i.val < K1) ∪
      Finset.univ.filter (fun i : Fin (K1 + K2) => K1 ≤ i.val ∧ i.val < K1 + m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (K1 + K2) => i.val < K1))
      (Finset.univ.filter (fun i : Fin (K1 + K2) => K1 ≤ i.val ∧ i.val < K1 + m)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · exact walkPos_split_left w K1 (le_refl K1)
  · refine Finset.sum_bij (fun i hi => ⟨i.val - K1, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 heq
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      have hv : i1.val - K1 = i2.val - K1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨K1 + j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      dsimp [walkSplitEquiv]
      congr 2; ext; dsimp; omega

/-- Counting product lemma via `walkSplitEquiv`. -/
lemma card_walk_split (K1 K2 : ℕ) (P1 : (Fin K1 → Step) → Prop) (P2 : (Fin K2 → Step) → Prop)
    [DecidablePred P1] [DecidablePred P2] :
    ((Finset.univ : Finset (Fin (K1 + K2) → Step)).filter
        (fun w => P1 (walkSplitEquiv K1 K2 w).1 ∧ P2 (walkSplitEquiv K1 K2 w).2)).card =
      ((Finset.univ : Finset (Fin K1 → Step)).filter P1).card *
      ((Finset.univ : Finset (Fin K2 → Step)).filter P2).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun w _ => walkSplitEquiv K1 K2 w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp [Finset.mem_product, hw]
  · intro w1 _ w2 _ heq; exact (walkSplitEquiv K1 K2).injective heq
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(walkSplitEquiv K1 K2).symm p, ?_, (walkSplitEquiv K1 K2).apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
    exact hp

/-- Exact count of `n`-step walks ending at `v` equals `6^n * p3 n v`. -/
lemma card_walkPos_exact (n : ℕ) :
    ∀ v : ℤ × ℤ × ℤ,
      (((Finset.univ : Finset (Fin n → Step)).filter (fun w => walkPos w n = v)).card : ℝ) /
        (6 : ℝ) ^ n = p3 n v := by
  induction n with
  | zero =>
    intro v
    have hcard : ((Finset.univ : Finset (Fin 0 → Step)).filter (fun w => walkPos w 0 = v)).card =
        if v = (0, 0, 0) then 1 else 0 := by
      simp only [walkPos_zero]
      by_cases hv : v = (0, 0, 0)
      · subst hv; simp
      · have hne : (0, 0, 0) ≠ v := Ne.symm hv
        simp [hv, hne]
    rw [hcard, pow_zero, div_one]; simp only [p3]; split_ifs <;> simp
  | succ n ih =>
    intro v
    have hbij : ((Finset.univ : Finset (Fin (n + 1) → Step)).filter (fun w => walkPos w (n + 1) = v)).card =
        ∑ s ∈ stepSet, ((Finset.univ : Finset (Fin n → Step)).filter
          (fun w1 => walkPos w1 n = (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2))).card := by
      have hpart : ((Finset.univ : Finset (Fin (n + 1) → Step)).filter (fun w => walkPos w (n + 1) = v)) =
          stepSet.biUnion (fun s =>
            (Finset.univ : Finset (Fin (n + 1) → Step)).filter
              (fun w => walkPos w (n + 1) = v ∧ (w ⟨n, by omega⟩).val = s)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact ⟨fun hw => ⟨(w ⟨n, by omega⟩).val, (w ⟨n, by omega⟩).property, hw, rfl⟩,
               fun ⟨_, _, hw, _⟩ => hw⟩
      have hdisj : Set.PairwiseDisjoint (stepSet : Set (ℤ × ℤ × ℤ))
          (fun s => (Finset.univ : Finset (Fin (n + 1) → Step)).filter
            (fun w => walkPos w (n + 1) = v ∧ (w ⟨n, by omega⟩).val = s)) := by
        intro s1 _ s2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [hpart, Finset.card_biUnion hdisj]
      apply Finset.sum_congr rfl; intro s hs
      have hcond : ∀ w : Fin (n + 1) → Step,
          (walkPos w (n + 1) = v ∧ (w ⟨n, by omega⟩).val = s) ↔
          (walkPos (walkSplitEquiv n 1 w).1 n = (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2) ∧
           (walkSplitEquiv n 1 w).2 0 = ⟨s, hs⟩) := by
        intro w
        have hsp := walkPos_split_add (K1 := n) (K2 := 1) w 1
        have hpos1 : walkPos (walkSplitEquiv n 1 w).2 1 = ((walkSplitEquiv n 1 w).2 0).val := by
          unfold walkPos
          have hfilt : (Finset.univ.filter (fun i : Fin 1 => i.val < 1)) = {0} := by
            ext i; fin_cases i; simp
          rw [hfilt, Finset.sum_singleton]
        rw [hpos1] at hsp
        have hlast : (walkSplitEquiv n 1 w).2 0 = w ⟨n, by omega⟩ := rfl
        constructor
        · rintro ⟨hw, hws⟩
          refine ⟨?_, Subtype.ext (by rw [hlast]; exact hws)⟩
          rw [hsp, hlast, hws] at hw
          have h1 := congrArg Prod.fst hw
          have h2 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) hw
          have h3 := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) hw
          simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> omega
        · rintro ⟨hp, h2⟩
          have hws : (w ⟨n, by omega⟩).val = s := by
            rw [← hlast, h2]
          refine ⟨?_, hws⟩
          rw [hsp, hlast, hws, hp]
          exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
      have hfilt_eq : (Finset.univ : Finset (Fin (n + 1) → Step)).filter
            (fun w => walkPos w (n + 1) = v ∧ (w ⟨n, by omega⟩).val = s) =
          (Finset.univ : Finset (Fin (n + 1) → Step)).filter
            (fun w => walkPos (walkSplitEquiv n 1 w).1 n = (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2) ∧
              (walkSplitEquiv n 1 w).2 0 = ⟨s, hs⟩) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hcond w
      rw [hfilt_eq, card_walk_split n 1
          (P1 := fun w1 => walkPos w1 n = (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2))
          (P2 := fun w2 => w2 0 = ⟨s, hs⟩)]
      have hcard1 : ((Finset.univ : Finset (Fin 1 → Step)).filter (fun w2 => w2 0 = ⟨s, hs⟩)).card = 1 := by
        have heq : (Finset.univ : Finset (Fin 1 → Step)).filter (fun w2 => w2 0 = ⟨s, hs⟩) =
            {fun _ => ⟨s, hs⟩} := by
          ext w2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; funext i; fin_cases i; exact h
          · intro h; rw [h]
        rw [heq, Finset.card_singleton]
      rw [hcard1, mul_one]
    rw [hbij, Nat.cast_sum, pow_succ, ← div_div, Finset.sum_div]
    simp only [p3]
    have hsum : ∑ s ∈ stepSet,
          (((Finset.univ : Finset (Fin n → Step)).filter
            (fun w1 => walkPos w1 n = (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2))).card : ℝ) /
          (6 : ℝ) ^ n =
        ∑ s ∈ stepSet, p3 n (v.1 - s.1, v.2.1 - s.2.1, v.2.2 - s.2.2) := by
      apply Finset.sum_congr rfl; intro s _; exact ih _
    rw [hsum]; ring

/-- Marginals of `walkPos w n` inside a walk of length `T ≥ n`. -/
lemma card_walkPos_eq_p3 {T n : ℕ} (hn : n ≤ T) (v : ℤ × ℤ × ℤ) :
    (((Finset.univ : Finset (Fin T → Step)).filter (fun w => walkPos w n = v)).card : ℝ) /
      (6 : ℝ) ^ T = p3 n v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hfilt : (Finset.univ : Finset (Fin (n + r) → Step)).filter (fun w => walkPos w n = v) =
      (Finset.univ : Finset (Fin (n + r) → Step)).filter
        (fun w => walkPos (walkSplitEquiv n r w).1 n = v ∧ True) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    rw [walkPos_split_left w n (le_refl n)]
  rw [hfilt, card_walk_split n r (P1 := fun w1 => walkPos w1 n = v) (P2 := fun _ => True)]
  have htr : ((Finset.univ : Finset (Fin r → Step)).filter (fun _ => True)).card = 6 ^ r := by
    rw [Finset.filter_true, card_walk_univ]
  rw [htr]
  push_cast
  rw [pow_add]
  have h6r : (6 : ℝ) ^ r ≠ 0 := by positivity
  rw [mul_div_mul_right _ _ h6r]
  exact card_walkPos_exact n v

/-- Two-time joint probability for `n1 ≤ n2 ≤ T`. -/
lemma card_walkPos_pair_eq_p3 {T n1 n2 : ℕ} (h12 : n1 ≤ n2) (h2T : n2 ≤ T)
    (v1 v2 : ℤ × ℤ × ℤ) :
    (((Finset.univ : Finset (Fin T → Step)).filter
        (fun w => walkPos w n1 = v1 ∧ walkPos w n2 = v2)).card : ℝ) / (6 : ℝ) ^ T =
      p3 n1 v1 * p3 (n2 - n1) (v2 - v1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h2T
  rw [Nat.add_sub_cancel_left]
  have hfilt1 : (Finset.univ : Finset (Fin (n1 + d + r) → Step)).filter
        (fun w => walkPos w n1 = v1 ∧ walkPos w (n1 + d) = v2) =
      (Finset.univ : Finset (Fin (n1 + d + r) → Step)).filter
        (fun w => (walkPos (walkSplitEquiv (n1 + d) r w).1 n1 = v1 ∧
                   walkPos (walkSplitEquiv (n1 + d) r w).1 (n1 + d) = v2) ∧ True) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    rw [walkPos_split_left w n1 (by omega), walkPos_split_left w (n1 + d) (le_refl _)]
  rw [hfilt1, card_walk_split (n1 + d) r
      (P1 := fun w1 => walkPos w1 n1 = v1 ∧ walkPos w1 (n1 + d) = v2) (P2 := fun _ => True)]
  have htr : ((Finset.univ : Finset (Fin r → Step)).filter (fun _ => True)).card = 6 ^ r := by
    rw [Finset.filter_true, card_walk_univ]
  rw [htr]
  have hfilt2 : (Finset.univ : Finset (Fin (n1 + d) → Step)).filter
        (fun w => walkPos w n1 = v1 ∧ walkPos w (n1 + d) = v2) =
      (Finset.univ : Finset (Fin (n1 + d) → Step)).filter
        (fun w => walkPos (walkSplitEquiv n1 d w).1 n1 = v1 ∧
                  walkPos (walkSplitEquiv n1 d w).2 d = v2 - v1) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [walkPos_split_left w n1 (le_refl n1), walkPos_split_add w d]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1] at h2; rw [← h2]; abel
    · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [h1, h2]; abel
  rw [hfilt2, card_walk_split n1 d
      (P1 := fun w1 => walkPos w1 n1 = v1) (P2 := fun w2 => walkPos w2 d = v2 - v1)]
  have h6r : (6 : ℝ) ^ r ≠ 0 := by positivity
  push_cast
  rw [pow_add, pow_add]
  have h1 := card_walkPos_exact n1 v1
  have h2 := card_walkPos_exact d (v2 - v1)
  rw [← h1, ← h2]
  field_simp

/-- Finite Cauchy-Schwarz / Paley-Zygmund inequality. -/
lemma finset_paley_zygmund {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (∑ x : α, f x) ^ 2 ≤
      ((Finset.univ.filter (fun x => 0 < f x)).card : ℝ) * ∑ x : α, (f x) ^ 2 := by
  let S := Finset.univ.filter (fun x => 0 < f x)
  have hsum_eq : ∑ x : α, f x = ∑ x ∈ S, f x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    linarith [hf x]
  have hsq_le : ∑ x ∈ S, (f x) ^ 2 ≤ ∑ x : α, (f x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hcs : (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
    have h0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hexp : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
        2 * (S.card : ℝ) * (∑ x ∈ S, (f x) ^ 2) - 2 * (∑ x ∈ S, f x) ^ 2 := by
      have h1 : ∀ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
          (S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := by
        intro x _
        have hsub : ∀ y ∈ S, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 :=
          fun y _ => by ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ x ∈ S, 2 * f x * ∑ y ∈ S, f y = 2 * (∑ x ∈ S, f x) ^ 2 := by
        rw [← Finset.sum_mul]
        have : ∑ x ∈ S, 2 * f x = 2 * ∑ x ∈ S, f x := (Finset.mul_sum _ _ _).symm
        rw [this]; ring
      rw [hmid]; ring
    linarith
  rw [hsum_eq]
  exact le_trans hcs (mul_le_mul_of_nonneg_left hsq_le (by positivity))

/-- Visit count of a walk `w` to primes in `P` starting from `s0`. -/
def visitCount {T : ℕ} (s0 : ℤ × ℤ × ℤ) (P : Finset ℕ) (w : Fin T → Step) : ℝ :=
  ∑ n ∈ Finset.range T, ∑ p ∈ P, if s0 + walkPos w n = (0, 0, (p : ℤ)) then (1 : ℝ) else 0

lemma visitCount_nonneg {T : ℕ} (s0 : ℤ × ℤ × ℤ) (P : Finset ℕ) (w : Fin T → Step) :
    0 ≤ visitCount s0 P w :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))

/-- First moment lower bound for `visitCount`. -/
lemma walk_visit_E1_ge (s0 : ℤ × ℤ × ℤ) (M0 X : ℕ)
    (hM0 : 2 * (|s0.1| + |s0.2.1| + |s0.2.2|).toNat + 200 ≤ M0) :
    let P_hi := (Finset.Icc M0 X).filter Nat.Prime
    let T := 40 * X ^ 2 + 1
    (∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ)) / 800000 ≤
      (∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T := by
  intro P_hi T
  have hE1 : (∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T =
      ∑ p ∈ P_hi, ∑ n ∈ Finset.range T, p3 n ((0, 0, (p : ℤ)) - s0) := by
    dsimp only [visitCount]
    rw [Finset.sum_comm]
    have hsw : ∑ n ∈ Finset.range T, ∑ w : Fin T → Step, ∑ p ∈ P_hi,
          (if s0 + walkPos w n = (0, 0, (p : ℤ)) then (1 : ℝ) else 0) =
        ∑ p ∈ P_hi, ∑ n ∈ Finset.range T,
          (((Finset.univ : Finset (Fin T → Step)).filter
            (fun w => walkPos w n = (0, 0, (p : ℤ)) - s0)).card : ℝ) := by
      have h1 : ∀ n ∈ Finset.range T,
          ∑ w : Fin T → Step, ∑ p ∈ P_hi,
            (if s0 + walkPos w n = (0, 0, (p : ℤ)) then (1 : ℝ) else 0) =
          ∑ p ∈ P_hi, (((Finset.univ : Finset (Fin T → Step)).filter
            (fun w => walkPos w n = (0, 0, (p : ℤ)) - s0)).card : ℝ) := by
        intro n _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.sum_boole]
        apply Finset.sum_congr rfl; intro w _
        have hiff : s0 + walkPos w n = (0, 0, (p : ℤ)) ↔ walkPos w n = (0, 0, (p : ℤ)) - s0 := by
          constructor
          · intro h; rw [← h]; abel
          · intro h; rw [h]; abel
        simp [hiff]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hsw, Finset.sum_div]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro n hn
    exact card_walkPos_eq_p3 (by have := Finset.mem_range.mp hn; omega) _
  rw [hE1]
  have hterm : ∀ p ∈ P_hi, (1 : ℝ) / (800000 * (p : ℝ)) ≤
      ∑ n ∈ Finset.range T, p3 n ((0, 0, (p : ℤ)) - s0) := by
    intro p hp
    have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    let B : ℕ := (|s0.1| + |s0.2.1| + |s0.2.2|).toNat
    have hB_eq : (B : ℤ) = |s0.1| + |s0.2.1| + |s0.2.2| := Int.toNat_of_nonneg (by positivity)
    have hM0' : 2 * B + 200 ≤ M0 := hM0
    have hc_ge : 100 ≤ (p : ℤ) - s0.2.2 := by
      have h1 : |s0.2.2| ≤ (B : ℤ) := by linarith [abs_nonneg s0.1, abs_nonneg s0.2.1]
      have h2 : s0.2.2 ≤ |s0.2.2| := le_abs_self _
      omega
    have ha_le : |-s0.1| ≤ (p : ℤ) - s0.2.2 := by
      rw [abs_neg]
      have h1 : |s0.1| + |s0.2.2| ≤ (B : ℤ) := by linarith [abs_nonneg s0.2.1]
      have h2 : s0.2.2 ≤ |s0.2.2| := le_abs_self _
      omega
    have hb_le : |-s0.2.1| ≤ (p : ℤ) - s0.2.2 := by
      rw [abs_neg]
      have h1 : |s0.2.1| + |s0.2.2| ≤ (B : ℤ) := by linarith [abs_nonneg s0.1]
      have h2 : s0.2.2 ≤ |s0.2.2| := le_abs_self _
      omega
    have hc_le_2p : ((p : ℤ) - s0.2.2) ≤ 2 * (p : ℤ) := by
      have h1 : -s0.2.2 ≤ |s0.2.2| := neg_le_abs _
      have h2 : |s0.2.2| ≤ (B : ℤ) := by linarith [abs_nonneg s0.1, abs_nonneg s0.2.1]
      omega
    have hT_ge : 10 * ((p : ℤ) - s0.2.2).toNat ^ 2 ≤ T := by
      have h1 : ((p : ℤ) - s0.2.2).toNat ≤ 2 * X := by omega
      have h2 : ((p : ℤ) - s0.2.2).toNat ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h1 2
      dsimp only [T]; nlinarith
    have hgl := green_lower (-s0.1) (-s0.2.1) ((p : ℤ) - s0.2.2) hc_ge ha_le hb_le
    have hvec : ((0, 0, (p : ℤ)) - s0 : ℤ × ℤ × ℤ) = (-s0.1, -s0.2.1, (p : ℤ) - s0.2.2) := by
      rcases s0 with ⟨x, y, z⟩; simp
    rw [hvec]
    have hsub_sum : ∑ n ∈ Finset.range (10 * ((p : ℤ) - s0.2.2).toNat ^ 2),
          p3 n (-s0.1, -s0.2.1, (p : ℤ) - s0.2.2) ≤
        ∑ n ∈ Finset.range T, p3 n (-s0.1, -s0.2.1, (p : ℤ) - s0.2.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT_ge)
        (fun n _ _ => p3_nonneg n _)
    have hcmp : (1 : ℝ) / (800000 * (p : ℝ)) ≤
        (1 : ℝ) / (400000 * (((p : ℤ) - s0.2.2 : ℤ) : ℝ)) := by
      have hc_pos : (0 : ℝ) < (((p : ℤ) - s0.2.2 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) < (p : ℤ) - s0.2.2)
      have hc_leR : (((p : ℤ) - s0.2.2 : ℤ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hc_le_2p
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact le_trans hcmp (le_trans hgl hsub_sum)
  have hsum_hi : (∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ)) / 800000 =
      ∑ p ∈ P_hi, (1 : ℝ) / (800000 * (p : ℝ)) := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro p _; ring
  rw [hsum_hi]
  exact Finset.sum_le_sum hterm

/-- Second moment decomposition for `visitCount` in terms of `p3`. -/
lemma walk_visit_E2_sum_le (s0 : ℤ × ℤ × ℤ) (P : Finset ℕ) (T : ℕ) :
    (∑ w : Fin T → Step, (visitCount s0 P w) ^ 2) / (6 : ℝ) ^ T ≤
      2 * ∑ p ∈ P, ∑ q ∈ P,
        (∑ n1 ∈ Finset.range T, p3 n1 ((0, 0, (p : ℤ)) - s0)) *
        (∑ d ∈ Finset.range T, p3 d (0, 0, (q : ℤ) - (p : ℤ))) := by
  have hZsq : ∀ w : Fin T → Step, (visitCount s0 P w) ^ 2 ≤
      2 * ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·),
        ∑ p ∈ P, ∑ q ∈ P,
          if s0 + walkPos w n1 = (0, 0, (p : ℤ)) ∧ s0 + walkPos w n2 = (0, 0, (q : ℤ))
          then (1 : ℝ) else 0 := by
    intro w
    let a (n : ℕ) : ℝ := ∑ p ∈ P, if s0 + walkPos w n = (0, 0, (p : ℤ)) then (1 : ℝ) else 0
    have ha_nn : ∀ n, 0 ≤ a n := fun n =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have hsq : (∑ n ∈ Finset.range T, a n) ^ 2 ≤
        2 * ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), a n1 * a n2 := by
      rw [sq, Finset.sum_mul_sum]
      have hsplit : ∀ n1 ∈ Finset.range T, ∑ n2 ∈ Finset.range T, a n1 * a n2 ≤
          (∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), a n1 * a n2) +
          (∑ n2 ∈ (Finset.range T).filter (· ≤ n1), a n1 * a n2) := by
        intro n1 _
        have hsub : Finset.range T ⊆
            (Finset.range T).filter (n1 ≤ ·) ∪ (Finset.range T).filter (· ≤ n1) := by
          intro n2 hn2
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases le_total n1 n2 with h | h
          · exact Or.inl ⟨hn2, h⟩
          · exact Or.inr ⟨hn2, h⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n2 _ _ => mul_nonneg (ha_nn n1) (ha_nn n2))
        have h2 := Finset.sum_union_inter (s₁ := (Finset.range T).filter (n1 ≤ ·))
          (s₂ := (Finset.range T).filter (· ≤ n1)) (f := fun n2 => a n1 * a n2)
        have h3 : 0 ≤ ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·) ∩ (Finset.range T).filter (· ≤ n1),
            a n1 * a n2 := Finset.sum_nonneg (fun n2 _ => mul_nonneg (ha_nn n1) (ha_nn n2))
        linarith
      have hsymm : ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (· ≤ n1), a n1 * a n2 =
          ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), a n1 * a n2 := by
        have h1 : ∀ n1 ∈ Finset.range T,
            ∑ n2 ∈ (Finset.range T).filter (· ≤ n1), a n1 * a n2 =
            ∑ n2 ∈ Finset.range T, if n2 ≤ n1 then a n1 * a n2 else 0 := fun n1 _ =>
          Finset.sum_filter _ _
        have h2 : ∀ n1 ∈ Finset.range T,
            ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), a n1 * a n2 =
            ∑ n2 ∈ Finset.range T, if n1 ≤ n2 then a n1 * a n2 else 0 := fun n1 _ =>
          Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        split_ifs <;> ring
      have htot := Finset.sum_le_sum hsplit
      rw [Finset.sum_add_distrib, hsymm] at htot
      linarith
    have hprod : ∀ n1 n2, a n1 * a n2 = ∑ p ∈ P, ∑ q ∈ P,
        if s0 + walkPos w n1 = (0, 0, (p : ℤ)) ∧ s0 + walkPos w n2 = (0, 0, (q : ℤ))
        then (1 : ℝ) else 0 := by
      intro n1 n2
      dsimp only [a]; rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> simp_all
    calc (visitCount s0 P w) ^ 2 = (∑ n ∈ Finset.range T, a n) ^ 2 := rfl
      _ ≤ 2 * ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), a n1 * a n2 := hsq
      _ = _ := by simp_rw [hprod]
  have hstep1 : (∑ w : Fin T → Step, (visitCount s0 P w) ^ 2) / (6 : ℝ) ^ T ≤
      2 * ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·),
        ∑ p ∈ P, ∑ q ∈ P,
          p3 n1 ((0, 0, (p : ℤ)) - s0) * p3 (n2 - n1) (0, 0, (q : ℤ) - (p : ℤ)) := by
    have hle := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hZsq w)
    rw [← Finset.mul_sum] at hle
    have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ T)
    refine le_trans hdiv ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_le_sum; intro n1 _
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_le_sum; intro n2 hn2
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_le_sum; intro p _
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_le_sum; intro q _
    have h12 : n1 ≤ n2 := (Finset.mem_filter.mp hn2).2
    have h2T : n2 ≤ T := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hn2).1)
    have hcard : ∑ w : Fin T → Step,
          (if s0 + walkPos w n1 = (0, 0, (p : ℤ)) ∧ s0 + walkPos w n2 = (0, 0, (q : ℤ))
           then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (Fin T → Step)).filter
          (fun w => walkPos w n1 = (0, 0, (p : ℤ)) - s0 ∧
                    walkPos w n2 = (0, 0, (q : ℤ)) - s0)).card : ℝ) := by
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl; intro w _
      have hiff : (s0 + walkPos w n1 = (0, 0, (p : ℤ)) ∧ s0 + walkPos w n2 = (0, 0, (q : ℤ))) ↔
          (walkPos w n1 = (0, 0, (p : ℤ)) - s0 ∧ walkPos w n2 = (0, 0, (q : ℤ)) - s0) := by
        constructor
        · rintro ⟨ha, hb⟩; exact ⟨by rw [← ha]; abel, by rw [← hb]; abel⟩
        · rintro ⟨ha, hb⟩; exact ⟨by rw [ha]; abel, by rw [hb]; abel⟩
      simp [hiff]
    rw [hcard, card_walkPos_pair_eq_p3 h12 h2T]
    have hdiff : ((0, 0, (q : ℤ)) - s0) - ((0, 0, (p : ℤ)) - s0) = (0, 0, (q : ℤ) - (p : ℤ)) := by
      rcases s0 with ⟨x, y, z⟩; simp
    rw [hdiff]
  refine le_trans hstep1 ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hreord :
      ∑ n1 ∈ Finset.range T, ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·),
        ∑ p ∈ P, ∑ q ∈ P,
          p3 n1 ((0, 0, (p : ℤ)) - s0) * p3 (n2 - n1) (0, 0, (q : ℤ) - (p : ℤ)) =
      ∑ p ∈ P, ∑ q ∈ P,
        ∑ n1 ∈ Finset.range T, p3 n1 ((0, 0, (p : ℤ)) - s0) *
          ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), p3 (n2 - n1) (0, 0, (q : ℤ) - (p : ℤ)) := by
    have h1 : ∀ n1 ∈ Finset.range T,
        ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), ∑ p ∈ P, ∑ q ∈ P,
          p3 n1 ((0, 0, (p : ℤ)) - s0) * p3 (n2 - n1) (0, 0, (q : ℤ) - (p : ℤ)) =
        ∑ p ∈ P, ∑ q ∈ P,
          p3 n1 ((0, 0, (p : ℤ)) - s0) *
            ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), p3 (n2 - n1) (0, 0, (q : ℤ) - (p : ℤ)) := by
      intro n1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
  rw [hreord]
  apply Finset.sum_le_sum; intro p _
  apply Finset.sum_le_sum; intro q _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro n1 _
  apply mul_le_mul_of_nonneg_left _ (p3_nonneg n1 _)
  have hsub : ((Finset.range T).filter (n1 ≤ ·)).image (· - n1) ⊆ Finset.range T := by
    intro d hd; rcases Finset.mem_image.mp hd with ⟨n2, hn2, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hn2 ⊢; omega
  have hinj : Set.InjOn (· - n1) ↑((Finset.range T).filter (n1 ≤ ·)) := by
    intro a ha b hb heq
    have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    dsimp at heq; omega
  calc ∑ n2 ∈ (Finset.range T).filter (n1 ≤ ·), p3 (n2 - n1) (0, 0, (q : ℤ) - (p : ℤ))
      = ∑ d ∈ ((Finset.range T).filter (n1 ≤ ·)).image (· - n1),
          p3 d (0, 0, (q : ℤ) - (p : ℤ)) :=
        (Finset.sum_image (f := fun d => p3 d (0, 0, (q : ℤ) - (p : ℤ)))
          (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ d ∈ Finset.range T, p3 d (0, 0, (q : ℤ) - (p : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => p3_nonneg d _)

/-- Second moment upper bound for `visitCount` via Green upper bound and prime kernel sum. -/
lemma walk_visit_E2_le (s0 : ℤ × ℤ × ℤ) (M0 X T : ℕ)
    (hX : 100 ≤ X)
    (hM0 : 2 * (|s0.1| + |s0.2.1| + |s0.2.2|).toNat + 200 ≤ M0) :
    let P_all := (Finset.Icc 1 X).filter Nat.Prime
    let P_hi := (Finset.Icc M0 X).filter Nat.Prime
    (∑ w : Fin T → Step, (visitCount s0 P_hi w) ^ 2) / (6 : ℝ) ^ T ≤
      2 * (10 : ℝ) ^ 18 * (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ 2 := by
  intro P_all P_hi
  have hsum_w := walk_visit_E2_sum_le s0 P_hi T
  have hPhi_sub : P_hi ⊆ P_all := by
    intro p hp; simp only [P_hi, P_all, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hterm_le : ∀ p ∈ P_hi, ∀ q ∈ P_hi,
      (∑ n1 ∈ Finset.range T, p3 n1 ((0, 0, (p : ℤ)) - s0)) *
      (∑ d ∈ Finset.range T, p3 d (0, 0, (q : ℤ) - (p : ℤ))) ≤
      2 * (10 : ℝ) ^ 12 * ((1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))) := by
    intro p hp q _
    have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    let B : ℕ := (|s0.1| + |s0.2.1| + |s0.2.2|).toNat
    have hB_eq : (B : ℤ) = |s0.1| + |s0.2.1| + |s0.2.2| := Int.toNat_of_nonneg (by positivity)
    have hM0' : 2 * B + 200 ≤ M0 := hM0
    have hvec : ((0, 0, (p : ℤ)) - s0 : ℤ × ℤ × ℤ) = (-s0.1, -s0.2.1, (p : ℤ) - s0.2.2) := by
      rcases s0 with ⟨x, y, z⟩; simp
    have hg1 := green_upper (-s0.1) (-s0.2.1) ((p : ℤ) - s0.2.2) T
    rw [← hvec] at hg1
    have hg2 := green_upper 0 0 ((q : ℤ) - (p : ℤ)) T
    push_cast at hg1 hg2
    have hp_half : (p : ℝ) / 2 ≤ |(p : ℝ) - (s0.2.2 : ℝ)| + 1 := by
      have h1 : |s0.2.2| ≤ (B : ℤ) := by linarith [abs_nonneg s0.1, abs_nonneg s0.2.1]
      have h2 : s0.2.2 ≤ |s0.2.2| := le_abs_self _
      have h3 : (p : ℤ) ≤ 2 * ((p : ℤ) - s0.2.2) := by omega
      have h4 : (p : ℤ) ≤ 2 * |(p : ℤ) - s0.2.2| :=
        le_trans h3 (by linarith [le_abs_self ((p : ℤ) - s0.2.2)])
      have h5 : (p : ℝ) ≤ 2 * ((|(p : ℤ) - s0.2.2| : ℤ) : ℝ) := by exact_mod_cast h4
      rw [Int.cast_abs] at h5
      push_cast at h5
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hden1_pos : (0 : ℝ) < |(p : ℝ) - (s0.2.2 : ℝ)| + 1 := by positivity
    have hg1' : ∑ n1 ∈ Finset.range T, p3 n1 ((0, 0, (p : ℤ)) - s0) ≤ 2000000 / (p : ℝ) := by
      refine le_trans hg1 ?_
      rw [div_le_div_iff₀ hden1_pos hp_pos]
      linarith
    have hprod := mul_le_mul hg1' hg2 (Finset.sum_nonneg (fun d _ => p3_nonneg d _)) (by positivity)
    have hden2 : |(q : ℝ) - (p : ℝ)| + 1 ≠ 0 := by positivity
    have heq : (2000000 / (p : ℝ)) * (1000000 / (|(q : ℝ) - (p : ℝ)| + 1)) =
        2 * (10 : ℝ) ^ 12 * ((1 : ℝ) / ((p : ℝ) * (|(q : ℝ) - (p : ℝ)| + 1))) := by
      field_simp; ring
    push_cast
    linarith
  have hgu_sum : ∑ p ∈ P_hi, ∑ q ∈ P_hi,
        (∑ n1 ∈ Finset.range T, p3 n1 ((0, 0, (p : ℤ)) - s0)) *
        (∑ d ∈ Finset.range T, p3 d (0, 0, (q : ℤ) - (p : ℤ))) ≤
      2 * (10 : ℝ) ^ 12 *
        ∑ p ∈ P_all, ∑ q ∈ P_all, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) := by
    calc ∑ p ∈ P_hi, ∑ q ∈ P_hi,
            (∑ n1 ∈ Finset.range T, p3 n1 ((0, 0, (p : ℤ)) - s0)) *
            (∑ d ∈ Finset.range T, p3 d (0, 0, (q : ℤ) - (p : ℤ)))
        ≤ ∑ p ∈ P_hi, ∑ q ∈ P_hi,
            2 * (10 : ℝ) ^ 12 * ((1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))) :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq => hterm_le p hp q hq))
      _ = 2 * (10 : ℝ) ^ 12 *
            ∑ p ∈ P_hi, ∑ q ∈ P_hi, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
      _ ≤ 2 * (10 : ℝ) ^ 12 *
            ∑ p ∈ P_all, ∑ q ∈ P_all, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ p ∈ P_hi, ∑ q ∈ P_hi, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))
              ≤ ∑ p ∈ P_hi, ∑ q ∈ P_all, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) :=
                Finset.sum_le_sum (fun p _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg hPhi_sub (fun _ _ _ => by positivity))
            _ ≤ ∑ p ∈ P_all, ∑ q ∈ P_all, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hPhi_sub
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hnt := prime_second_moment_sum X hX
  have h1 := le_trans hsum_w (mul_le_mul_of_nonneg_left hgu_sum (by norm_num))
  have h2 : 2 * (2 * (10 : ℝ) ^ 12 *
        ∑ p ∈ P_all, ∑ q ∈ P_all, (1 : ℝ) / ((p : ℝ) * ((|(q : ℤ) - (p : ℤ)| : ℝ) + 1))) ≤
      2 * (2 * (10 : ℝ) ^ 12 * (300000 * (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hnt (by positivity : (0 : ℝ) ≤ 2 * (2 * (10 : ℝ) ^ 12))
    linarith
  have hsq_nn : (0 : ℝ) ≤ (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

section ClassicalEvents
open scoped Classical

/-- Uniform positive hitting probability from ANY starting point `s0` for primes `≥ M`. -/
lemma uniform_hit_prob_ge (s0 : ℤ × ℤ × ℤ) (M : ℕ) :
    ∃ T : ℕ, (1 / (10 : ℝ) ^ 32) ≤
      (((Finset.univ : Finset (Fin T → Step)).filter (fun w =>
          ∃ n < T, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ s0 + walkPos w n = (0, 0, (p : ℤ)))).card : ℝ) /
        (6 : ℝ) ^ T := by
  let B : ℕ := (|s0.1| + |s0.2.1| + |s0.2.2|).toNat
  let M0 : ℕ := max (max M 100) (2 * B + 200)
  let S_small : ℝ := ∑ p ∈ (Finset.Icc 1 M0).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  obtain ⟨X, hX_M0, hX_big⟩ : ∃ X : ℕ, max M0 100 ≤ X ∧
      2 * S_small + 2 ≤ Real.log (Real.log ((X : ℝ) + 1)) - 1 := by
    let target : ℝ := Real.exp (Real.exp (2 * S_small + 3))
    obtain ⟨N, hN⟩ := exists_nat_gt target
    refine ⟨max (max M0 100) N, le_max_left _ _, ?_⟩
    have hX_gt : target < ((max (max M0 100) N : ℕ) : ℝ) + 1 := by
      have : (N : ℝ) ≤ ((max (max M0 100) N : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      linarith
    have hlog1 : Real.exp (2 * S_small + 3) ≤ Real.log (((max (max M0 100) N : ℕ) : ℝ) + 1) := by
      have h := Real.log_le_log (Real.exp_pos _) hX_gt.le
      rwa [Real.log_exp] at h
    have hlog2 : 2 * S_small + 3 ≤ Real.log (Real.log (((max (max M0 100) N : ℕ) : ℝ) + 1)) := by
      have h := Real.log_le_log (Real.exp_pos _) hlog1
      rwa [Real.log_exp] at h
    linarith
  let P_all := (Finset.Icc 1 X).filter Nat.Prime
  let P_hi := (Finset.Icc M0 X).filter Nat.Prime
  let S_all : ℝ := ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)
  let S_hi : ℝ := ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ)
  have hS_all_ge : 2 * S_small + 2 ≤ S_all :=
    le_trans hX_big (sum_inv_prime_ge X (by omega))
  have hS_hi_ge : S_all / 2 ≤ S_hi := by
    have hsub : P_all ⊆ (Finset.Icc 1 M0).filter Nat.Prime ∪ P_hi := by
      intro p hp
      simp only [P_all, P_hi, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hp ⊢
      by_cases h : p ≤ M0
      · left; exact ⟨⟨hp.1.1, h⟩, hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hsum_le : S_all ≤ S_small + S_hi := by
      have h1 : S_all ≤ ∑ p ∈ ((Finset.Icc 1 M0).filter Nat.Prime ∪ P_hi), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have h2 := Finset.sum_union_inter (s₁ := (Finset.Icc 1 M0).filter Nat.Prime) (s₂ := P_hi)
        (f := fun p => (1 : ℝ) / (p : ℝ))
      have h3 : 0 ≤ ∑ p ∈ (Finset.Icc 1 M0).filter Nat.Prime ∩ P_hi, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith
    linarith
  have hS_all_pos : 0 < S_all := by
    have : 0 ≤ S_small := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  let T : ℕ := 40 * X ^ 2 + 1
  refine ⟨T, ?_⟩
  have hM0_ge : 2 * B + 200 ≤ M0 := le_max_right _ _
  have hE1_hi := walk_visit_E1_ge s0 M0 X hM0_ge
  have hE1_ge : S_all / 1600000 ≤ (∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T := by
    linarith
  have hE2_le : (∑ w : Fin T → Step, (visitCount s0 P_hi w) ^ 2) / (6 : ℝ) ^ T ≤
      2 * (10 : ℝ) ^ 18 * S_all ^ 2 :=
    walk_visit_E2_le s0 M0 X T (by omega) hM0_ge
  have hpz := finset_paley_zygmund (visitCount (T := T) s0 P_hi) (visitCount_nonneg (T := T) s0 P_hi)
  have hsub_hit : Finset.univ.filter (fun w : Fin T → Step => 0 < visitCount s0 P_hi w) ⊆
      Finset.univ.filter (fun w : Fin T → Step =>
        ∃ n < T, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ s0 + walkPos w n = (0, 0, (p : ℤ))) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    by_contra hnone
    push Not at hnone
    have hZ0 : visitCount s0 P_hi w = 0 := by
      dsimp only [visitCount]
      apply Finset.sum_eq_zero; intro n hn
      apply Finset.sum_eq_zero; intro p hp
      have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hp_prime := (Finset.mem_filter.mp hp).2
      rw [if_neg (hnone n (Finset.mem_range.mp hn) p (by omega) hp_prime)]
    linarith
  have hcard_le : ((Finset.univ.filter (fun w : Fin T → Step => 0 < visitCount s0 P_hi w)).card : ℝ) ≤
      ((Finset.univ.filter (fun w : Fin T → Step =>
        ∃ n < T, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ s0 + walkPos w n = (0, 0, (p : ℤ)))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_hit
  have h6T_pos : (0 : ℝ) < (6 : ℝ) ^ T := by positivity
  have hE1_sq : (S_all / 1600000) ^ 2 ≤
      ((∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T) ^ 2 := by nlinarith
  have hpz_div : ((∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T) ^ 2 ≤
      (((Finset.univ.filter (fun w : Fin T → Step => 0 < visitCount s0 P_hi w)).card : ℝ) / (6 : ℝ) ^ T) *
      ((∑ w : Fin T → Step, (visitCount s0 P_hi w) ^ 2) / (6 : ℝ) ^ T) := by
    have hdiv := div_le_div_of_nonneg_right hpz (by positivity : (0 : ℝ) ≤ ((6 : ℝ) ^ T) ^ 2)
    have h1 : (∑ w : Fin T → Step, visitCount s0 P_hi w) ^ 2 / ((6 : ℝ) ^ T) ^ 2 =
        ((∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T) ^ 2 := (div_pow _ _ 2).symm
    have h2 : (((Finset.univ.filter (fun w : Fin T → Step => 0 < visitCount s0 P_hi w)).card : ℝ) *
          ∑ w : Fin T → Step, (visitCount s0 P_hi w) ^ 2) / ((6 : ℝ) ^ T) ^ 2 =
        (((Finset.univ.filter (fun w : Fin T → Step => 0 < visitCount s0 P_hi w)).card : ℝ) / (6 : ℝ) ^ T) *
        ((∑ w : Fin T → Step, (visitCount s0 P_hi w) ^ 2) / (6 : ℝ) ^ T) := by field_simp
    linarith
  have hprob_nn : 0 ≤ (((Finset.univ.filter (fun w : Fin T → Step => 0 < visitCount s0 P_hi w)).card : ℝ) /
      (6 : ℝ) ^ T) := by positivity
  have hmul_le : ((∑ w : Fin T → Step, visitCount s0 P_hi w) / (6 : ℝ) ^ T) ^ 2 ≤
      (((Finset.univ.filter (fun w : Fin T → Step =>
        ∃ n < T, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ s0 + walkPos w n = (0, 0, (p : ℤ)))).card : ℝ) / (6 : ℝ) ^ T) *
      (2 * (10 : ℝ) ^ 18 * S_all ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hE2_le hprob_nn
    have h2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcard_le h6T_pos.le)
      (by positivity : 0 ≤ 2 * (10 : ℝ) ^ 18 * S_all ^ 2)
    linarith
  have hconst : (1 / (10 : ℝ) ^ 32) * (2 * (10 : ℝ) ^ 18 * S_all ^ 2) ≤ (S_all / 1600000) ^ 2 := by
    have : 0 < S_all ^ 2 := sq_pos_of_pos hS_all_pos
    nlinarith
  have hden_pos : 0 < 2 * (10 : ℝ) ^ 18 * S_all ^ 2 := by positivity
  nlinarith

/-- Predicate that a walk of length `K` misses all primes `≥ M` along the positive z-axis. -/
def misses (M K : ℕ) (w : Fin K → Step) : Prop :=
  ∀ n < K, ∀ p : ℕ, M ≤ p → p.Prime → walkPos w n ≠ (0, 0, (p : ℤ))

/-- Padding a prefix-dependent miss predicate from length `K` to length `T ≥ K`. -/
lemma card_walk_prefix_pad (s0 : ℤ × ℤ × ℤ) (M K T : ℕ) (hKT : K ≤ T) :
    ((Finset.univ : Finset (Fin T → Step)).filter
        (fun w => ∀ m < K, ∀ p : ℕ, M ≤ p → p.Prime → s0 + walkPos w m ≠ (0, 0, (p : ℤ)))).card =
      ((Finset.univ : Finset (Fin K → Step)).filter
        (fun u => ∀ m < K, ∀ p : ℕ, M ≤ p → p.Prime → s0 + walkPos u m ≠ (0, 0, (p : ℤ)))).card *
      6 ^ (T - K) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hKT
  rw [Nat.add_sub_cancel_left]
  have hfilt : (Finset.univ : Finset (Fin (K + r) → Step)).filter
        (fun w => ∀ m < K, ∀ p : ℕ, M ≤ p → p.Prime → s0 + walkPos w m ≠ (0, 0, (p : ℤ))) =
      (Finset.univ : Finset (Fin (K + r) → Step)).filter
        (fun w => (∀ m < K, ∀ p : ℕ, M ≤ p → p.Prime →
          s0 + walkPos (walkSplitEquiv K r w).1 m ≠ (0, 0, (p : ℤ))) ∧ True) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    constructor
    · intro h m hm p hpM hpp
      rw [← walkPos_split_left w m (le_of_lt hm)]
      exact h m hm p hpM hpp
    · intro h m hm p hpM hpp
      rw [walkPos_split_left w m (le_of_lt hm)]
      exact h m hm p hpM hpp
  rw [hfilt, card_walk_split K r
      (P1 := fun u => ∀ m < K, ∀ p : ℕ, M ≤ p → p.Prime → s0 + walkPos u m ≠ (0, 0, (p : ℤ)))
      (P2 := fun _ => True)]
  congr 1; rw [Finset.filter_true, card_walk_univ]

/-- Finite-prefix 0-1 boost: miss probability decays geometrically in `j`. -/
lemma exists_miss_prob_le (M j : ℕ) :
    ∃ K : ℕ,
      (((Finset.univ : Finset (Fin K → Step)).filter (misses M K)).card : ℝ) / (6 : ℝ) ^ K ≤
        (1 - 1 / (10 : ℝ) ^ 32) ^ j := by
  induction j with
  | zero =>
    refine ⟨0, ?_⟩
    have hcard : ((Finset.univ : Finset (Fin 0 → Step)).filter (misses M 0)).card ≤ 1 := by
      calc _ ≤ (Finset.univ : Finset (Fin 0 → Step)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    have hcardR : (((Finset.univ : Finset (Fin 0 → Step)).filter (misses M 0)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    rw [pow_zero, div_one, pow_zero]
    exact hcardR
  | succ j ih =>
    rcases ih with ⟨K1, hK1⟩
    choose Tf hTf using fun w1 : Fin K1 → Step => uniform_hit_prob_ge (walkPos w1 K1) M
    let Tmax : ℕ := (Finset.univ : Finset (Fin K1 → Step)).sup Tf
    refine ⟨K1 + Tmax, ?_⟩
    let goodPair (w1 : Fin K1 → Step) (w2 : Fin Tmax → Step) : Prop :=
      ∀ m < Tf w1, ∀ p : ℕ, M ≤ p → p.Prime → walkPos w1 K1 + walkPos w2 m ≠ (0, 0, (p : ℤ))
    have hcard_le :
        ((Finset.univ : Finset (Fin (K1 + Tmax) → Step)).filter (misses M (K1 + Tmax))).card ≤
        ∑ w1 ∈ (Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1),
          ((Finset.univ : Finset (Fin Tmax → Step)).filter (goodPair w1)).card := by
      have hsub : (Finset.univ : Finset (Fin (K1 + Tmax) → Step)).filter (misses M (K1 + Tmax)) ⊆
          (Finset.univ : Finset (Fin (K1 + Tmax) → Step)).filter
            (fun w => misses M K1 (walkSplitEquiv K1 Tmax w).1 ∧
                      goodPair (walkSplitEquiv K1 Tmax w).1 (walkSplitEquiv K1 Tmax w).2) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        refine ⟨?_, ?_⟩
        · intro n hn p hpM hpp
          rw [← walkPos_split_left w n (le_of_lt hn)]
          exact hw n (by omega) p hpM hpp
        · intro m hm p hpM hpp
          have hTf_le : Tf (walkSplitEquiv K1 Tmax w).1 ≤ Tmax := Finset.le_sup (Finset.mem_univ _)
          rw [← walkPos_split_add w m]
          exact hw (K1 + m) (by omega) p hpM hpp
      have hcard_eq : ((Finset.univ : Finset (Fin (K1 + Tmax) → Step)).filter
            (fun w => misses M K1 (walkSplitEquiv K1 Tmax w).1 ∧
                      goodPair (walkSplitEquiv K1 Tmax w).1 (walkSplitEquiv K1 Tmax w).2)).card =
          ∑ w1 ∈ (Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1),
            ((Finset.univ : Finset (Fin Tmax → Step)).filter (goodPair w1)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun w _ => ⟨(walkSplitEquiv K1 Tmax w).1, (walkSplitEquiv K1 Tmax w).2⟩)
          ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hw
        · intro w1 _ w2 _ heq
          have h1 : (walkSplitEquiv K1 Tmax w1).1 = (walkSplitEquiv K1 Tmax w2).1 :=
            congrArg Sigma.fst heq
          have h2 : (walkSplitEquiv K1 Tmax w1).2 = (walkSplitEquiv K1 Tmax w2).2 := by
            have := congrArg Sigma.snd heq; simpa using this
          exact (walkSplitEquiv K1 Tmax).injective (Prod.ext h1 h2)
        · intro ⟨w1, w2⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨(walkSplitEquiv K1 Tmax).symm (w1, w2), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact hp
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_eq)
    have hgood_bound : ∀ w1 : Fin K1 → Step,
        (((Finset.univ : Finset (Fin Tmax → Step)).filter (goodPair w1)).card : ℝ) ≤
          (1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ Tmax := by
      intro w1
      have hTf_le : Tf w1 ≤ Tmax := Finset.le_sup (Finset.mem_univ _)
      have hsplit_eq := card_walk_prefix_pad (walkPos w1 K1) M (Tf w1) Tmax hTf_le
      rw [hsplit_eq]
      let hit := (Finset.univ : Finset (Fin (Tf w1) → Step)).filter
        (fun u => ∃ m < Tf w1, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ walkPos w1 K1 + walkPos u m = (0, 0, (p : ℤ)))
      let miss := (Finset.univ : Finset (Fin (Tf w1) → Step)).filter
        (fun u => ∀ m < Tf w1, ∀ p : ℕ, M ≤ p → p.Prime → walkPos w1 K1 + walkPos u m ≠ (0, 0, (p : ℤ)))
      have hcompl : miss.card + hit.card = 6 ^ (Tf w1) := by
        have hdisj : Disjoint miss hit := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [miss, hit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rcases h2 with ⟨m, hm, p, hpM, hpp, heq⟩
          exact h1 m hm p hpM hpp heq
        have hunion : miss ∪ hit = Finset.univ := by
          ext u; simp only [miss, hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : ∃ m < Tf w1, ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ walkPos w1 K1 + walkPos u m = (0, 0, (p : ℤ))
          · exact Or.inr h
          · push Not at h; exact Or.inl h
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            card_step, Fintype.card_fin]
      have hhitR : (1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ (Tf w1) ≤ (hit.card : ℝ) := by
        have h := hTf w1
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (6 : ℝ) ^ (Tf w1))] at h
        exact h
      have hcomplR : (miss.card : ℝ) + (hit.card : ℝ) = (6 : ℝ) ^ (Tf w1) := by exact_mod_cast hcompl
      have hmissR : (miss.card : ℝ) ≤ (1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ (Tf w1) := by linarith
      have hT_eq : Tmax = Tf w1 + (Tmax - Tf w1) := (Nat.add_sub_of_le hTf_le).symm
      rw [Nat.cast_mul, Nat.cast_pow]
      push_cast
      calc (miss.card : ℝ) * (6 : ℝ) ^ (Tmax - Tf w1)
          ≤ ((1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ (Tf w1)) * (6 : ℝ) ^ (Tmax - Tf w1) :=
            mul_le_mul_of_nonneg_right hmissR (by positivity)
        _ = (1 - 1 / (10 : ℝ) ^ 32) * ((6 : ℝ) ^ (Tf w1) * (6 : ℝ) ^ (Tmax - Tf w1)) := by ring
        _ = (1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ Tmax := by rw [← pow_add, ← hT_eq]
    have hcardR : (((Finset.univ : Finset (Fin (K1 + Tmax) → Step)).filter (misses M (K1 + Tmax))).card : ℝ) ≤
        (((Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1)).card : ℝ) *
          ((1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ Tmax) := by
      have h1 : (((Finset.univ : Finset (Fin (K1 + Tmax) → Step)).filter (misses M (K1 + Tmax))).card : ℝ) ≤
          ∑ w1 ∈ (Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1),
            (((Finset.univ : Finset (Fin Tmax → Step)).filter (goodPair w1)).card : ℝ) := by
        exact_mod_cast hcard_le
      calc _ ≤ ∑ _w1 ∈ (Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1),
                (1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ Tmax :=
            le_trans h1 (Finset.sum_le_sum (fun w1 _ => hgood_bound w1))
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [pow_add, pow_succ]
    have hdiv := div_le_div_of_nonneg_right hcardR (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ K1 * (6 : ℝ) ^ Tmax)
    refine le_trans hdiv ?_
    have h6T_ne : (6 : ℝ) ^ Tmax ≠ 0 := by positivity
    have heq : ((((Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1)).card : ℝ) *
          ((1 - 1 / (10 : ℝ) ^ 32) * (6 : ℝ) ^ Tmax)) / ((6 : ℝ) ^ K1 * (6 : ℝ) ^ Tmax) =
        ((((Finset.univ : Finset (Fin K1 → Step)).filter (misses M K1)).card : ℝ) / (6 : ℝ) ^ K1) *
          (1 - 1 / (10 : ℝ) ^ 32) := by field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hK1 (by norm_num)

/-- Bridge from finite-step cylinder sets to the probability measure `volume` on `Ω`. -/
theorem mse_4818235_main :
    ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
      (X : ℕ → Ω → ℤ × ℤ × ℤ),
      (∀ n, Measurable (X n)) →
      iIndepFun X volume →
      (∀ n : ℕ, ∀ v ∈ stepSet, volume {ω | X n ω = v} = (1 : ENNReal) / 6) →
      ∀ᵐ ω ∂(volume : Measure Ω),
        Set.Infinite {n : ℕ | ∃ p : ℕ, Nat.Prime p ∧ (∑ k ∈ Finset.range n, X k ω) = (0, 0, (p : ℤ))} := by
  intro Ω _ _ X hmeas hindep hdist
  -- Step 1: Each X n lies in stepSet almost surely
  have hstep_ae : ∀ n : ℕ, volume {ω | X n ω ∉ stepSet} = 0 := by
    intro n
    have hunion : {ω | X n ω ∈ stepSet} = ⋃ v ∈ stepSet, {ω | X n ω = v} := by
      ext ω; simp
    have hdisj : Set.PairwiseDisjoint (stepSet : Set (ℤ × ℤ × ℤ)) (fun v => {ω | X n ω = v}) := by
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hmeas_v : ∀ v ∈ stepSet, MeasurableSet {ω | X n ω = v} := fun v _ =>
      (hmeas n) (measurableSet_singleton v)
    have hvol1 : volume {ω | X n ω ∈ stepSet} = 1 := by
      rw [hunion, measure_biUnion_finset hdisj hmeas_v]
      have hsum : ∑ v ∈ stepSet, volume {ω | X n ω = v} = ∑ _v ∈ stepSet, ((1 : ENNReal) / 6) :=
        Finset.sum_congr rfl (fun v hv => hdist n v hv)
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hcard6 : stepSet.card = 6 := by decide
      rw [hcard6]
      norm_num
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have hmeas_s : MeasurableSet {ω | X n ω ∈ stepSet} :=
      (hmeas n) (Finset.measurableSet stepSet)
    have hcompl : {ω | X n ω ∉ stepSet} = {ω | X n ω ∈ stepSet}ᶜ := rfl
    rw [hcompl, prob_compl_eq_zero_iff hmeas_s]
    exact hvol1
  -- Step 2: Cylinder measure for any finite trajectory w : Fin K → Step
  have hcyl : ∀ (K : ℕ) (w : Fin K → Step),
      volume {ω | ∀ i : Fin K, X i.val ω = (w i).val} = ((1 : ENNReal) / 6) ^ K := by
    intro K w
    have hinter : {ω | ∀ i : Fin K, X i.val ω = (w i).val} =
        ⋂ i ∈ Finset.range K, {ω | X i ω = if h : i < K then (w ⟨i, h⟩).val else (0, 0, 0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      constructor
      · intro h i hi; simp [hi, h ⟨i, hi⟩]
      · intro h i; have := h i.val i.isLt; simpa [i.isLt] using this
    rw [hinter]
    have hmeas_i : ∀ i ∈ Finset.range K,
        MeasurableSet[MeasurableSpace.comap (X i) inferInstance]
          {ω | X i ω = if h : i < K then (w ⟨i, h⟩).val else (0, 0, 0)} := by
      intro i _
      exact ⟨{if h : i < K then (w ⟨i, h⟩).val else (0, 0, 0)}, measurableSet_singleton _, rfl⟩
    have hm := hindep.meas_biInter (S := Finset.range K)
      (s := fun i => {ω | X i ω = if h : i < K then (w ⟨i, h⟩).val else (0, 0, 0)}) hmeas_i
    rw [hm]
    have hprod : ∏ i ∈ Finset.range K,
          volume {ω | X i ω = if h : i < K then (w ⟨i, h⟩).val else (0, 0, 0)} =
        ∏ _i ∈ Finset.range K, ((1 : ENNReal) / 6) := by
      apply Finset.prod_congr rfl; intro i hi
      have hiK : i < K := Finset.mem_range.mp hi
      simp only [hiK, ↓reduceDIte]
      exact hdist i (w ⟨i, hiK⟩).val (w ⟨i, hiK⟩).property
    rw [hprod, Finset.prod_const, Finset.card_range]
  -- Step 3: For each M, the event Bad M = {ω | ∀ n, ∀ p ≥ M prime, S_n(ω) ≠ (0, 0, p)} has measure 0
  let Bad (M : ℕ) : Set Ω :=
    {ω | ∀ n : ℕ, ∀ p : ℕ, M ≤ p → p.Prime → (∑ k ∈ Finset.range n, X k ω) ≠ (0, 0, (p : ℤ))}
  have hBad_zero : ∀ M : ℕ, volume (Bad M) = 0 := by
    intro M
    have hle_pow : ∀ j : ℕ, volume (Bad M) ≤ ENNReal.ofReal ((1 - 1 / (10 : ℝ) ^ 32) ^ j) := by
      intro j
      obtain ⟨K, hK⟩ := exists_miss_prob_le M j
      let GoodK : Set Ω := {ω | ∀ i : Fin K, X i.val ω ∈ stepSet}
      have hGoodK_compl : volume GoodKᶜ = 0 := by
        have hsub : GoodKᶜ ⊆ ⋃ i : Fin K, {ω | X i.val ω ∉ stepSet} := by
          intro ω hω
          simp only [GoodK, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
          rcases hω with ⟨i, hi⟩
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        exact measure_mono_null hsub (measure_iUnion_null (fun i => hstep_ae i.val))
      have hBad_sub : Bad M ⊆ GoodKᶜ ∪
          ⋃ w ∈ (Finset.univ : Finset (Fin K → Step)).filter (misses M K),
            {ω | ∀ i : Fin K, X i.val ω = (w i).val} := by
        intro ω hω
        by_cases hg : ω ∈ GoodK
        · right
          let w : Fin K → Step := fun i => ⟨X i.val ω, hg i⟩
          rw [Set.mem_iUnion₂]
          refine ⟨w, ?_, fun i => rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, misses]
          intro n hn p hpM hpp
          have hpos_eq : walkPos w n = ∑ k ∈ Finset.range n, X k ω := by
            unfold walkPos
            refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_range.mpr hi
            · intro i1 _ i2 _ heq; exact Fin.ext heq
            · intro k hk
              have hk' : k < n := Finset.mem_range.mp hk
              exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk', rfl⟩
            · intro i _; rfl
          rw [hpos_eq]
          exact hω n p hpM hpp
        · exact Or.inl hg
      have hdisj_w : Set.PairwiseDisjoint
          (((Finset.univ : Finset (Fin K → Step)).filter (misses M K)) : Set (Fin K → Step))
          (fun w => {ω | ∀ i : Fin K, X i.val ω = (w i).val}) := by
        intro w1 _ w2 _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]; intro ω h1 h2
        apply hne; funext i; apply Subtype.ext
        exact (h1 i).symm.trans (h2 i)
      have hmeas_w : ∀ w ∈ (Finset.univ : Finset (Fin K → Step)).filter (misses M K),
          MeasurableSet {ω | ∀ i : Fin K, X i.val ω = (w i).val} := by
        intro w _
        have heq : {ω | ∀ i : Fin K, X i.val ω = (w i).val} =
            ⋂ i : Fin K, {ω | X i.val ω = (w i).val} := by ext ω; simp
        rw [heq]
        exact MeasurableSet.iInter (fun i => (hmeas i.val) (measurableSet_singleton _))
      calc volume (Bad M)
          ≤ volume (GoodKᶜ ∪ ⋃ w ∈ (Finset.univ : Finset (Fin K → Step)).filter (misses M K),
              {ω | ∀ i : Fin K, X i.val ω = (w i).val}) := measure_mono hBad_sub
        _ ≤ volume GoodKᶜ + volume (⋃ w ∈ (Finset.univ : Finset (Fin K → Step)).filter (misses M K),
              {ω | ∀ i : Fin K, X i.val ω = (w i).val}) := measure_union_le _ _
        _ = ∑ w ∈ (Finset.univ : Finset (Fin K → Step)).filter (misses M K),
              volume {ω | ∀ i : Fin K, X i.val ω = (w i).val} := by
            rw [hGoodK_compl, zero_add, measure_biUnion_finset hdisj_w hmeas_w]
        _ = (((Finset.univ : Finset (Fin K → Step)).filter (misses M K)).card : ENNReal) *
              ((1 : ENNReal) / 6) ^ K := by
            rw [Finset.sum_congr rfl (fun w _ => hcyl K w), Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((((Finset.univ : Finset (Fin K → Step)).filter (misses M K)).card : ℝ) /
              (6 : ℝ) ^ K) := by
            symm
            rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
                ← inv_pow, ENNReal.ofReal_pow (by norm_num), one_div,
                ENNReal.ofReal_inv_of_pos (by norm_num)]
            norm_num
        _ ≤ ENNReal.ofReal ((1 - 1 / (10 : ℝ) ^ 32) ^ j) := ENNReal.ofReal_le_ofReal hK
    have htend : Filter.Tendsto (fun j : ℕ => ENNReal.ofReal ((1 - 1 / (10 : ℝ) ^ 32) ^ j))
        Filter.atTop (nhds (ENNReal.ofReal 0)) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_zero] at htend
    exact le_antisymm (ge_of_tendsto htend (Filter.Eventually.of_forall hle_pow)) bot_le
  -- Step 4: Countable union of Bad M has measure 0, hence a.e. ω visits arbitrarily large primes
  have hunion_zero : volume (⋃ M : ℕ, Bad M) = 0 := measure_iUnion_null hBad_zero
  rw [ae_iff]
  refine measure_mono_null ?_ hunion_zero
  intro ω hnot_inf
  simp only [Set.mem_ofPred_eq, Set.not_infinite] at hnot_inf
  let H : Finset ℕ := hnot_inf.toFinset
  let M : ℕ := H.sup (fun n => ((∑ k ∈ Finset.range n, X k ω).2.2).toNat) + 1
  refine Set.mem_iUnion.mpr ⟨M, ?_⟩
  intro n p hpM hpp heq
  have hn_mem : n ∈ H := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨p, hpp, heq⟩
  have hle : ((∑ k ∈ Finset.range n, X k ω).2.2).toNat ≤
      H.sup (fun n => ((∑ k ∈ Finset.range n, X k ω).2.2).toNat) :=
    Finset.le_sup (f := fun n => ((∑ k ∈ Finset.range n, X k ω).2.2).toNat) hn_mem
  have hz_eq : ((∑ k ∈ Finset.range n, X k ω).2.2).toNat = p := by
    rw [heq]; simp
  omega

end ClassicalEvents


end OMA.Mse4818235

theorem OMA.solution : type_of% @OMA.S_mse_4818235.main :=
  OMA.Mse4818235.mse_4818235_main
