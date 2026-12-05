import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3

/-!
Sharp Graham path-weight reduction for step H3 of
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3 (unique repeated odd prime
7 <= z < 2100, 5 not dividing n, even v2(n) with a Fermat prime divisor p = 2 mod 3).

1. Whenever p != z, we prove p >= 257 and beta(3) <= 344/257, which via master_gen
   forces padicValNat 2 n <= 8 for every 7 <= z < 2100 (uniformly for z >= 29 and
   by explicit j = 1 leaf splitting for z in {7, 11, 13, 17, 19, 23}). This
   eliminates all dyadic levels t >= 4 (including t = 11, 20, 24, and t >= 33) and
   all primes z not in {17, 257}.
2. When p = z = 257 (so a % 16 = 8), a refined kept-parent weight function on
   {3, 11, 43, 7, 13, 103, 31, 61, 127} forces padicValNat 2 n <= 8 unconditionally.
3. In the sole surviving case p = z = 17 (a % 8 = 4), cyclotomic divisors of
   2^12 + 1 and 17^(2^k) + 1 (k <= 7) force not 12 | a and 256 | n.factorization 17,
   and refined path-weight bounds force {3, 7, 11, 13, 31, 43, 61, 67} to divide n,
   splitting cleanly into 127 | n (H1) versus not 127 | n with 103, 271 | n (H2).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Repeated squaring residue helper for proving prime divisors of b^(2^k) + 1.
private theorem rep_sq_mod (b p k : ℕ) :
    (fun r => r * r % p)^[k] (b % p) = b ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, pow_two]
    exact (Nat.mul_mod (b ^ 2 ^ k) (b ^ 2 ^ k) p).symm

private theorem dvd_pow_two_add_one {b p k : ℕ} (_hp : 0 < p)
    (h : (fun r => r * r % p)^[k] (b % p) + 1 = p) : p ∣ b ^ (2 ^ k) + 1 := by
  rw [rep_sq_mod] at h
  have hdiv := Nat.div_add_mod (b ^ (2 ^ k)) p
  refine ⟨b ^ (2 ^ k) / p + 1, ?_⟩
  rw [mul_add, mul_one]
  omega

private theorem pow_add_one_dvd_of_odd_mul {b d e : ℕ} (hr : e % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ e + 1 := by
  simpa [Nat.add_comm] using one_add_pow_dvd_of_odd_mul (z := b) hr

private theorem two_le_fact_of_sq_dvd {n z : ℕ} (hn0 : n ≠ 0) (hz : z.Prime) (hsq : z ^ 2 ∣ n) :
    2 ≤ n.factorization z :=
  (hz.pow_dvd_iff_le_factorization hn0).mp hsq

private theorem one_add_div_pow_le {z e e0 : ℕ} (hz : 1 ≤ z) (he : e0 ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ ((1 + z ^ e0 : ℕ) : ℚ) / ((z ^ e0 : ℕ) : ℚ) := by
  have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hz
  have hpow : (z : ℚ) ^ e0 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ hz1 he
  have hp0 : (0 : ℚ) < (z : ℚ) ^ e0 := by positivity
  have hpe : (0 : ℚ) < (z : ℚ) ^ e := by positivity
  push_cast
  rw [div_le_div_iff₀ hpe hp0]
  nlinarith

private theorem one_add_inv_two_pow_le {m m0 : ℕ} (hm : m0 ≤ m) :
    (1 : ℚ) + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ m0 := by
  have h2 : (2 : ℚ) ^ m0 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ m0) h2
  linarith

private theorem mem_P_of_dvd {n z q : ℕ} (hn0 : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqz : q ≠ z) (hqn : q ∣ n) :
    q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩⟩,
    by simpa using hqz⟩

private theorem dvd_of_mem_P {n z q : ℕ}
    (hq : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))) : q ∣ n :=
  Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)

private theorem ne_z_of_mem_P {n z q : ℕ}
    (hq : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))) : q ≠ z := by
  have := (Finset.mem_filter.mp hq).2
  simpa using this

private theorem odd_prime_small_mem {r : ℕ}
    (hr : r ∈ ({3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ)) :
    r.Prime ∧ r ≠ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide⟩

-- Universal kept-parent lower bound checker using pure modular arithmetic (no Nat.minFac).
private theorem kept_parent_ge {c z M exc : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (_hc5 : c ≠ 5)
    (hcz : c ≠ z)
    (hcheck : ∀ m ∈ Finset.Icc 1 M,
      let q := 2 * c * m - 1
      q = z ∨ q = 5 ∨ q = exc ∨
      (∃ d ∈ Finset.Icc 2 81, d < q ∧ d ∣ q) ∨
      5 ∣ m ∨ c ∣ m ∨
      ∃ r ∈ ({3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ),
        r ≠ z ∧ ((r < c ∧ r ∣ m) ∨ r * r ∣ m))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z) (hq5 : q ≠ 5) (hqe : q ≠ exc)
    (hcd : c ∣ q + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → r ∣ q + 1 → c ≤ r)
    (hno5 : ¬ 5 ∣ q + 1)
    (hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → ¬ r * r ∣ q + 1) :
    2 * c * (M + 1) - 1 ≤ q := by
  have h2d : 2 ∣ q + 1 := by
    rcases hq.eq_two_or_odd with h | h
    · exact absurd h hq2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd h2d hcd
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · omega
    · exact hpos
  by_contra! hlt
  have hmM : m ≤ M := by
    have : 2 * c * m < 2 * c * (M + 1) := by omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
  have hqeq : 2 * c * m - 1 = q := by omega
  have hres := hcheck m (Finset.mem_Icc.mpr ⟨hm1, hmM⟩)
  dsimp only at hres
  rw [hqeq] at hres
  rcases hres with rfl | rfl | rfl | ⟨d, hdI, hdlt, hdq⟩ | h5m | hcm | ⟨r, hrI, hrz, hrm⟩
  · exact hqz rfl
  · exact hq5 rfl
  · exact hqe rfl
  · have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hdI).1
    rcases hq.eq_one_or_self_of_dvd d hdq with rfl | rfl <;> omega
  · exact hno5 (hm.symm ▸ dvd_mul_of_dvd_right h5m (2 * c))
  · refine hnosq c hc hc2 hcz ?_
    obtain ⟨t, rfl⟩ := hcm
    exact ⟨2 * t, by rw [hm]; ring⟩
  · obtain ⟨hrp, hr2⟩ := odd_prime_small_mem hrI
    rcases hrm with ⟨hrlt, hrmd⟩ | hrr
    · have := hmin r hrp hr2 hrz (hm.symm ▸ dvd_mul_of_dvd_right hrmd (2 * c))
      omega
    · exact hnosq r hrp hr2 hrz (hm.symm ▸ dvd_mul_of_dvd_right hrr (2 * c))

-- Splitting a fiber {q : q + 1 = 2^k * u, k >= 1} at k <= K vs k >= K + 1.
private theorem fiber_split_bound {u K : ℕ} (hu : 3 ≤ u) (L S : Finset ℕ) (β : ℕ → ℚ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u)
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS : ∀ k ∈ Finset.Icc 1 K, (2 ^ k * u - 1).Prime → 2 ^ k * u - 1 ∈ S)
    (hS1 : ∀ q ∈ S, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ S, β q) * (((2 ^ K * u : ℕ) : ℚ) / (((2 ^ K * u : ℕ) : ℚ) - 2)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q + 1 ≤ 2 ^ K * u) β
  have hsmall : ∏ q ∈ L.filter (fun q => q + 1 ≤ 2 ^ K * u), β q ≤ ∏ q ∈ S, β q := by
    have hsub : L.filter (fun q => q + 1 ≤ 2 ^ K * u) ⊆ S := by
      intro q hq
      obtain ⟨hqL, hle⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqp, k, hk1, hke⟩ := hL q hqL
      have hkK : k ≤ K := by
        by_contra! hgt
        have hlt : 2 ^ K < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
        have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < u)
        omega
      have hqeq : 2 ^ k * u - 1 = q := by omega
      rw [← hqeq]
      exact hS k (Finset.mem_Icc.mpr ⟨hk1, hkK⟩) (hqeq.symm ▸ hqp)
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le) (fun q hq _ => hS1 q hq)
  have hbig : ∏ q ∈ L.filter (fun q => ¬ q + 1 ≤ 2 ^ K * u), β q ≤
      ((2 ^ K * u : ℕ) : ℚ) / (((2 ^ K * u : ℕ) : ℚ) - 2) := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q + 1 ≤ 2 ^ K * u), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q + 1 ≤ 2 ^ K * u), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    have huK : 3 ≤ 2 ^ K * u := by nlinarith
    refine hle.trans (fiber_bound huK _ (fun q hq => ?_))
    obtain ⟨hqL, hgt⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, k, hk1, hke⟩ := hL q hqL
    have hkK : K < k := by
      by_contra! hleK
      have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hleK)
      omega
    refine ⟨k - K, by omega, ?_⟩
    rw [hke, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← hsplit]
  refine mul_le_mul hsmall hbig
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)
    (Finset.prod_nonneg fun q hq => by linarith [hS1 q hq])

-- Splitting z-leaves (q + 1 = 2^k * z^j with j >= 1) into j = 1 (split at K) and j >= 2.
private theorem zleaves_split_j1 {z K : ℕ} (hz : z.Prime) (hz4 : 4 ≤ z) (Lz S : Finset ℕ)
    (β : ℕ → ℚ)
    (hLz : ∀ q ∈ Lz, q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hβ : ∀ q ∈ Lz, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS : ∀ k ∈ Finset.Icc 1 K, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS1 : ∀ q ∈ S, 1 ≤ β q) :
    ∏ q ∈ Lz, β q ≤ (∏ q ∈ S, β q) *
      (((2 ^ K * z : ℕ) : ℚ) / (((2 ^ K * z : ℕ) : ℚ) - 2)) *
      (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)) := by
  have hz2 : z ≠ 2 := by omega
  have hsplit := Finset.prod_filter_mul_prod_filter_not Lz (fun q => ¬ z ^ 2 ∣ q + 1) β
  have hj1 : ∏ q ∈ Lz.filter (fun q => ¬ z ^ 2 ∣ q + 1), β q ≤
      (∏ q ∈ S, β q) * (((2 ^ K * z : ℕ) : ℚ) / (((2 ^ K * z : ℕ) : ℚ) - 2)) := by
    refine fiber_split_bound (by omega) _ S β (fun q hq => ?_)
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1) hS hS1
    obtain ⟨hqL, hnsq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, _, k, j, hk1, hj1, he⟩ := hLz q hqL
    have hj : j = 1 := by
      by_contra hne
      exact hnsq (he.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow z (by omega : 2 ≤ j)) _)
    subst hj
    exact ⟨hqp, k, hk1, by simpa using he⟩
  have hj2 : ∏ q ∈ Lz.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
      ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) := by
    have hle : ∏ q ∈ Lz.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), β q ≤
        ∏ q ∈ Lz.filter (fun q => ¬ ¬ z ^ 2 ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)
        (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
    refine hle.trans (zleaf_bound hz4 2 (by decide) _ (fun q hq => ?_))
    obtain ⟨hqL, hsq⟩ := Finset.mem_filter.mp hq
    have hsq' : z ^ 2 ∣ q + 1 := not_not.mp hsq
    obtain ⟨_, _, k, j, hk1, hj1, he⟩ := hLz q hqL
    have hj2' : 2 ≤ j := by
      by_contra! hlt
      have hj : j = 1 := by omega
      subst hj
      rw [pow_one] at he
      have h2z : z ^ 2 ∣ 2 ^ k * z := he ▸ hsq'
      rw [pow_two] at h2z
      have hzd : z ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right hz.pos h2z
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hzd))
    exact ⟨k, j, hk1, hj2', he⟩
  rw [← hsplit]
  have hnn1 : (0 : ℚ) ≤ (∏ q ∈ S, β q) *
      (((2 ^ K * z : ℕ) : ℚ) / (((2 ^ K * z : ℕ) : ℚ) - 2)) := by
    have hS0 : (0 : ℚ) ≤ ∏ q ∈ S, β q := Finset.prod_nonneg fun q hq => by linarith [hS1 q hq]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    have h2 : (4 : ℚ) ≤ ((2 ^ K * z : ℕ) : ℚ) := by exact_mod_cast (show 4 ≤ 2 ^ K * z by nlinarith)
    exact mul_nonneg hS0 (div_nonneg (by linarith) (by linarith))
  exact mul_le_mul hj1 hj2
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le) hnn1

-- Corollary using the pure B-bound on S.
private theorem zleaves_split_j1_B {z K : ℕ} (hz : z.Prime) (hz4 : 4 ≤ z) (Lz S : Finset ℕ)
    (β : ℕ → ℚ)
    (hLz : ∀ q ∈ Lz, q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hβ : ∀ q ∈ Lz, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS : ∀ k ∈ Finset.Icc 1 K, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS2 : ∀ q ∈ S, 2 ≤ q) :
    ∏ q ∈ Lz, β q ≤ (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
      (((2 ^ K * z : ℕ) : ℚ) / (((2 ^ K * z : ℕ) : ℚ) - 2)) *
      (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)) := by
  have hle : ∏ q ∈ Lz, β q ≤ ∏ q ∈ Lz, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (hβ q hq).1.le) (fun q hq => (hβ q hq).2)
  refine hle.trans (zleaves_split_j1 hz hz4 Lz S (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hLz
    (fun q hq => by
      have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast (hLz q hq).1.two_le
      exact ⟨div_pos (by linarith) (by linarith), le_refl _⟩)
    hS (fun q hq => by
      have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hS2 q hq
      rw [le_div_iff₀ (by linarith)]
      linarith))

-- Common decomposition of the master_gen leaf product into Mersenne leaves and z-leaves.
private theorem leaf_decomp {z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (L : Finset ℕ) (β : ℕ → ℚ)
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ))
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (∀ q ∈ L.filter (fun q => z ∣ q + 1),
      q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) ∧
    ∏ q ∈ L, β q ≤ ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) *
      ∏ q ∈ L.filter (fun q => z ∣ q + 1), β q := by
  have hLz : ∀ q ∈ L.filter (fun q => z ∣ q + 1),
      q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq
    obtain ⟨hqL, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqp, hq2⟩ := hLp q hqL
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega)
      (fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd))
    have h2q : 2 ∣ q + 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · exact absurd h hq2
      · omega
    have hk1 : 1 ≤ k := by
      by_contra! hlt
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero, one_mul] at hkj
      have h2z : 2 ∣ z ^ j := hkj ▸ h2q
      exact hz2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp
        (Nat.prime_two.dvd_of_dvd_pow h2z)).symm
    have hj1 : 1 ≤ j := by
      by_contra! hlt
      have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have hz2k : z ∣ 2 ^ k := hkj ▸ hzq
      exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hz2k))
    exact ⟨hqp, hq2, k, j, hk1, hj1, hkj⟩
  refine ⟨hLz, ?_⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ∣ q + 1) β
  have hmers : ∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hLp q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => ?_) (fun q hq => hβ q (Finset.mem_filter.mp hq).1) h1
    obtain ⟨hqL, hnz⟩ := Finset.mem_filter.mp hq
    refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
    rw [Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)] at hcd
    exact hnz hcd
  have hfilt : L.filter (fun q => ¬ ¬ z ∣ q + 1) = L.filter (fun q => z ∣ q + 1) := by
    ext q; simp
  rw [hfilt] at hsplit
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_right hmers
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1.le)

private theorem small_z_contra {z : ℕ} (hz : z.Prime) (hz4 : 4 ≤ z)
    (Lz S : Finset ℕ) (β : ℕ → ℚ) (b7v : ℚ) (hb7 : 0 ≤ b7v)
    (hLz : ∀ q ∈ Lz, q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hβ : ∀ q ∈ Lz, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hS : ∀ k ∈ Finset.Icc 1 10, (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ S)
    (hS2 : ∀ q ∈ S, 2 ≤ q)
    (hbase : (2 : ℚ) ≤ (4097 / 4096) * (((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ)) *
      (((344 / 257) * b7v * (32 / 30) * (128 / 126) * (2048 / 2047)) * ∏ q ∈ Lz, β q))
    (hnum : (4097 / 4096) * (((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ)) *
      (((344 / 257) * b7v * (32 / 30) * (128 / 126) * (2048 / 2047)) *
        ((∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          (((2 ^ 10 * z : ℕ) : ℚ) / (((2 ^ 10 * z : ℕ) : ℚ) - 2)) *
          (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) < 2) : False := by
  have hLzB := zleaves_split_j1_B (K := 10) hz hz4 Lz S β hLz hβ hS hS2
  have hc1 : (0 : ℚ) ≤ (4097 / 4096) * (((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ)) :=
    mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hc2 : (0 : ℚ) ≤ (344 / 257) * b7v * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    positivity
  have hfin := hbase.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLzB hc2) hc1)
  linarith

-- Theorem 1: Any parentless prime p >= 257 with 3 | p + 1 kills a >= 12 for ALL 7 <= z.
set_option maxHeartbeats 800000 in
private theorem bound_of_large_three_parent {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
    (h5 : ¬ 5 ∣ n) (ha12 : 12 ≤ padicValNat 2 n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z) (hpn : p ∣ n)
    (hp257 : 257 ≤ p) (hp3 : 3 ∣ p + 1)
    (hpno : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n → ¬ p ∣ q + 1) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) hz2 hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have hK := prime_dvd_prime_pow (e := n.factorization z) hz
  obtain ⟨S1, _, S3, _, _, S6, _, _⟩ := facts hP hK E
  have h5nP : 5 ∉ P := fun h => h5 (dvd_of_mem_P h)
  have hno5 : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq h5q =>
    h5nP (S1 5 (by norm_num) (by decide) (by simp; omega) q hq h5q)
  have hpP : p ∈ P := mem_P_of_dvd hn0 hp hp2 hpz hpn
  have hm12 : 12 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact ha12
  have he2 : 2 ≤ n.factorization z := two_le_fact_of_sq_dvd hn0 hz ((hs z).mpr rfl).2.2
  let b7v : ℚ := if z = 7 then 1 else if z = 13 then (8 / 7) * (182 / 180)
    else (8 / 7) * ((14 / 13) * (104 / 102))
  let b13v : ℚ := if z = 13 then 1 else (14 / 13) * (104 / 102)
  let β : ℕ → ℚ := fun q =>
    if q = 3 then 344 / 257
    else if q = p then 1 + 1 / (p : ℚ)
    else if q = 7 then b7v
    else if q = 13 then b13v
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ3 : β 3 = 344 / 257 := by simp [β]
  have hβp : β p = 1 + 1 / (p : ℚ) := by simp [β, show p ≠ 3 by omega]
  have hβ7 : β 7 = b7v := by simp [β, show (7 : ℕ) ≠ p by omega]
  have hβ13 : β 13 = b13v := by simp [β, show (13 : ℕ) ≠ p by omega]
  have hβ31 : β 31 = 32 / 30 := by simp [β, show (31 : ℕ) ≠ p by omega]; norm_num
  have hβ127 : β 127 = 128 / 126 := by simp [β, show (127 : ℕ) ≠ p by omega]; norm_num
  have hβB : ∀ q : ℕ, q ≠ 3 → q ≠ p → q ≠ 7 → q ≠ 13 →
      β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q h3 hqp hq7 hq13 => by
    simp [β, h3, hqp, hq7, hq13]
  have hB : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    have hqz : q ≠ z := ne_z_of_mem_P hq
    by_cases h3 : q = 3
    · subst h3; rw [hβ3]; norm_num
    by_cases hqp : q = p
    · subst hqp; rw [hβp]; exact ⟨le_refl _, one_add_le_B hp.two_le⟩
    by_cases hq7 : q = 7
    · subst hq7; rw [hβ7]; dsimp only [b7v]
      rw [if_neg hqz.symm]; split_ifs <;> norm_num
    by_cases hq13 : q = 13
    · subst hq13; rw [hβ13]; dsimp only [b13v]
      rw [if_neg hqz.symm]; norm_num
    · rw [hβB q h3 hqp hq7 hq13]
      exact ⟨one_add_le_B (hP q hq).1.two_le, le_refl _⟩
  have h4 : ∀ q ∈ P, ∀ c ∈ P, c ∣ q + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({z} : Finset ℕ) → r ∣ q + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β q ≤ β c := by
    intro q hq c hc hcd hmin hne
    have hqp := (hP q hq).1
    have hq2 := (hP q hq).2
    have hqz := ne_z_of_mem_P hq
    have hq5 : q ≠ 5 := fun h => h5nP (h ▸ hq)
    by_cases hc3 : c = 3
    · subst hc3
      have hqp_eq : q = p := S3 3 (by norm_num) (by decide) (by simp; omega) q hq p hpP hcd hp3
      subst hqp_eq
      rw [hβp, hβ3]
      have hpq : (257 : ℚ) ≤ q := by exact_mod_cast hp257
      have hinv : 1 / (q : ℚ) ≤ 1 / 257 := one_div_le_one_div_of_le (by norm_num) hpq
      have h43 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      rw [h43]
      linarith
    by_cases hcp : c = p
    · subst hcp
      exact absurd hcd (hpno q hqp hq2 hqz (dvd_of_mem_P hq))
    by_cases hc7 : c = 7
    · subst hc7
      have hz7 : z ≠ 7 := (ne_z_of_mem_P hc).symm
      rw [hβ7]; dsimp only [b7v]; rw [if_neg hz7]
      by_cases hz13 : z = 13
      · subst hz13
        rw [if_pos rfl]
        have hq181 : 181 ≤ q := by
          have := kept_parent_ge (c := 7) (z := 13) (M := 12) (exc := 0) (by norm_num) (by decide)
            (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd
            (fun r hr hr2 hrz hrd => hmin r hr hr2 (by simpa using hrz) hrd) (hno5 q hq)
            (fun r hr hr2 hrz => S6 r hr hr2 (by simpa using hrz) q hq)
          omega
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hq181)
        norm_num at hBq ⊢; linarith
      · rw [if_neg hz13]
        by_cases hq13 : q = 13
        · subst hq13; rw [hβ13]; dsimp only [b13v]; rw [if_neg hz13]; norm_num
        · have h2d : 2 ∣ q + 1 := by
            rcases hqp.eq_two_or_odd with h | h
            · exact absurd h hq2
            · omega
          have h14 : 14 ∣ q + 1 :=
            ((Nat.coprime_primes Nat.prime_two (by norm_num)).mpr (by decide)).mul_dvd_of_dvd_of_dvd h2d hcd
          have hq27 : 27 ≤ q := by obtain ⟨m, hm⟩ := h14; omega
          have hBq := (hB q hq).2.trans (B_anti (by norm_num) hq27)
          norm_num at hBq ⊢; linarith
    by_cases hc13 : c = 13
    · subst hc13
      have hz13 : z ≠ 13 := (ne_z_of_mem_P hc).symm
      rw [hβ13]; dsimp only [b13v]; rw [if_neg hz13]
      have h2d : 2 ∣ q + 1 := by
        rcases hqp.eq_two_or_odd with h | h
        · exact absurd h hq2
        · omega
      have h26 : 26 ∣ q + 1 :=
        ((Nat.coprime_primes Nat.prime_two (by norm_num)).mpr (by decide)).mul_dvd_of_dvd_of_dvd h2d hcd
      have hq103 : 103 ≤ q := by
        obtain ⟨m, hm⟩ := h26
        by_contra! hlt
        have hqcases : q = 25 ∨ q = 51 ∨ q = 77 := by omega
        rcases hqcases with rfl | rfl | rfl <;> norm_num at hqp
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hq103)
      norm_num at hBq ⊢; linarith
    · exact absurd (hβB c hc3 hcp hc7 hc13) hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {z}) hP hK (pow_pos hz.pos _) E β hB h4
  have hβL : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (Nat.cast_nonneg q))).trans_le
      (hB q (hLP hq)).1, (hB q (hLP hq)).2⟩
  have h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    rw [hβ3, hβ7, hβ31, hβ127]; dsimp only [b7v]
    refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
    split_ifs <;> norm_num
  obtain ⟨hLz, hprod⟩ := leaf_decomp hz hz2 L β (fun q hq => hP q (hLP hq)) hLleaf hβL h1
  set Lz := L.filter (fun q => z ∣ q + 1)
  have h2pow : (1 : ℚ) + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 4097 / 4096 := by
    have := one_add_inv_two_pow_le hm12; norm_num at this ⊢; linarith
  have hzpow : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      ((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ) := one_add_div_pow_le (by omega) he2
  have hbase : (2 : ℚ) ≤ (4097 / 4096) * (((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ)) *
      (((344 / 257) * b7v * (32 / 30) * (128 / 126) * (2048 / 2047)) * ∏ q ∈ Lz, β q) := by
    have hnnL : (0 : ℚ) ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hβL q hq).1.le
    have hnnz : (0 : ℚ) ≤ ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hm1 : (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
        (((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ)) ≤
        (4097 / 4096) * (((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ)) :=
      mul_le_mul h2pow hzpow hnnz (by norm_num)
    rw [hβ3, hβ7, hβ31, hβ127] at hprod
    refine hmain.trans (mul_le_mul hm1 hprod hnnL ?_)
    exact mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  by_cases hz29 : 29 ≤ z
  · have hb7le : b7v ≤ (8 / 7) * ((14 / 13) * (104 / 102)) := by
      dsimp only [b7v]; rw [if_neg (by omega), if_neg (by omega)]
    have hLzB := zleaves_split_j1_B (K := 0) hz (by omega) Lz ∅ β hLz
      (fun q hq => hβL q (Finset.mem_filter.mp hq).1) (fun k hk _ => by simp only [Finset.mem_Icc] at hk; omega) (by simp)
    simp only [Finset.prod_empty, one_mul, pow_zero] at hLzB
    have hzq : (29 : ℚ) ≤ z := by exact_mod_cast hz29
    have hzf1 : ((1 + z ^ 2 : ℕ) : ℚ) / ((z ^ 2 : ℕ) : ℚ) ≤ 842 / 841 := by
      push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hzf2 : ((z : ℚ) / ((z : ℚ) - 2)) ≤ 29 / 27 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hzf3 : ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) ≤ 841 / 838 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    have hLz29 : ∏ q ∈ Lz, β q ≤ (29 / 27) * (841 / 838) := by
      refine hLzB.trans (mul_le_mul hzf2 hzf3 (div_nonneg (by positivity) (by nlinarith)) (by norm_num))
    have hnn_b7 : (0 : ℚ) ≤ (344 / 257) * b7v * (32 / 30) * (128 / 126) * (2048 / 2047) := by
      dsimp only [b7v]; split_ifs <;> norm_num
    have hfin : (2 : ℚ) ≤ (4097 / 4096) * (842 / 841) *
        (((344 / 257) * ((8 / 7) * ((14 / 13) * (104 / 102))) * (32 / 30) * (128 / 126) * (2048 / 2047)) *
          ((29 / 27) * (841 / 838))) := by
      refine hbase.trans (mul_le_mul (mul_le_mul_of_nonneg_left hzf1 (by norm_num))
        (mul_le_mul (by linarith) hLz29
          (Finset.prod_nonneg fun q hq => (hβL q (Finset.mem_filter.mp hq).1).1.le) (by norm_num))
        (mul_nonneg hnn_b7 (Finset.prod_nonneg fun q hq => (hβL q (Finset.mem_filter.mp hq).1).1.le))
        (by norm_num))
    norm_num at hfin
  · have hzc : z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 := by
      have hzlt : z < 29 := by omega
      interval_cases z <;> first | omega | (norm_num at hz)
    have hβLz : ∀ q ∈ Lz, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
      fun q hq => hβL q (Finset.mem_filter.mp hq).1
    rcases hzc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_z_contra hz (by decide) Lz {13, 223, 3583} β b7v (by dsimp only [b7v]; norm_num) hLz hβLz
        (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
        (by decide) hbase (by dsimp only [b7v]; norm_num)
    · exact small_z_contra hz (by decide) Lz {43} β b7v (by dsimp only [b7v]; norm_num) hLz hβLz
        (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
        (by decide) hbase (by dsimp only [b7v]; norm_num)
    · exact small_z_contra hz (by decide) Lz {103, 1663} β b7v (by dsimp only [b7v]; norm_num) hLz hβLz
        (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
        (by decide) hbase (by dsimp only [b7v]; norm_num)
    · exact small_z_contra hz (by decide) Lz {67, 271, 1087} β b7v (by dsimp only [b7v]; norm_num) hLz hβLz
        (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
        (by decide) hbase (by dsimp only [b7v]; norm_num)
    · exact small_z_contra hz (by decide) Lz {37, 151, 607} β b7v (by dsimp only [b7v]; norm_num) hLz hβLz
        (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
        (by decide) hbase (by dsimp only [b7v]; norm_num)
    · exact small_z_contra hz (by decide) Lz {367, 1471} β b7v (by dsimp only [b7v]; norm_num) hLz hβLz
        (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
        (by decide) hbase (by dsimp only [b7v]; norm_num)

-- Theorem 2: Complete elimination of z = 257 with not 5 | n and a >= 24.
private theorem z_eq_257_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 257)
    (h5 : ¬ 5 ∣ n) (ha24 : 24 ≤ padicValNat 2 n) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) (by decide) hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have hK := prime_dvd_prime_pow (e := n.factorization 257) hz
  obtain ⟨S1, _, _, _, _, S6, _, _⟩ := facts hP hK E
  have h5nP : 5 ∉ P := fun h => h5 (dvd_of_mem_P h)
  have hno5 : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq h5q =>
    h5nP (S1 5 (by norm_num) (by decide) (by decide) q hq h5q)
  have hm24 : 24 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact ha24
  have he2 : 2 ≤ n.factorization 257 := two_le_fact_of_sq_dvd hn0 hz ((hs 257).mpr rfl).2.2
  let v43 : ℚ := (44 / 43) * (1118 / 1116)
  let v11 : ℚ := (12 / 11) * v43
  let v3 : ℚ := (4 / 3) * v11
  let v103 : ℚ := (104 / 103) * (824 / 822)
  let v13 : ℚ := (14 / 13) * v103
  let v7 : ℚ := (8 / 7) * v13
  let v61 : ℚ := (62 / 61) * (488 / 486)
  let v31 : ℚ := (32 / 31) * v61
  let v127 : ℚ := (128 / 127) * (1270 / 1268)
  let β : ℕ → ℚ := fun q =>
    if q = 3 then v3
    else if q = 11 then v11
    else if q = 43 then v43
    else if q = 7 then v7
    else if q = 13 then v13
    else if q = 103 then v103
    else if q = 31 then v31
    else if q = 61 then v61
    else if q = 127 then v127
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hB : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    by_cases h3 : q = 3; · subst h3; simp [β, v3, v11, v43]; norm_num
    by_cases h11 : q = 11; · subst h11; simp [β, v11, v43]; norm_num
    by_cases h43 : q = 43; · subst h43; simp [β, v43]; norm_num
    by_cases h7 : q = 7; · subst h7; simp [β, v7, v13, v103]; norm_num
    by_cases h13 : q = 13; · subst h13; simp [β, v13, v103]; norm_num
    by_cases h103 : q = 103; · subst h103; simp [β, v103]; norm_num
    by_cases h31 : q = 31; · subst h31; simp [β, v31, v61]; norm_num
    by_cases h61 : q = 61; · subst h61; simp [β, v61]; norm_num
    by_cases h127 : q = 127; · subst h127; simp [β, v127]; norm_num
    simp only [β, h3, h11, h43, h7, h13, h103, h31, h61, h127, ↓reduceIte]
    exact ⟨one_add_le_B (hP q hq).1.two_le, le_refl _⟩
  have h4 : ∀ q ∈ P, ∀ c ∈ P, c ∣ q + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({257} : Finset ℕ) → r ∣ q + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β q ≤ β c := by
    intro q hq c hc hcd hmin hne
    have hqp := (hP q hq).1
    have hq2 := (hP q hq).2
    have hqz := ne_z_of_mem_P hq
    have hq5 : q ≠ 5 := fun h => h5nP (h ▸ hq)
    have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ q + 1 → c ≤ r :=
      fun r hr hr2 hrz hrd => hmin r hr hr2 (by simpa using hrz) hrd
    have hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → ¬ r * r ∣ q + 1 :=
      fun r hr hr2 hrz => S6 r hr hr2 (by simpa using hrz) q hq
    by_cases hc3 : c = 3
    · subst hc3
      rw [show β 3 = v3 by simp [β]]
      by_cases hq11 : q = 11
      · subst hq11; rw [show β 11 = v11 by simp [β]]; dsimp only [v3, v11, v43]; norm_num
      · have hqge : 23 ≤ q := kept_parent_ge (c := 3) (z := 257) (M := 3) (exc := 11)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq11 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        dsimp only [v3, v11, v43]; norm_num at hBq ⊢; linarith
    by_cases hc11 : c = 11
    · subst hc11
      rw [show β 11 = v11 by simp [β]]
      by_cases hq43 : q = 43
      · subst hq43; rw [show β 43 = v43 by simp [β]]; dsimp only [v11, v43]; norm_num
      · have hqge : 87 ≤ q := kept_parent_ge (c := 11) (z := 257) (M := 3) (exc := 43)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq43 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        dsimp only [v11, v43]; norm_num at hBq ⊢; linarith
    by_cases hc43 : c = 43
    · subst hc43
      rw [show β 43 = v43 by simp [β]]
      have hqge : 1117 ≤ q := kept_parent_ge (c := 43) (z := 257) (M := 12) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      dsimp only [v43]; norm_num at hBq ⊢; linarith
    by_cases hc7 : c = 7
    · subst hc7
      rw [show β 7 = v7 by simp [β]]
      by_cases hq13 : q = 13
      · subst hq13; rw [show β 13 = v13 by simp [β]]; dsimp only [v7, v13, v103]; norm_num
      · have hqge : 27 ≤ q := kept_parent_ge (c := 7) (z := 257) (M := 1) (exc := 13)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq13 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        dsimp only [v7, v13, v103]; norm_num at hBq ⊢; linarith
    by_cases hc13 : c = 13
    · subst hc13
      rw [show β 13 = v13 by simp [β]]
      by_cases hq103 : q = 103
      · subst hq103; rw [show β 103 = v103 by simp [β]]; dsimp only [v13, v103]; norm_num
      · have hqge : 259 ≤ q := kept_parent_ge (c := 13) (z := 257) (M := 9) (exc := 103)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq103 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        dsimp only [v13, v103]; norm_num at hBq ⊢; linarith
    by_cases hc103 : c = 103
    · subst hc103
      rw [show β 103 = v103 by simp [β]]
      have hqge : 823 ≤ q := kept_parent_ge (c := 103) (z := 257) (M := 3) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      dsimp only [v103]; norm_num at hBq ⊢; linarith
    by_cases hc31 : c = 31
    · subst hc31
      rw [show β 31 = v31 by simp [β]]
      by_cases hq61 : q = 61
      · subst hq61; rw [show β 61 = v61 by simp [β]]; dsimp only [v31, v61]; norm_num
      · have hqge : 123 ≤ q := kept_parent_ge (c := 31) (z := 257) (M := 1) (exc := 61)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq61 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        dsimp only [v31, v61]; norm_num at hBq ⊢; linarith
    by_cases hc61 : c = 61
    · subst hc61
      rw [show β 61 = v61 by simp [β]]
      have hqge : 487 ≤ q := kept_parent_ge (c := 61) (z := 257) (M := 3) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      dsimp only [v61]; norm_num at hBq ⊢; linarith
    by_cases hc127 : c = 127
    · subst hc127
      rw [show β 127 = v127 by simp [β]]
      have hqge : 1269 ≤ q := kept_parent_ge (c := 127) (z := 257) (M := 4) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      dsimp only [v127]; norm_num at hBq ⊢; linarith
    exact absurd (by simp [β, hc3, hc11, hc43, hc7, hc13, hc103, hc31, hc61, hc127]) hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {257}) hP hK (pow_pos hz.pos _) E β hB h4
  have hβL : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (Nat.cast_nonneg q))).trans_le
      (hB q (hLP hq)).1, (hB q (hLP hq)).2⟩
  have h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127 := by
    simp [β, v3, v11, v43, v7, v13, v103, v31, v61, v127]; norm_num
  obtain ⟨hLz, hprod⟩ := leaf_decomp hz (by decide) L β (fun q hq => hP q (hLP hq)) hLleaf hβL h1
  set Lz := L.filter (fun q => 257 ∣ q + 1)
  have hLzB := zleaves_split_j1_B (K := 0) hz (by decide) Lz ∅ β hLz
    (fun q hq => hβL q (Finset.mem_filter.mp hq).1) (fun k hk _ => by simp only [Finset.mem_Icc] at hk; omega) (by simp)
  have h2pow : (1 : ℚ) + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 + 1 / (2 : ℚ) ^ 24 :=
    one_add_inv_two_pow_le hm24
  have hzpow : ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) / ((257 ^ n.factorization 257 : ℕ) : ℚ) ≤
      ((1 + 257 ^ 2 : ℕ) : ℚ) / ((257 ^ 2 : ℕ) : ℚ) := one_add_div_pow_le (by decide) he2
  have hnnL : (0 : ℚ) ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hβL q hq).1.le
  have hnnz : (0 : ℚ) ≤ ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) / ((257 ^ n.factorization 257 : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod' : ∏ q ∈ L, β q ≤ ((v3 * v7 * v31 * v127) * (2048 / 2047)) *
      (((257 : ℚ) / (257 - 2)) * (((257 : ℚ) ^ 2) / ((257 : ℚ) ^ 2 - 3))) := by
    simp only [β, ↓reduceIte, show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 11 by decide,
      show (7 : ℕ) ≠ 43 by decide, show (31 : ℕ) ≠ 3 by decide, show (31 : ℕ) ≠ 11 by decide,
      show (31 : ℕ) ≠ 43 by decide, show (31 : ℕ) ≠ 7 by decide, show (31 : ℕ) ≠ 13 by decide,
      show (31 : ℕ) ≠ 103 by decide, show (127 : ℕ) ≠ 3 by decide, show (127 : ℕ) ≠ 11 by decide,
      show (127 : ℕ) ≠ 43 by decide, show (127 : ℕ) ≠ 7 by decide, show (127 : ℕ) ≠ 13 by decide,
      show (127 : ℕ) ≠ 103 by decide, show (127 : ℕ) ≠ 31 by decide, show (127 : ℕ) ≠ 61 by decide] at hprod
    simp only [Finset.prod_empty, one_mul, pow_zero, Nat.cast_ofNat] at hLzB
    have hc : (0 : ℚ) ≤ (v3 * v7 * v31 * v127) * (2048 / 2047) := by
      dsimp only [v3, v11, v43, v7, v13, v103, v31, v61, v127]; norm_num
    exact hprod.trans (mul_le_mul_of_nonneg_left hLzB hc)
  have hfin := hmain.trans (mul_le_mul (mul_le_mul h2pow hzpow hnnz (by norm_num)) hprod' hnnL (by norm_num))
  dsimp only [v3, v11, v43, v7, v13, v103, v31, v61, v127] at hfin
  norm_num at hfin

-- Theorem 3a: For z = 17, not 5 | n, a % 8 = 4: not 12 | a.
private theorem z17_not_dvd_12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (ha8 : padicValNat 2 n % 8 = 4) : ¬ 12 ∣ padicValNat 2 n := by
  intro h12
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) (by decide) hsimple
  have hK := prime_dvd_prime_pow (e := n.factorization 17) hz
  obtain ⟨_, S2, _, _, _, S6, _, _⟩ := facts hP hK E
  have hr : n.factorization 2 % (2 * 12) = 12 := by
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have h241 : 241 ∣ 2 ^ n.factorization 2 + 1 :=
    (show 241 ∣ 2 ^ 12 + 1 by decide).trans (pow_add_one_dvd_of_odd_mul hr)
  have h241P := S2 241 (by norm_num) (by decide) (by decide) h241
  exact S6 11 (by norm_num) (by decide) (by decide) 241 h241P (by decide)

-- Theorem 3b: For z = 17, not 5 | n, 12 <= a: 256 | n.factorization 17.
private theorem z17_div_256 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (h5 : ¬ 5 ∣ n) (ha12 : 12 ≤ padicValNat 2 n) : 256 ∣ n.factorization 17 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) (by decide) hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have hK := prime_dvd_prime_pow (e := n.factorization 17) hz
  obtain ⟨S1, _, _, _, _, S6, S7, S8⟩ := facts hP hK E
  have h5nP : 5 ∉ P := fun h => h5 (dvd_of_mem_P h)
  set e := n.factorization 17
  have h2 : e % 2 = 0 := by
    by_contra hne
    have hD := (show 3 * 3 ∣ 17 ^ 1 + 1 by decide).trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 1) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    exact S_sq hP hK E (c := 3) (by norm_num) (by decide) (by decide) ((hD.mul_left _).mul_right _)
  have h4 : e % 4 = 0 := by
    by_contra hne
    have hD := (show 5 ∣ 17 ^ 2 + 1 by decide).trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 2) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    exact h5nP (S7 5 (by norm_num) (by decide) (by decide) hD)
  have h8 : e % 8 = 0 := by
    by_contra hne
    have hD := (show 41761 ∣ 17 ^ 4 + 1 by decide).trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 4) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    have h1 := S7 41761 (by norm_num) (by decide) (by decide) hD
    have h19 := S1 19 (by norm_num) (by decide) (by decide) 41761 h1 (by decide)
    exact h5nP (S1 5 (by norm_num) (by decide) (by decide) 19 h19 (by decide))
  have h16 : e % 16 = 0 := by
    by_contra hne
    have hfac : 18913 ∣ 17 ^ 8 + 1 := dvd_pow_two_add_one (b := 17) (p := 18913) (k := 3) (by decide) (by decide)
    have hD := hfac.trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 8) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    have h1 := S7 18913 (by norm_num) (by decide) (by decide) hD
    exact S6 7 (by norm_num) (by decide) (by decide) 18913 h1 (by decide)
  have h32 : e % 32 = 0 := by
    by_contra hne
    have hfac : 257 ∣ 17 ^ 16 + 1 := dvd_pow_two_add_one (b := 17) (p := 257) (k := 4) (by decide) (by decide)
    have hD := hfac.trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 16) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    have h257P := S7 257 (by norm_num) (by decide) (by decide) hD
    exact bound_of_large_three_parent hn hz (by decide) hs h5 ha12 (by norm_num) (by decide)
      (by decide) (dvd_of_mem_P h257P) (by decide) (by decide)
      (fun q hq hq2 hqz hqn => S8 257 (by norm_num) (by decide) (by decide) hD q
        (mem_P_of_dvd hn0 hq hq2 hqz hqn))
  have h64 : e % 64 = 0 := by
    by_contra hne
    have hfac : 1409 ∣ 17 ^ 32 + 1 := dvd_pow_two_add_one (b := 17) (p := 1409) (k := 5) (by decide) (by decide)
    have hD := hfac.trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 32) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    have h1 := S7 1409 (by norm_num) (by decide) (by decide) hD
    exact h5nP (S1 5 (by norm_num) (by decide) (by decide) 1409 h1 (by decide))
  have h128 : e % 128 = 0 := by
    by_contra hne
    have hfac : 769 ∣ 17 ^ 64 + 1 := dvd_pow_two_add_one (b := 17) (p := 769) (k := 6) (by decide) (by decide)
    have hD := hfac.trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 64) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    have h1 := S7 769 (by norm_num) (by decide) (by decide) hD
    exact h5nP (S1 5 (by norm_num) (by decide) (by decide) 769 h1 (by decide))
  have h256 : e % 256 = 0 := by
    by_contra hne
    have hfac : 3329 ∣ 17 ^ 128 + 1 := dvd_pow_two_add_one (b := 17) (p := 3329) (k := 7) (by decide) (by decide)
    have hD := hfac.trans (pow_add_one_dvd_of_odd_mul (b := 17) (d := 128) (e := e) (by omega))
    rw [Nat.add_comm] at hD
    have h1 := S7 3329 (by norm_num) (by decide) (by decide) hD
    exact h5nP (S1 5 (by norm_num) (by decide) (by decide) 3329 h1 (by decide))
  exact Nat.dvd_of_mod_eq_zero h256

-- Theorem 3c: Parametrized Graham weight inequality for z = 17, not 5 | n, a >= 20, e >= 16.
private theorem z17_weight_master {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (h5 : ¬ 5 ∣ n) (ha20 : 20 ≤ padicValNat 2 n) (he16 : 16 ≤ n.factorization 17)
    (b3 b11 b43 b7 b13 b103 b31 b61 b127 b67 b271 b1087 : ℚ)
    (h1 : 1 ≤ b3 ∧ 1 ≤ b7 ∧ 1 ≤ b31 ∧ 1 ≤ b127 ∧ 1 ≤ b67 ∧ 1 ≤ b271 ∧ 1 ≤ b1087)
    (hB3 : 3 ∣ n → 4 / 3 ≤ b3 ∧ b3 ≤ 2)
    (hB11 : 11 ∣ n → 12 / 11 ≤ b11 ∧ b11 ≤ 12 / 10)
    (hB43 : 43 ∣ n → 44 / 43 ≤ b43 ∧ b43 ≤ 44 / 42)
    (hB7 : 7 ∣ n → 8 / 7 ≤ b7 ∧ b7 ≤ 8 / 6)
    (hB13 : 13 ∣ n → 14 / 13 ≤ b13 ∧ b13 ≤ 14 / 12)
    (hB103 : 103 ∣ n → 104 / 103 ≤ b103 ∧ b103 ≤ 104 / 102)
    (hB31 : 31 ∣ n → 32 / 31 ≤ b31 ∧ b31 ≤ 32 / 30)
    (hB61 : 61 ∣ n → 62 / 61 ≤ b61 ∧ b61 ≤ 62 / 60)
    (hB127 : 127 ∣ n → 128 / 127 ≤ b127 ∧ b127 ≤ 128 / 126)
    (hB67 : 67 ∣ n → 68 / 67 ≤ b67 ∧ b67 ≤ 68 / 66)
    (hB271 : 271 ∣ n → 272 / 271 ≤ b271 ∧ b271 ≤ 272 / 270)
    (hB1087 : 1087 ∣ n → 1088 / 1087 ≤ b1087 ∧ b1087 ≤ 1088 / 1086)
    (hS3 : 3 ∣ n → (11 ∣ n → 4 / 3 * b11 ≤ b3) ∧ 4 / 3 * (24 / 22) ≤ b3)
    (hS11 : 11 ∣ n → (43 ∣ n → 12 / 11 * b43 ≤ b11) ∧ 12 / 11 * (374 / 372) ≤ b11)
    (hS43 : 43 ∣ n → 44 / 43 * (5504 / 5502) ≤ b43)
    (hS7 : 7 ∣ n → (13 ∣ n → 8 / 7 * b13 ≤ b7) ∧ 8 / 7 * (182 / 180) ≤ b7)
    (hS13 : 13 ∣ n → (103 ∣ n → 14 / 13 * b103 ≤ b13) ∧ 14 / 13 * (884 / 882) ≤ b13)
    (hS103 : 103 ∣ n → 104 / 103 * (824 / 822) ≤ b103)
    (hS31 : 31 ∣ n → (61 ∣ n → 32 / 31 * b61 ≤ b31) ∧ 32 / 31 * (992 / 990) ≤ b31)
    (hS61 : 61 ∣ n → 62 / 61 * (488 / 486) ≤ b61)
    (hS127 : 127 ∣ n → 128 / 127 * (2794 / 2792) ≤ b127)
    (hS67 : 67 ∣ n → 68 / 67 * (2144 / 2142) ≤ b67)
    (hS271 : 271 ∣ n → b271 = 272 / 270)
    (hS1087 : 1087 ∣ n → 1088 / 1087 * (6522 / 6520) ≤ b1087) :
    (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 16 : ℕ) : ℚ) / ((17 ^ 16 : ℕ) : ℚ)) *
      (((b3 * b7 * b31 * b127) * (2048 / 2047)) *
        (((b67 * b271 * b1087) * (17408 / 17406)) *
          (((578 / 576) * (2312 / 2310) * (73984 / 73982)) * (4913 / 4910)))) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 17 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) (by decide) hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have hK := prime_dvd_prime_pow (e := n.factorization 17) hz
  obtain ⟨S1, _, _, _, _, S6, _, _⟩ := facts hP hK E
  have h5nP : 5 ∉ P := fun h => h5 (dvd_of_mem_P h)
  have hno5 : ∀ q ∈ P, ¬ 5 ∣ q + 1 := fun q hq h5q =>
    h5nP (S1 5 (by norm_num) (by decide) (by decide) q hq h5q)
  have hm20 : 20 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; exact ha20
  let β : ℕ → ℚ := fun q =>
    if q = 3 then b3
    else if q = 11 then b11
    else if q = 43 then b43
    else if q = 7 then b7
    else if q = 13 then b13
    else if q = 103 then b103
    else if q = 31 then b31
    else if q = 61 then b61
    else if q = 127 then b127
    else if q = 67 then b67
    else if q = 271 then b271
    else if q = 1087 then b1087
    else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hB : ∀ q ∈ P, 1 + 1 / (q : ℚ) ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    have hqn : q ∣ n := dvd_of_mem_P hq
    by_cases h3 : q = 3; · subst h3; simp only [β, ↓reduceIte]; have := hB3 hqn; norm_num at this ⊢; exact this
    by_cases h11 : q = 11; · subst h11; simp only [β, h3, ↓reduceIte]; have := hB11 hqn; norm_num at this ⊢; exact this
    by_cases h43 : q = 43; · subst h43; simp only [β, h3, h11, ↓reduceIte]; have := hB43 hqn; norm_num at this ⊢; exact this
    by_cases h7 : q = 7; · subst h7; simp only [β, h3, h11, h43, ↓reduceIte]; have := hB7 hqn; norm_num at this ⊢; exact this
    by_cases h13 : q = 13; · subst h13; simp only [β, h3, h11, h43, h7, ↓reduceIte]; have := hB13 hqn; norm_num at this ⊢; exact this
    by_cases h103 : q = 103; · subst h103; simp only [β, h3, h11, h43, h7, h13, ↓reduceIte]; have := hB103 hqn; norm_num at this ⊢; exact this
    by_cases h31 : q = 31; · subst h31; simp only [β, h3, h11, h43, h7, h13, h103, ↓reduceIte]; have := hB31 hqn; norm_num at this ⊢; exact this
    by_cases h61 : q = 61; · subst h61; simp only [β, h3, h11, h43, h7, h13, h103, h31, ↓reduceIte]; have := hB61 hqn; norm_num at this ⊢; exact this
    by_cases h127 : q = 127; · subst h127; simp only [β, h3, h11, h43, h7, h13, h103, h31, h61, ↓reduceIte]; have := hB127 hqn; norm_num at this ⊢; exact this
    by_cases h67 : q = 67; · subst h67; simp only [β, h3, h11, h43, h7, h13, h103, h31, h61, h127, ↓reduceIte]; have := hB67 hqn; norm_num at this ⊢; exact this
    by_cases h271 : q = 271; · subst h271; simp only [β, h3, h11, h43, h7, h13, h103, h31, h61, h127, h67, ↓reduceIte]; have := hB271 hqn; norm_num at this ⊢; exact this
    by_cases h1087 : q = 1087; · subst h1087; simp only [β, h3, h11, h43, h7, h13, h103, h31, h61, h127, h67, h271, ↓reduceIte]; have := hB1087 hqn; norm_num at this ⊢; exact this
    simp only [β, h3, h11, h43, h7, h13, h103, h31, h61, h127, h67, h271, h1087, ↓reduceIte]
    exact ⟨one_add_le_B (hP q hq).1.two_le, le_refl _⟩
  have h4 : ∀ q ∈ P, ∀ c ∈ P, c ∣ q + 1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({17} : Finset ℕ) → r ∣ q + 1 → c ≤ r) →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β q ≤ β c := by
    intro q hq c hc hcd hmin hne
    have hqp := (hP q hq).1
    have hq2 := (hP q hq).2
    have hqz := ne_z_of_mem_P hq
    have hq5 : q ≠ 5 := fun h => h5nP (h ▸ hq)
    have hcn : c ∣ n := dvd_of_mem_P hc
    have hqn : q ∣ n := dvd_of_mem_P hq
    have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ q + 1 → c ≤ r :=
      fun r hr hr2 hrz hrd => hmin r hr hr2 (by simpa using hrz) hrd
    have hnosq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ¬ r * r ∣ q + 1 :=
      fun r hr hr2 hrz => S6 r hr hr2 (by simpa using hrz) q hq
    by_cases hc3 : c = 3
    · subst hc3
      rw [show β 3 = b3 by simp [β]]
      by_cases hq11 : q = 11
      · subst hq11; rw [show β 11 = b11 by simp [β]]; have := (hS3 hcn).1 hqn; norm_num at this ⊢; exact this
      · have hqge : 23 ≤ q := kept_parent_ge (c := 3) (z := 17) (M := 3) (exc := 11)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq11 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        have := (hS3 hcn).2; norm_num at hBq this ⊢; linarith
    by_cases hc11 : c = 11
    · subst hc11
      rw [show β 11 = b11 by simp [β]]
      by_cases hq43 : q = 43
      · subst hq43; rw [show β 43 = b43 by simp [β]]; have := (hS11 hcn).1 hqn; norm_num at this ⊢; exact this
      · have hqge : 373 ≤ q := kept_parent_ge (c := 11) (z := 17) (M := 16) (exc := 43)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq43 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        have := (hS11 hcn).2; norm_num at hBq this ⊢; linarith
    by_cases hc43 : c = 43
    · subst hc43
      rw [show β 43 = b43 by simp [β]]
      have hqge : 5503 ≤ q := kept_parent_ge (c := 43) (z := 17) (M := 63) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      have := hS43 hcn; norm_num at hBq this ⊢; linarith
    by_cases hc7 : c = 7
    · subst hc7
      rw [show β 7 = b7 by simp [β]]
      by_cases hq13 : q = 13
      · subst hq13; rw [show β 13 = b13 by simp [β]]; have := (hS7 hcn).1 hqn; norm_num at this ⊢; exact this
      · have hqge : 181 ≤ q := kept_parent_ge (c := 7) (z := 17) (M := 12) (exc := 13)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq13 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        have := (hS7 hcn).2; norm_num at hBq this ⊢; linarith
    by_cases hc13 : c = 13
    · subst hc13
      rw [show β 13 = b13 by simp [β]]
      by_cases hq103 : q = 103
      · subst hq103; rw [show β 103 = b103 by simp [β]]; have := (hS13 hcn).1 hqn; norm_num at this ⊢; exact this
      · have hqge : 883 ≤ q := kept_parent_ge (c := 13) (z := 17) (M := 33) (exc := 103)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq103 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        have := (hS13 hcn).2; norm_num at hBq this ⊢; linarith
    by_cases hc103 : c = 103
    · subst hc103
      rw [show β 103 = b103 by simp [β]]
      have hqge : 823 ≤ q := kept_parent_ge (c := 103) (z := 17) (M := 3) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      have := hS103 hcn; norm_num at hBq this ⊢; linarith
    by_cases hc31 : c = 31
    · subst hc31
      rw [show β 31 = b31 by simp [β]]
      by_cases hq61 : q = 61
      · subst hq61; rw [show β 61 = b61 by simp [β]]; have := (hS31 hcn).1 hqn; norm_num at this ⊢; exact this
      · have hqge : 991 ≤ q := kept_parent_ge (c := 31) (z := 17) (M := 15) (exc := 61)
          (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 hq61 hcd hmin' (hno5 q hq) hnosq
        have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
        have := (hS31 hcn).2; norm_num at hBq this ⊢; linarith
    by_cases hc61 : c = 61
    · subst hc61
      rw [show β 61 = b61 by simp [β]]
      have hqge : 487 ≤ q := kept_parent_ge (c := 61) (z := 17) (M := 3) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      have := hS61 hcn; norm_num at hBq this ⊢; linarith
    by_cases hc127 : c = 127
    · subst hc127
      rw [show β 127 = b127 by simp [β]]
      have hqge : 2793 ≤ q := kept_parent_ge (c := 127) (z := 17) (M := 10) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      have := hS127 hcn; norm_num at hBq this ⊢; linarith
    by_cases hc67 : c = 67
    · subst hc67
      rw [show β 67 = b67 by simp [β]]
      have hqge : 2143 ≤ q := kept_parent_ge (c := 67) (z := 17) (M := 15) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      have := hS67 hcn; norm_num at hBq this ⊢; linarith
    by_cases hc271 : c = 271
    · subst hc271
      exfalso; apply hne
      rw [show β 271 = b271 by simp [β], hS271 hcn]; norm_num
    by_cases hc1087 : c = 1087
    · subst hc1087
      rw [show β 1087 = b1087 by simp [β]]
      have hqge : 6521 ≤ q := kept_parent_ge (c := 1087) (z := 17) (M := 2) (exc := 0)
        (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) hqp hq2 hqz hq5 (by omega) hcd hmin' (hno5 q hq) hnosq
      have hBq := (hB q hq).2.trans (B_anti (by norm_num) hqge)
      have := hS1087 hcn; norm_num at hBq this ⊢; linarith
    exact absurd (by simp [β, hc3, hc11, hc43, hc7, hc13, hc103, hc31, hc61, hc127, hc67, hc271, hc1087]) hne
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {17}) hP hK (pow_pos hz.pos _) E β hB h4
  have hβL : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (Nat.cast_nonneg q))).trans_le
      (hB q (hLP hq)).1, (hB q (hLP hq)).2⟩
  have hβ_vals : β 3 = b3 ∧ β 7 = b7 ∧ β 31 = b31 ∧ β 127 = b127 ∧ β 67 = b67 ∧ β 271 = b271 ∧ β 1087 = b1087 := by
    refine ⟨by simp [β], by simp [β], by simp [β], by simp [β], by simp [β], by simp [β], by simp [β]⟩
  obtain ⟨hLz, hprod⟩ := leaf_decomp hz (by decide) L β (fun q hq => hP q (hLP hq)) hLleaf hβL
    ⟨hβ_vals.1.symm ▸ h1.1, hβ_vals.2.1.symm ▸ h1.2.1, hβ_vals.2.2.1.symm ▸ h1.2.2.1, hβ_vals.2.2.2.1.symm ▸ h1.2.2.2.1⟩
  set Lz := L.filter (fun q => 17 ∣ q + 1)
  have hβLz : ∀ q ∈ Lz, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q hq => hβL q (Finset.mem_filter.mp hq).1
  -- Split Lz into j = 1, j = 2, and j >= 3.
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not Lz (fun q => ¬ 289 ∣ q + 1) β
  have hj1 : ∏ q ∈ Lz.filter (fun q => ¬ 289 ∣ q + 1), β q ≤ (b67 * b271 * b1087) * (17408 / 17406) := by
    have hfib := fiber_split_bound (u := 17) (K := 10) (by decide)
      (Lz.filter (fun q => ¬ 289 ∣ q + 1)) {67, 271, 1087} β
      (fun q hq => by
        obtain ⟨hqL, hnsq⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, _, k, j, hk1, hj1, he⟩ := hLz q hqL
        have hj : j = 1 := by
          by_contra hne
          have hd : 289 ∣ 17 ^ j := by
            have : (289 : ℕ) = 17 ^ 2 := by decide
            rw [this]; exact pow_dvd_pow 17 (by omega)
          exact hnsq (he.symm ▸ dvd_mul_of_dvd_right hd _)
        subst hj; exact ⟨hqp, k, hk1, by simpa using he⟩)
      (fun q hq => hβLz q (Finset.mem_filter.mp hq).1)
      (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hβ_vals.2.2.2.2.1.symm ▸ h1.2.2.2.2.1
        · exact hβ_vals.2.2.2.2.2.1.symm ▸ h1.2.2.2.2.2.1
        · exact hβ_vals.2.2.2.2.2.2.symm ▸ h1.2.2.2.2.2.2)
    have hSprod : ∏ q ∈ ({67, 271, 1087} : Finset ℕ), β q = b67 * b271 * b1087 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        hβ_vals.2.2.2.2.1, hβ_vals.2.2.2.2.2.1, hβ_vals.2.2.2.2.2.2]
      ring
    rw [hSprod] at hfib
    norm_num at hfib ⊢; exact hfib
  set Lz2 := Lz.filter (fun q => ¬ ¬ 289 ∣ q + 1)
  have hLz2 : ∀ q ∈ Lz2, q.Prime ∧ q ≠ 2 ∧ ∃ k j, 1 ≤ k ∧ 2 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j := by
    intro q hq
    obtain ⟨hqL, hsq⟩ := Finset.mem_filter.mp hq
    have hsq' : 289 ∣ q + 1 := not_not.mp hsq
    obtain ⟨hqp, hq2, k, j, hk1, hj1, he⟩ := hLz q hqL
    have hj2 : 2 ≤ j := by
      by_contra! hlt
      have hj : j = 1 := by omega
      subst hj; rw [pow_one] at he
      have h289 : 17 * 17 ∣ 2 ^ k * 17 := he ▸ hsq'
      have h17 : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 17) h289
      exact (by decide : (17 : ℕ) ≠ 2) ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h17))
    exact ⟨hqp, hq2, k, j, hk1, hj2, he⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not Lz2 (fun q => ¬ 4913 ∣ q + 1) β
  have hj2 : ∏ q ∈ Lz2.filter (fun q => ¬ 4913 ∣ q + 1), β q ≤
      (578 / 576) * (2312 / 2310) * (73984 / 73982) := by
    have hleB : ∏ q ∈ Lz2.filter (fun q => ¬ 4913 ∣ q + 1), β q ≤
        ∏ q ∈ Lz2.filter (fun q => ¬ 4913 ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβLz q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq => (hβLz q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
    have hfib := fiber_split_bound (u := 289) (K := 8) (by decide)
      (Lz2.filter (fun q => ¬ 4913 ∣ q + 1)) {577, 2311} (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
      (fun q hq => by
        obtain ⟨hq2, hncube⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqp, _, k, j, hk1, hj2, he⟩ := hLz2 q hq2
        have hj : j = 2 := by
          by_contra hne
          have hd : 4913 ∣ 17 ^ j := by
            have : (4913 : ℕ) = 17 ^ 3 := by decide
            rw [this]; exact pow_dvd_pow 17 (by omega)
          exact hncube (he.symm ▸ dvd_mul_of_dvd_right hd _)
        subst hj; exact ⟨hqp, k, hk1, by simpa using he⟩)
      (fun q hq => by
        have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast (hLz2 q (Finset.mem_filter.mp hq).1).1.two_le
        exact ⟨div_pos (by linarith) (by linarith), le_refl _⟩)
      (fun k hk hpr => by obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; interval_cases k <;> first | decide | (norm_num at hpr))
      (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> norm_num)
    refine hleB.trans (hfib.trans ?_)
    rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
  have hj3 : ∏ q ∈ Lz2.filter (fun q => ¬ ¬ 4913 ∣ q + 1), β q ≤ 4913 / 4910 := by
    have hleB : ∏ q ∈ Lz2.filter (fun q => ¬ ¬ 4913 ∣ q + 1), β q ≤
        ∏ q ∈ Lz2.filter (fun q => ¬ ¬ 4913 ∣ q + 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hβLz q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
        (fun q hq => (hβLz q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2)
    have hzb := zleaf_bound (z := 17) (by decide) 3 (by decide)
      (Lz2.filter (fun q => ¬ ¬ 4913 ∣ q + 1)) (fun q hq => by
      obtain ⟨hq2, hcube⟩ := Finset.mem_filter.mp hq
      have hcube' : 4913 ∣ q + 1 := not_not.mp hcube
      obtain ⟨_, _, k, j, hk1, hj2, he⟩ := hLz2 q hq2
      have hj3' : 3 ≤ j := by
        by_contra! hlt
        have hj : j = 2 := by omega
        subst hj
        have h4913 : 17 * 289 ∣ 2 ^ k * 289 := by
          rw [show (17 : ℕ) * 289 = 4913 by decide, show (289 : ℕ) = 17 ^ 2 by decide]
          exact he ▸ hcube'
        have h17 : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 289) h4913
        exact (by decide : (17 : ℕ) ≠ 2) ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h17))
      exact ⟨k, j, hk1, hj3', he⟩)
    refine hleB.trans (hzb.trans ?_); norm_num
  have hLz2_le : ∏ q ∈ Lz2, β q ≤ ((578 / 576) * (2312 / 2310) * (73984 / 73982)) * (4913 / 4910) := by
    rw [← hsplit2]
    exact mul_le_mul hj2 hj3
      (Finset.prod_nonneg fun q hq => (hβLz q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1.le)
      (by norm_num)
  have hLz_le : ∏ q ∈ Lz, β q ≤ ((b67 * b271 * b1087) * (17408 / 17406)) *
      (((578 / 576) * (2312 / 2310) * (73984 / 73982)) * (4913 / 4910)) := by
    rw [← hsplit1]
    have hnn1 : (0 : ℚ) ≤ (b67 * b271 * b1087) * (17408 / 17406) := by
      have : (0 : ℚ) ≤ b67 := by linarith [h1.2.2.2.2.1]
      have : (0 : ℚ) ≤ b271 := by linarith [h1.2.2.2.2.2.1]
      have : (0 : ℚ) ≤ b1087 := by linarith [h1.2.2.2.2.2.2]
      positivity
    exact mul_le_mul hj1 hLz2_le
      (Finset.prod_nonneg fun q hq => (hβLz q (Finset.mem_filter.mp hq).1).1.le) hnn1
  rw [hβ_vals.1, hβ_vals.2.1, hβ_vals.2.2.1, hβ_vals.2.2.2.1] at hprod
  have hnnM : (0 : ℚ) ≤ (b3 * b7 * b31 * b127) * (2048 / 2047) := by
    have : (0 : ℚ) ≤ b3 := by linarith [h1.1]
    have : (0 : ℚ) ≤ b7 := by linarith [h1.2.1]
    have : (0 : ℚ) ≤ b31 := by linarith [h1.2.2.1]
    have : (0 : ℚ) ≤ b127 := by linarith [h1.2.2.2.1]
    positivity
  have hprod_all := hprod.trans (mul_le_mul_of_nonneg_left hLz_le hnnM)
  have h2pow := one_add_inv_two_pow_le hm20
  have hzpow := one_add_div_pow_le (z := 17) (by decide) he16
  have hnnL : (0 : ℚ) ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hβL q hq).1.le
  have hnnz : (0 : ℚ) ≤ ((1 + 17 ^ n.factorization 17 : ℕ) : ℚ) / ((17 ^ n.factorization 17 : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact hmain.trans (mul_le_mul (mul_le_mul h2pow hzpow hnnz (by positivity)) hprod_all hnnL (by positivity))

-- Theorem 3d: For z = 17, not 5 | n, a >= 20, e >= 16: force {3, 7, 11, 13, 31, 43, 61, 67}
-- and (not 127 | n -> 103 | n and 271 | n).
private theorem z17_forced_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 17)
    (h5 : ¬ 5 ∣ n) (ha20 : 20 ≤ padicValNat 2 n) (he16 : 16 ≤ n.factorization 17) :
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67} : Finset ℕ), p ∣ n) ∧
    (¬ 127 ∣ n → 103 ∣ n ∧ 271 ∣ n) := by
  let d43 : ℚ := (44 / 43) * (5504 / 5502)
  let d11 : ℚ := (12 / 11) * d43
  let d3 : ℚ := (4 / 3) * d11
  let d103 : ℚ := (104 / 103) * (824 / 822)
  let d13 : ℚ := (14 / 13) * d103
  let d7 : ℚ := (8 / 7) * d13
  let d61 : ℚ := (62 / 61) * (488 / 486)
  let d31 : ℚ := (32 / 31) * d61
  let d127 : ℚ := (128 / 127) * (2794 / 2792)
  let d67 : ℚ := (68 / 67) * (2144 / 2142)
  let d271 : ℚ := 272 / 270
  let d1087 : ℚ := (1088 / 1087) * (6522 / 6520)
  have h3 : 3 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 1 d11 d43 d7 d13 d103 d31 d61 d127 d67 d271 d1087
      (by dsimp only [d7, d13, d103, d31, d61, d127, d67, d271, d1087]; norm_num)
      (fun h => absurd h hno) (fun _ => by dsimp only [d11, d43]; norm_num) (fun _ => by dsimp only [d43]; norm_num)
      (fun _ => by dsimp only [d7, d13, d103]; norm_num) (fun _ => by dsimp only [d13, d103]; norm_num)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; norm_num)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => by dsimp only [d271]; norm_num)
      (fun _ => by dsimp only [d1087]; norm_num)
      (fun h => absurd h hno) (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d7, d13, d103, d31, d61, d127, d67, d271, d1087] at h; norm_num at h
  have h7 : 7 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 1 d13 d103 d31 d61 d127 d67 d271 d1087
      (by dsimp only [d3, d11, d43, d31, d61, d127, d67, d271, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun h => absurd h hno)
      (fun _ => by dsimp only [d13, d103]; norm_num) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by dsimp only [d31, d61]; norm_num) (fun _ => by dsimp only [d61]; norm_num)
      (fun _ => by dsimp only [d127]; norm_num) (fun _ => by dsimp only [d67]; norm_num)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun h => absurd h hno)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, d31, d61, d127, d67, d271, d1087] at h; norm_num at h
  have h11 : 11 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 ((4 / 3) * (24 / 22)) d11 d43 d7 d13 d103 d31 d61 d127 d67 d271 d1087
      (by dsimp only [d7, d13, d103, d31, d61, d127, d67, d271, d1087]; norm_num)
      (fun _ => by norm_num) (fun h => absurd h hno) (fun _ => by dsimp only [d43]; norm_num)
      (fun _ => by dsimp only [d7, d13, d103]; norm_num) (fun _ => by dsimp only [d13, d103]; norm_num)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; norm_num)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => by dsimp only [d271]; norm_num)
      (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => ⟨fun h => absurd h hno, by norm_num⟩) (fun h => absurd h hno)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d7, d13, d103, d31, d61, d127, d67, d271, d1087] at h; norm_num at h
  have h13 : 13 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 ((8 / 7) * (182 / 180)) d13 d103 d31 d61 d127 d67 d271 d1087
      (by dsimp only [d3, d11, d43, d31, d61, d127, d67, d271, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by norm_num)
      (fun h => absurd h hno) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by dsimp only [d31, d61]; norm_num) (fun _ => by dsimp only [d61]; norm_num)
      (fun _ => by dsimp only [d127]; norm_num) (fun _ => by dsimp only [d67]; norm_num)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => ⟨fun h => absurd h hno, by norm_num⟩)
      (fun h => absurd h hno) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, d31, d61, d127, d67, d271, d1087] at h; norm_num at h
  have h31 : 31 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 d7 d13 d103 1 d61 d127 d67 d271 d1087
      (by dsimp only [d3, d11, d43, d7, d13, d103, d127, d67, d271, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; norm_num)
      (fun _ => by dsimp only [d13, d103]; norm_num) (fun _ => by dsimp only [d103]; norm_num)
      (fun h => absurd h hno) (fun _ => by dsimp only [d61]; norm_num)
      (fun _ => by dsimp only [d127]; norm_num) (fun _ => by dsimp only [d67]; norm_num)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun h => absurd h hno)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, d7, d13, d103, d127, d67, d271, d1087] at h; norm_num at h
  have h43 : 43 ∣ n := by
    by_contra hno
    let a11 : ℚ := (12 / 11) * (374 / 372)
    let a3 : ℚ := (4 / 3) * a11
    have h := z17_weight_master hn hs h5 ha20 he16 a3 a11 d43 d7 d13 d103 d31 d61 d127 d67 d271 d1087
      (by dsimp only [a3, a11, d7, d13, d103, d31, d61, d127, d67, d271, d1087]; norm_num)
      (fun _ => by dsimp only [a3, a11]; norm_num) (fun _ => by dsimp only [a11]; norm_num)
      (fun h => absurd h hno) (fun _ => by dsimp only [d7, d13, d103]; norm_num)
      (fun _ => by dsimp only [d13, d103]; norm_num) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by dsimp only [d31, d61]; norm_num) (fun _ => by dsimp only [d61]; norm_num)
      (fun _ => by dsimp only [d127]; norm_num) (fun _ => by dsimp only [d67]; norm_num)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [a3, a11]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [a11]; exact ⟨fun h => absurd h hno, by norm_num⟩)
      (fun h => absurd h hno) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [a3, a11, d7, d13, d103, d31, d61, d127, d67, d271, d1087] at h; norm_num at h
  have h61 : 61 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 d7 d13 d103 ((32 / 31) * (992 / 990)) d61 d127 d67 d271 d1087
      (by dsimp only [d3, d11, d43, d7, d13, d103, d127, d67, d271, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; norm_num)
      (fun _ => by dsimp only [d13, d103]; norm_num) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by norm_num) (fun h => absurd h hno)
      (fun _ => by dsimp only [d127]; norm_num) (fun _ => by dsimp only [d67]; norm_num)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => ⟨fun h => absurd h hno, by norm_num⟩)
      (fun h => absurd h hno) (fun _ => by dsimp only [d127]; norm_num)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, d7, d13, d103, d127, d67, d271, d1087] at h; norm_num at h
  have h67 : 67 ∣ n := by
    by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 d7 d13 d103 d31 d61 d127 1 d271 d1087
      (by dsimp only [d3, d11, d43, d7, d13, d103, d31, d61, d127, d271, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; norm_num)
      (fun _ => by dsimp only [d13, d103]; norm_num) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by dsimp only [d31, d61]; norm_num) (fun _ => by dsimp only [d61]; norm_num)
      (fun _ => by dsimp only [d127]; norm_num) (fun h => absurd h hno)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun _ => by dsimp only [d127]; norm_num)
      (fun h => absurd h hno) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, d7, d13, d103, d31, d61, d127, d271, d1087] at h; norm_num at h
  refine ⟨fun p hp => ?_, fun h127 => ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · by_contra hno
    let a13 : ℚ := (14 / 13) * (884 / 882)
    let a7 : ℚ := (8 / 7) * a13
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 a7 a13 d103 d31 d61 1 d67 d271 d1087
      (by dsimp only [d3, d11, d43, a7, a13, d31, d61, d67, d271, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [a7, a13]; norm_num)
      (fun _ => by dsimp only [a13]; norm_num) (fun h => absurd h hno)
      (fun _ => by dsimp only [d31, d61]; norm_num) (fun _ => by dsimp only [d61]; norm_num)
      (fun h => absurd h h127) (fun _ => by dsimp only [d67]; norm_num)
      (fun _ => by dsimp only [d271]; norm_num) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [a7, a13]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [a13]; exact ⟨fun h => absurd h hno, by norm_num⟩)
      (fun h => absurd h hno) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun h => absurd h h127)
      (fun _ => by dsimp only [d67]; norm_num) (fun _ => rfl) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, a7, a13, d31, d61, d67, d271, d1087] at h; norm_num at h
  · by_contra hno
    have h := z17_weight_master hn hs h5 ha20 he16 d3 d11 d43 d7 d13 d103 d31 d61 1 d67 1 d1087
      (by dsimp only [d3, d11, d43, d7, d13, d103, d31, d61, d67, d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; norm_num) (fun _ => by dsimp only [d11, d43]; norm_num)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; norm_num)
      (fun _ => by dsimp only [d13, d103]; norm_num) (fun _ => by dsimp only [d103]; norm_num)
      (fun _ => by dsimp only [d31, d61]; norm_num) (fun _ => by dsimp only [d61]; norm_num)
      (fun h => absurd h h127) (fun _ => by dsimp only [d67]; norm_num)
      (fun h => absurd h hno) (fun _ => by dsimp only [d1087]; norm_num)
      (fun _ => by dsimp only [d3, d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d11, d43]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d43]; norm_num) (fun _ => by dsimp only [d7, d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d13, d103]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d103]; norm_num) (fun _ => by dsimp only [d31, d61]; exact ⟨fun _ => by norm_num, by norm_num⟩)
      (fun _ => by dsimp only [d61]; norm_num) (fun h => absurd h h127)
      (fun _ => by dsimp only [d67]; norm_num) (fun h => absurd h hno) (fun _ => by dsimp only [d1087]; norm_num)
    dsimp only [d3, d11, d43, d7, d13, d103, d31, d61, d67, d1087] at h; norm_num at h

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    ¬ 5 ∣ n →
    padicValNat 2 n % 8 = 4 →
    ¬ 12 ∣ padicValNat 2 n →
    256 ∣ n.factorization 17 →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 127} : Finset ℕ), p ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    ¬ 5 ∣ n →
    padicValNat 2 n % 8 = 4 →
    ¬ 12 ∣ padicValNat 2 n →
    256 ∣ n.factorization 17 →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 271} : Finset ℕ), p ∣ n) →
    ¬ 127 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 8 (max A1 A2), ?_⟩
  intro n hn z hz h7 hlt hs _ _ _ _ _ _ _ _ _ _ _ hex h5 hferm
  by_cases ha8 : padicValNat 2 n ≤ 8
  · exact ha8.trans (le_max_left 8 _)
  have ha9 : 9 ≤ padicValNat 2 n := by omega
  obtain ⟨t, u, p, k, ht, hu, hmu, hp, hpn, hp3, hpF, hk, hneq⟩ := hferm
  have hkpos : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul, zero_add] at hk
    exact hp.ne_one hk
  have hp2 : p ≠ 2 := by
    have h16 : 16 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ t + 2)
    have := Nat.le_mul_of_pos_left (2 ^ (t + 2)) hkpos
    omega
  by_cases hpz : p = z
  · subst hpz
    have ht10 : t < 10 := by
      by_contra! hge
      have h4096 : 4096 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ t + 2)
      have := Nat.le_mul_of_pos_left (2 ^ (t + 2)) hkpos
      omega
    have hrem : padicValNat 2 n % 2 ^ (t + 1) = 2 ^ t := by
      obtain ⟨v, rfl⟩ := hu
      rw [hmu, pow_succ, Nat.mul_mod_mul_left]
      simp
    have ht4 : t < 4 := by
      by_contra! hge
      exact hex t (by interval_cases t <;> decide) hrem
    rcases (by omega : t = 2 ∨ t = 3) with rfl | rfl
    · have hp17 : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).mp hpF
      subst hp17
      have ha8' : padicValNat 2 n % 8 = 4 := hrem
      have hnd12 : ¬ 12 ∣ padicValNat 2 n := z17_not_dvd_12 hn hs ha8'
      have ha12 : 12 ≤ padicValNat 2 n := by omega
      have ha20 : 20 ≤ padicValNat 2 n := by omega
      have h256 : 256 ∣ n.factorization 17 := z17_div_256 hn hs h5 ha12
      have he2 : 2 ≤ n.factorization 17 := two_le_fact_of_sq_dvd hn.2.ne' hp ((hs 17).mpr rfl).2.2
      have he16 : 16 ≤ n.factorization 17 := by
        obtain ⟨q, hq⟩ := h256
        rcases Nat.eq_zero_or_pos q with rfl | hpos <;> omega
      obtain ⟨hcore, hno127⟩ := z17_forced_primes hn hs h5 ha20 he16
      by_cases h127 : 127 ∣ n
      · refine (hA1 n hn hs h5 ha8' hnd12 h256 ?_).trans
          ((le_max_left A1 A2).trans (le_max_right 8 _))
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcore 3 (by decide)
        · exact hcore 7 (by decide)
        · exact hcore 11 (by decide)
        · exact hcore 13 (by decide)
        · exact hcore 31 (by decide)
        · exact hcore 43 (by decide)
        · exact hcore 61 (by decide)
        · exact hcore 67 (by decide)
        · exact h127
      · obtain ⟨h103, h271⟩ := hno127 h127
        refine (hA2 n hn hs h5 ha8' hnd12 h256 ?_ h127).trans
          ((le_max_right A1 A2).trans (le_max_right 8 _))
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcore 3 (by decide)
        · exact hcore 7 (by decide)
        · exact hcore 11 (by decide)
        · exact hcore 13 (by decide)
        · exact hcore 31 (by decide)
        · exact hcore 43 (by decide)
        · exact hcore 61 (by decide)
        · exact hcore 67 (by decide)
        · exact h103
        · exact h271
    · have hp257 : p = 257 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 257)).mp hpF
      subst hp257
      have ha16' : padicValNat 2 n % 16 = 8 := hrem
      have ha24 : 24 ≤ padicValNat 2 n := by omega
      exact (z_eq_257_bound hn hs h5 ha24).elim
  · -- Case p != z: show t >= 3, a >= 16, p >= 257, and p has no parent in P.
    have ht3 : 3 ≤ t := by
      by_contra! hlt3
      have ht2 : t = 2 := by omega
      subst ht2
      have hp17 : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).mp hpF
      subst hp17
      exact (hneq hpz).2 (by decide)
    have ha16 : 16 ≤ padicValNat 2 n := by
      have h8d : 8 ∣ 2 ^ t := by
        have : (8 : ℕ) = 2 ^ 3 := by decide
        rw [this]; exact pow_dvd_pow 2 ht3
      have h8a : 8 ∣ padicValNat 2 n := h8d.trans ⟨u, hmu⟩
      omega
    have hp257 : 257 ≤ p := by
      have h32d : 32 ∣ 2 ^ (t + 2) := by
        have : (32 : ℕ) = 2 ^ 5 := by decide
        rw [this]; exact pow_dvd_pow 2 (by omega)
      obtain ⟨s, hs32⟩ := h32d
      have hpm : p = (k * s) * 32 + 1 := by rw [hk, hs32]; ring
      have hks : 1 ≤ k * s := by
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · simp at hs32
        · exact Nat.mul_pos hkpos hpos
      by_contra! hltp
      have hlt8 : k * s < 8 := by omega
      set m := k * s
      interval_cases m <;> norm_num at hpm <;> subst hpm <;> (norm_num at hp <;> norm_num at hp3)
    have hpdvd : p ∣ 2 ^ n.factorization 2 + 1 := by
      rw [Nat.factorization_def n Nat.prime_two]
      refine hpF.trans ?_
      simpa [Nat.fermatNumber, hmu, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1
    have hn0 : n ≠ 0 := hn.2.ne'
    have hz2 : z ≠ 2 := by omega
    obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn0 hs
    obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) hz2 hsimple
    have hK := prime_dvd_prime_pow (e := n.factorization z) hz
    obtain ⟨_, _, _, S4, _, _, _, _⟩ := facts hP hK E
    have hpno : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → q ∣ n → ¬ p ∣ q + 1 := fun q hq hq2 hqz hqn =>
      S4 p hp hp2 (by simpa using hpz) hpdvd q (mem_P_of_dvd hn0 hq hq2 hqz hqn)
    exact (bound_of_large_three_parent hn hz h7 hs h5 (by omega) hp hp2 hpz hpn hp257 (by omega) hpno).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R3
