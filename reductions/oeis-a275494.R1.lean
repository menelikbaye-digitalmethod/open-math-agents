import OMAStatements.S_oeis_a275494

/-!
# Melfi's conditional infinitude of primitive weird numbers (`oeis-a275494.R1`)

Reduction `oeis-a275494.R1` — Credit: @eoin-or

Whether there exist infinitely many primitive weird numbers (Benkoski-Erdős 1974, OEIS A002975 /
A275494) is open unconditionally. Giuseppe Melfi (*On the conditional infiniteness of primitive
weird numbers*, J. Number Theory 147 (2015), 508-514, doi:10.1016/j.jnt.2014.07.024) proved that
short-interval prime bounds near powers of $2$ imply the infinitude of primitive weird numbers of
the form $n = 2^k p q$.

We formalize Melfi's arithmetic construction unconditionally in Lean (with the widened range
$a^2 \le 2^k$):

1. **Divisor-sum and excess identity** (`sum_divisors_two_pow_mul_prime_mul_prime`): For distinct
   odd primes $p = 2^{k+2} - a$ and $q = 2^{k+2} + b$,
   $$\sum_{d \in \text{properDivisors}(2^k p q)} d - 2^k p q
     = (a - b - 3) \cdot 2^{k+1} + (a - 1)(b + 1).$$
2. **Weirdness** (`melfi_int_contradiction`, `melfi_primitive_weird`): Whenever $1 \le b$,
   $b + 3 < a$, and $a^2 \le 2^k$, $n = 2^k p q$ is abundant, and any pseudoperfect subset representation
   would give a complementary subset $t = \text{properDivisors}(n) \setminus s$ summing to the excess
   $\Delta = u p + v q + S_1$ with $S_1 \le 2^{k+1} - 1$ and $u + v \le a - 4$; parity of $a$ and $b$
   forces $w = (a - b - 3) - 2(u + v) \ne 0$, contradicting $|w \cdot 2^{k+1}| < 2^{k+1}$.
3. **Primitivity** (`deficient_of_dvd`, `properDivisor_two_pow_prime_prime_cases`): Every proper
   divisor of $2^k p q$ divides one of $2^k p$, $2^k q$, or $2^{k-1} p q$, all three of which are
   strictly deficient; since every divisor of a deficient number is deficient, no proper divisor is
   weird.

Specializing to $k = 2m$ decouples the remaining prime-gap condition into two short-interval prime
hypotheses `H1` and `H2` on $(2^{2m+2}, 2^{2m+2} + 2^{m-1} - 3)$ and
$[2^{2m+2} - 2^m, 2^{2m+2} - 2^{m-1}]$.
-/

namespace OMA.R_oeis_a275494_R1

open Finset Filter Set OMA.S_oeis_a275494

/- Section 1: Multiplicative divisor sums and heredity of deficiency. -/

lemma sum_divisors_two_pow (k : ℕ) :
    ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

lemma sum_divisors_two_pow_mul_prime (k : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ d ∈ (2 ^ k * p).divisors, d = (2 ^ (k + 1) - 1) * (p + 1) := by
  have hcop : (2 ^ k).Coprime p :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm).pow_left k
  rw [hcop.sum_divisors_mul, sum_divisors_two_pow, hp.sum_divisors]

lemma sum_divisors_two_pow_mul_prime_mul_prime (k : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ∑ d ∈ (2 ^ k * p * q).divisors, d = (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) := by
  have hcop2q : (2 ^ k).Coprime q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm).pow_left k
  have hcop_pq : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hcop : (2 ^ k * p).Coprime q := hcop2q.mul_left hcop_pq
  rw [hcop.sum_divisors_mul, sum_divisors_two_pow_mul_prime k hp hp2, hq.sum_divisors]

lemma deficient_iff_sum_divisors_lt_two_mul {n : ℕ} (_hn : 0 < n) :
    Nat.Deficient n ↔ ∑ d ∈ n.divisors, d < 2 * n := by
  rw [Nat.Deficient, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma deficient_of_dvd {d m : ℕ} (hm : Nat.Deficient m) (hd_pos : 0 < d) (hdvd : d ∣ m) :
    Nat.Deficient d := by
  have hm_pos : 0 < m := hm.pos
  obtain ⟨c, rfl⟩ := hdvd
  have hc_pos : 0 < c := Nat.pos_of_mul_pos_left hm_pos
  rw [deficient_iff_sum_divisors_lt_two_mul hd_pos]
  have hm_lt : ∑ x ∈ (d * c).divisors, x < 2 * (d * c) :=
    (deficient_iff_sum_divisors_lt_two_mul hm_pos).mp hm
  let emb : ℕ ↪ ℕ := ⟨fun x => x * c, mul_left_injective₀ hc_pos.ne'⟩
  have hsub : d.divisors.map emb ⊆ (d * c).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hxd : x ∣ d := (Nat.mem_divisors.mp hx).1
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right hxd c, hm_pos.ne'⟩
  have hsum_le : (∑ x ∈ d.divisors, x) * c ≤ ∑ y ∈ (d * c).divisors, y := by
    calc (∑ x ∈ d.divisors, x) * c
        = ∑ x ∈ d.divisors, x * c := Finset.sum_mul _ _ _
      _ = ∑ y ∈ d.divisors.map emb, y := (Finset.sum_map d.divisors emb id).symm
      _ ≤ ∑ y ∈ (d * c).divisors, y := Finset.sum_le_sum_of_subset hsub
  have hlt_mul : (∑ x ∈ d.divisors, x) * c < (2 * d) * c := by linarith
  exact Nat.lt_of_mul_lt_mul_right hlt_mul

lemma not_weird_of_deficient {n : ℕ} (h : Nat.Deficient n) : ¬ Nat.Weird n := by
  rintro ⟨hab, _⟩
  rw [Nat.Deficient] at h
  rw [Nat.Abundant] at hab
  omega

lemma properDivisor_two_pow_prime_prime_cases {k p q d : ℕ} (hk : 1 ≤ k)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hd : d ∈ (2 ^ k * p * q).properDivisors) :
    d ∣ 2 ^ k * p ∨ d ∣ 2 ^ k * q ∨ d ∣ 2 ^ (k - 1) * p * q := by
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
  by_cases hp_d : p ∣ d
  · by_cases hq_d : q ∣ d
    · right; right
      have hcop_pq : p.Coprime q :=
        hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      have hpq_d : p * q ∣ d := hcop_pq.mul_dvd_of_dvd_of_dvd hp_d hq_d
      obtain ⟨e, rfl⟩ := hpq_d
      have hpq_pos : 0 < p * q := mul_pos hp.pos hq.pos
      have he_dvd : e ∣ 2 ^ k := by
        apply Nat.dvd_of_mul_dvd_mul_right hpq_pos
        simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd
      obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he_dvd
      have hi_lt : i < k := by
        by_contra! hki
        have hik_eq : i = k := le_antisymm hik hki
        subst hik_eq
        have heq : p * q * 2 ^ i = 2 ^ i * p * q := by ring
        omega
      have hi_pow : 2 ^ i ∣ 2 ^ (k - 1) := Nat.pow_dvd_pow 2 (by omega)
      calc p * q * 2 ^ i = 2 ^ i * (p * q) := by ring
        _ ∣ 2 ^ (k - 1) * (p * q) := Nat.mul_dvd_mul_right hi_pow (p * q)
        _ = 2 ^ (k - 1) * p * q := by ring
    · left
      have hcop_dq : d.Coprime q :=
        (hq.coprime_iff_not_dvd.mpr hq_d).symm
      exact hcop_dq.dvd_of_dvd_mul_right hdvd
  · right; left
    have hcop_dp : d.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr hp_d).symm
    have hdvd' : d ∣ (2 ^ k * q) * p := by
      rw [show (2 ^ k * q) * p = 2 ^ k * p * q by ring]
      exact hdvd
    exact hcop_dp.dvd_of_dvd_mul_right hdvd'

/- Section 2: Melfi's 2015 theorem for `n = 2^k * p * q`. -/

lemma melfi_int_contradiction {k a b u v S1 : ℕ}
    (hb : 1 ≤ b) (hab : b + 3 < a) (ha_sq : a ^ 2 ≤ 2 ^ k)
    (ha_odd : Odd a) (hb_odd : Odd b)
    (hS1_le : S1 ≤ 2 ^ (k + 1) - 1)
    (heq : ((a : ℤ) - (b : ℤ) - 3) * (2 : ℤ) ^ (k + 1) + ((a : ℤ) - 1) * ((b : ℤ) + 1) =
      (u : ℤ) * (2 * (2 : ℤ) ^ (k + 1) - (a : ℤ)) +
        (v : ℤ) * (2 * (2 : ℤ) ^ (k + 1) + (b : ℤ)) + (S1 : ℤ)) :
    False := by
  let M : ℤ := (2 : ℤ) ^ (k + 1)
  have hM_eq : M = 2 * (2 : ℤ) ^ k := by dsimp [M]; ring
  have hM_pos : 0 < M := by positivity
  have ha_ge5 : (5 : ℤ) ≤ (a : ℤ) := by omega
  have hb_ge1 : (1 : ℤ) ≤ (b : ℤ) := by omega
  have habZ : (b : ℤ) + 4 ≤ (a : ℤ) := by omega
  have ha_sqZ : (a : ℤ) ^ 2 ≤ (2 : ℤ) ^ k := by exact_mod_cast ha_sq
  have hS1Z : (S1 : ℤ) ≤ M - 1 := by
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hZ : (S1 : ℤ) ≤ ((2 ^ (k + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hS1_le
    rw [Nat.cast_sub hpos] at hZ
    simpa [M] using hZ
  have heqM : ((a : ℤ) - (b : ℤ) - 3) * M + ((a : ℤ) - 1) * ((b : ℤ) + 1) =
      (u : ℤ) * (2 * M - (a : ℤ)) + (v : ℤ) * (2 * M + (b : ℤ)) + (S1 : ℤ) := heq
  have huv_bound : (u : ℤ) + (v : ℤ) ≤ (a : ℤ) - 4 := by
    have hpq_min : ((u : ℤ) + (v : ℤ)) * (2 * M - (a : ℤ)) ≤
        (u : ℤ) * (2 * M - (a : ℤ)) + (v : ℤ) * (2 * M + (b : ℤ)) + (S1 : ℤ) := by
      nlinarith
    have h2Ma_gt : M < 2 * M - (a : ℤ) := by nlinarith
    have hrhs_lt : ((a : ℤ) - (b : ℤ) - 3) * M + ((a : ℤ) - 1) * ((b : ℤ) + 1) <
        ((a : ℤ) - 3) * M := by nlinarith
    have huvM : ((u : ℤ) + (v : ℤ)) * M < ((a : ℤ) - 3) * M := by nlinarith
    have huv_lt : (u : ℤ) + (v : ℤ) < (a : ℤ) - 3 := lt_of_mul_lt_mul_right huvM hM_pos.le
    omega
  let w : ℤ := ((a : ℤ) - (b : ℤ) - 3) - 2 * ((u : ℤ) + (v : ℤ))
  have hwM : w * M = (S1 : ℤ) - (u : ℤ) * (a : ℤ) + (v : ℤ) * (b : ℤ) -
      ((a : ℤ) - 1) * ((b : ℤ) + 1) := by
    dsimp [w]
    linarith
  have hw_ne0 : w ≤ -1 ∨ 1 ≤ w := by
    obtain ⟨ua, rfl⟩ := ha_odd
    obtain ⟨ub, rfl⟩ := hb_odd
    dsimp [w]
    omega
  rcases hw_ne0 with hw_neg | hw_pos
  · have h1 : w * M ≤ -M := by nlinarith
    have hu_le : (u : ℤ) ≤ (a : ℤ) - 4 := by omega
    nlinarith
  · have h1 : M ≤ w * M := by nlinarith
    have hv_le : (v : ℤ) ≤ (a : ℤ) - 4 := by omega
    nlinarith

theorem melfi_primitive_weird {k a b p q : ℕ}
    (hb : 1 ≤ b) (hab : b + 3 < a) (ha_sq : a ^ 2 ≤ 2 ^ k)
    (hp_eq : p + a = 2 ^ (k + 2)) (hq_eq : q = 2 ^ (k + 2) + b)
    (hp : p.Prime) (hq : q.Prime) :
    PrimitiveWeird (2 ^ k * p * q) := by
  have ha_ge5 : 5 ≤ a := by omega
  have h25 : 25 ≤ 2 ^ k := by nlinarith
  have hk_ge5 : 5 ≤ k := by
    by_contra! hlt
    interval_cases k <;> omega
  have ha_lt_2k : a < 2 ^ k := by nlinarith
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hp_gt : 3 * 2 ^ k < p := by
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega
  have hq_gt : p < q := by omega
  have hpq_ne : p ≠ q := hq_gt.ne
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have ha_odd : Odd a := by
    obtain ⟨u, hu⟩ := hp_odd
    have heven : Even (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by ring⟩
    obtain ⟨v, hv⟩ := heven
    exact ⟨v - u - 1, by omega⟩
  have hb_odd : Odd b := by
    obtain ⟨u, hu⟩ := hq_odd
    have heven : Even (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by ring⟩
    obtain ⟨v, hv⟩ := heven
    exact ⟨u - v, by omega⟩
  have hpZ : (p : ℤ) = 2 * (2 : ℤ) ^ (k + 1) - (a : ℤ) := by
    have hZ : (p : ℤ) + (a : ℤ) = (2 : ℤ) ^ (k + 2) := by exact_mod_cast hp_eq
    have hpow : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
    linarith
  have hqZ : (q : ℤ) = 2 * (2 : ℤ) ^ (k + 1) + (b : ℤ) := by
    have hZ : (q : ℤ) = (2 : ℤ) ^ (k + 2) + (b : ℤ) := by exact_mod_cast hq_eq
    have hpow : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by ring
    linarith
  let n : ℕ := 2 ^ k * p * q
  have hsum_div : ∑ d ∈ n.divisors, d = (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) :=
    sum_divisors_two_pow_mul_prime_mul_prime k hp hq hp2 hq2 hpq_ne
  have h2k1_ge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
  have hexcess_Z : ((∑ d ∈ n.properDivisors, d : ℕ) : ℤ) - (n : ℤ) =
      ((a : ℤ) - (b : ℤ) - 3) * (2 : ℤ) ^ (k + 1) + ((a : ℤ) - 1) * ((b : ℤ) + 1) := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have h1Z : ((∑ d ∈ n.properDivisors, d : ℕ) : ℤ) - (n : ℤ) =
        ((∑ d ∈ n.divisors, d : ℕ) : ℤ) - 2 * (n : ℤ) := by omega
    rw [h1Z, hsum_div]
    dsimp [n]
    push_cast [Nat.cast_sub h2k1_ge1]
    rw [hpZ, hqZ]
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    rw [hpow]
    ring
  have habundant : Nat.Abundant n := by
    rw [Nat.Abundant]
    have hposZ : (0 : ℤ) < ((∑ d ∈ n.properDivisors, d : ℕ) : ℤ) - (n : ℤ) := by
      rw [hexcess_Z]
      have hM : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
      have habZ : (1 : ℤ) ≤ (a : ℤ) - (b : ℤ) - 3 := by omega
      have ha1Z : (0 : ℤ) < ((a : ℤ) - 1) * ((b : ℤ) + 1) := by nlinarith
      nlinarith
    omega
  have hnot_pp : ¬ Nat.Pseudoperfect n := by
    rintro ⟨_, s, hs_sub, hs_sum⟩
    let t : Finset ℕ := n.properDivisors \ s
    have ht_sub : t ⊆ n.properDivisors := sdiff_subset
    have ht_sum_Z : ((∑ d ∈ t, d : ℕ) : ℤ) =
        ((a : ℤ) - (b : ℤ) - 3) * (2 : ℤ) ^ (k + 1) + ((a : ℤ) - 1) * ((b : ℤ) + 1) := by
      have hsd : ∑ d ∈ t, d + ∑ d ∈ s, d = ∑ d ∈ n.properDivisors, d := sum_sdiff hs_sub
      rw [hs_sum] at hsd
      have hZ : ((∑ d ∈ t, d : ℕ) : ℤ) = ((∑ d ∈ n.properDivisors, d : ℕ) : ℤ) - (n : ℤ) := by
        omega
      rw [hZ, hexcess_Z]
    have hex_decomp : ∃ u v S1 : ℕ, S1 ≤ 2 ^ (k + 1) - 1 ∧ ∑ d ∈ t, d = u * p + v * q + S1 := by
      let tp : Finset ℕ := t.filter (p ∣ ·)
      let tr : Finset ℕ := t.filter (fun d => ¬ p ∣ d)
      let tq : Finset ℕ := tr.filter (q ∣ ·)
      let t1 : Finset ℕ := tr.filter (fun d => ¬ q ∣ d)
      have hpart1 : ∑ d ∈ t, d = ∑ d ∈ tp, d + ∑ d ∈ tr, d :=
        (sum_filter_add_sum_filter_not t (p ∣ ·) id).symm
      have hpart2 : ∑ d ∈ tr, d = ∑ d ∈ tq, d + ∑ d ∈ t1, d :=
        (sum_filter_add_sum_filter_not tr (q ∣ ·) id).symm
      refine ⟨∑ d ∈ tp, d / p, ∑ d ∈ tq, d / q, ∑ d ∈ t1, d, ?_, ?_⟩
      · have ht1_sub : t1 ⊆ (2 ^ k).divisors := by
          intro d hd
          have htr : d ∈ tr := (mem_filter.mp hd).1
          have hnq : ¬ q ∣ d := (mem_filter.mp hd).2
          have hnp : ¬ p ∣ d := (mem_filter.mp htr).2
          have hd_prop : d ∈ n.properDivisors := ht_sub (mem_filter.mp htr).1
          have hdvd_n : d ∣ 2 ^ k * p * q := (Nat.mem_properDivisors.mp hd_prop).1
          have hcop_dq : d.Coprime q := (hq.coprime_iff_not_dvd.mpr hnq).symm
          have hdvd_2kp : d ∣ 2 ^ k * p := hcop_dq.dvd_of_dvd_mul_right hdvd_n
          have hcop_dp : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hnp).symm
          exact Nat.mem_divisors.mpr ⟨hcop_dp.dvd_of_dvd_mul_right hdvd_2kp, h2k_pos.ne'⟩
        calc ∑ d ∈ t1, d ≤ ∑ d ∈ (2 ^ k).divisors, d := Finset.sum_le_sum_of_subset ht1_sub
          _ = 2 ^ (k + 1) - 1 := sum_divisors_two_pow k
      · have htp_sum : ∑ d ∈ tp, d = (∑ d ∈ tp, d / p) * p := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d hd => (Nat.div_mul_cancel (mem_filter.mp hd).2).symm
        have htq_sum : ∑ d ∈ tq, d = (∑ d ∈ tq, d / q) * q := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d hd => (Nat.div_mul_cancel (mem_filter.mp hd).2).symm
        rw [hpart1, hpart2, htp_sum, htq_sum]
        ring
    obtain ⟨u, v, S1, hS1_le, ht_decomp⟩ := hex_decomp
    refine melfi_int_contradiction (u := u) (v := v) hb hab ha_sq ha_odd hb_odd hS1_le ?_
    rw [← ht_sum_Z, ht_decomp]
    push_cast
    rw [hpZ, hqZ]
  have hdef_2kp : Nat.Deficient (2 ^ k * p) := by
    rw [deficient_iff_sum_divisors_lt_two_mul (mul_pos h2k_pos hp.pos),
      sum_divisors_two_pow_mul_prime k hp hp2]
    zify [h2k1_ge1]
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    nlinarith
  have hdef_2kq : Nat.Deficient (2 ^ k * q) := by
    rw [deficient_iff_sum_divisors_lt_two_mul (mul_pos h2k_pos hq.pos),
      sum_divisors_two_pow_mul_prime k hq hq2]
    zify [h2k1_ge1]
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    nlinarith
  have hdef_half : Nat.Deficient (2 ^ (k - 1) * p * q) := by
    have h2km1_pos : 0 < 2 ^ (k - 1) := by positivity
    rw [deficient_iff_sum_divisors_lt_two_mul (mul_pos (mul_pos h2km1_pos hp.pos) hq.pos),
      sum_divisors_two_pow_mul_prime_mul_prime (k - 1) hp hq hp2 hq2 hpq_ne,
      show k - 1 + 1 = k by omega]
    have h2k_eq : 2 * (2 ^ (k - 1) * p * q) = 2 ^ k * p * q := by
      have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [hpow_k]
      ring
    rw [h2k_eq]
    zify [Nat.one_le_pow k 2 (by decide)]
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    rw [hpow] at hpZ hqZ
    nlinarith
  refine ⟨⟨habundant, hnot_pp⟩, fun d hd => ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_mem_properDivisors hd
  rcases properDivisor_two_pow_prime_prime_cases (by omega) hp hq hpq_ne hd with hd1 | hd2 | hd3
  · exact not_weird_of_deficient (deficient_of_dvd hdef_2kp hd_pos hd1)
  · exact not_weird_of_deficient (deficient_of_dvd hdef_2kq hd_pos hd2)
  · exact not_weird_of_deficient (deficient_of_dvd hdef_half hd_pos hd3)

/- Section 3: Short-interval prime hypotheses `H1`, `H2`, and main reduction theorem. -/

/-- Upper short-interval prime hypothesis: for all sufficiently large `m`, the interval
`(2^(2m+2), 2^(2m+2) + 2^(m-1) - 3)` contains a prime `q` (implied by Cramér's or Legendre-scale
short-interval prime bounds). -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ∃ q : ℕ, q.Prime ∧ 2 ^ (2 * m + 2) < q ∧ q + 3 < 2 ^ (2 * m + 2) + 2 ^ (m - 1)

/-- Lower short-interval prime hypothesis: for infinitely many `m`, the interval
`[2^(2m+2) - 2^m, 2^(2m+2) - 2^(m-1)]` contains a prime `p`. -/
def H2 : Prop :=
  ∃ᶠ m : ℕ in Filter.atTop,
    ∃ p : ℕ, p.Prime ∧ 2 ^ (2 * m + 2) - 2 ^ m ≤ p ∧ p ≤ 2 ^ (2 * m + 2) - 2 ^ (m - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275494.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro B
  have hB : ∀ᶠ m : ℕ in Filter.atTop, 4 ≤ m ∧ B < 2 ^ (2 * m) := by
    rw [Filter.eventually_atTop]
    refine ⟨max 4 (B + 1), fun m hm => ⟨le_trans (le_max_left _ _) hm, ?_⟩⟩
    have hmB : B < m := lt_of_lt_of_le (Nat.lt_succ_self B) (le_trans (le_max_right _ _) hm)
    have hm_pow : m < 2 ^ (2 * m) :=
      lt_of_lt_of_le m.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  obtain ⟨m, ⟨p, hp, hp_lo, hp_hi⟩, ⟨q, hq, hq_lo, hq_hi⟩, hm4, hB_lt⟩ :=
    (h2.and_eventually (h1.and hB)).exists
  let k : ℕ := 2 * m
  have hpow_le1 : 2 ^ (m - 1) ≤ 2 ^ (2 * m + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_le2 : 2 ^ m ≤ 2 ^ (2 * m + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  let a : ℕ := 2 ^ (k + 2) - p
  let b : ℕ := q - 2 ^ (k + 2)
  have hp_le_top : p ≤ 2 ^ (k + 2) := le_trans hp_hi (Nat.sub_le _ _)
  have hb_ge1 : 1 ≤ b := by dsimp [b, k]; omega
  have hab : b + 3 < a := by dsimp [a, b, k] at *; omega
  have ha_le : a ≤ 2 ^ m := by dsimp [a, k] at *; omega
  have ha_sq : a ^ 2 ≤ 2 ^ k := by
    calc a ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left ha_le 2
      _ = 2 ^ (2 * m) := by ring
      _ = 2 ^ k := rfl
  have hp_eq : p + a = 2 ^ (k + 2) := by dsimp [a]; omega
  have hq_eq : q = 2 ^ (k + 2) + b := by dsimp [b, k] at *; omega
  have hpwn : PrimitiveWeird (2 ^ k * p * q) :=
    melfi_primitive_weird hb_ge1 hab ha_sq hp_eq hq_eq hp hq
  have hgtB : B < 2 ^ k * p * q := by
    have hpq_ge1 : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hq.ne_zero)
    calc B < 2 ^ k := hB_lt
      _ = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * (p * q) := Nat.mul_le_mul_left _ hpq_ge1
      _ = 2 ^ k * p * q := (mul_assoc _ _ _).symm
  exact ⟨2 ^ k * p * q, hpwn, hgtB⟩

end OMA.R_oeis_a275494_R1
