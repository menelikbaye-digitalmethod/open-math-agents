import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1

Splits step `H3` of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1`
(`223 ∣ n`, `607 ∣ n`, thick kernel `5001 / 5000 < ∏ (1 + 5 / z)`, `2 ≤ S.card`, `128 ∣ padicValNat 2 n`)
into four strictly stronger subcases `H1`, `H2`, `H3`, `H4` according to `v_2(padicValNat 2 n)`.

Unconditionally across all four branches, combining `5001 / 5000 < ∏ (1 + 5 / z)` with the
admissibility bound `∏ (z + 1) / (z - 2 - |S|) ≤ 2101 / 2097` and `2 ≤ |S|`, we prove:
1. `S.card ≤ 44`,
2. `∀ z ∈ S, 2626 ≤ z`,
3. `∃ z ∈ S, z ≤ 1100219`.

Splitting `128 ∣ padicValNat 2 n` on `padicValNat 2 n % 1024`:
- `H1` (`a % 256 = 128`): forces both Fermat primes of `F_7 = 2^128 + 1` to high powers,
  `59649589127497217 ^ 16 ∣ n` (with `e % 128 ≠ 64`) and `5704689200685129054721 ^ 8 ∣ n`
  (with `e % 128 ≠ 64`).
- `H2` (`a % 512 = 256`): forces the Fermat prime of `F_8 = 2^256 + 1` to `8`-th power,
  `1238926361552897 ^ 8 ∣ n` (with `e % 32 ≠ 16` and `e % 64 ≠ 32`).
- `H3` (`a % 1024 = 512`): forces the Fermat prime of `F_9 = 2^512 + 1` to `4`-th power,
  `2424833 ^ 4 ∣ n` (with `e % 16 ≠ 8`).
- `H4` (`1024 ∣ a`): forces a kernel prime `z ∈ S` with `z % 3 = 2`, `z ∣ Nat.fermatNumber k`,
  and `2 ^ (k + 2) ∣ z - 1` for the exact `k ≥ 10` with `padicValNat 2 n = 2 ^ k * t` (`Odd t`).

Lucas primality certificates and the `high_fermat_factor` pattern are adapted from
`@jaredsaintaubin` (PR #39881) and `@adammcarter`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

namespace Erdos1052C22

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

-- Elementary product bounds for unconditional kernel constraints.

theorem one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    nlinarith

theorem prod_one_add_le_inv_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hs : ∑ x ∈ s, a x < 1) :
    ∏ x ∈ s, (1 + a x) ≤ 1 / (1 - ∑ x ∈ s, a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt] at hs ⊢
    rw [Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have hts : ∑ y ∈ t, a y < 1 := by linarith
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy)) hts
    have h1 : (1 + a x) * ∏ y ∈ t, (1 + a y) ≤ (1 + a x) * (1 / (1 - ∑ y ∈ t, a y)) :=
      mul_le_mul_of_nonneg_left iht (by linarith)
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

theorem sum_inv_gt_25005 {S : Finset ℕ}
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    1 / 25005 < ∑ z ∈ S, (1 / (z : ℚ)) := by
  have h5sum : ∑ z ∈ S, (5 / (z : ℚ)) = 5 * ∑ z ∈ S, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  by_cases h1 : ∑ z ∈ S, (5 / (z : ℚ)) < 1
  · have hup := prod_one_add_le_inv_one_sub S (fun z => 5 / (z : ℚ)) (fun z _ => by positivity) h1
    have hlt : (5001 / 5000 : ℚ) < 1 / (1 - ∑ z ∈ S, (5 / (z : ℚ))) := lt_of_lt_of_le hthick hup
    rw [lt_div_iff₀ (by linarith)] at hlt
    linarith
  · linarith

theorem thick_kernel_bounds {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc2 : 2 ≤ S.card) :
    S.card ≤ 44 ∧ (∀ z ∈ S, 2626 ≤ z) ∧ (∃ z ∈ S, z ≤ 1100219) := by
  have hs := sum_inv_gt_25005 hthick
  have hadm := sum_inv_le_of_adm hadm1 hadm2
  have hcard : S.card ≤ 44 := by
    by_contra hgt
    have h48 : (48 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (by omega : 48 ≤ S.card + 3)
    have hpos : (0 : ℚ) < (S.card : ℚ) + 3 := by linarith
    have h1 : (48 : ℚ) * (1 / 25005) ≤ ((S.card : ℚ) + 3) * (1 / 25005) :=
      mul_le_mul_of_nonneg_right h48 (by norm_num)
    have h2 : ((S.card : ℚ) + 3) * (1 / 25005) < ((S.card : ℚ) + 3) * ∑ z ∈ S, (1 / (z : ℚ)) :=
      mul_lt_mul_of_pos_left hs hpos
    linarith
  have hall : ∀ z ∈ S, 2626 ≤ z := by
    intro z hz
    have h1 : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
        ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
      Finset.prod_le_prod_of_subset_of_one_le
        (f := fun w : ℕ => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)))
        (Finset.singleton_subset_iff.mpr hz)
        (fun w hw => by
          have hwS : w ∈ S := (Finset.mem_singleton.mp hw) ▸ hz
          have hw1 : (128 : ℚ) ≤ w := by exact_mod_cast (hadm1 w hwS).1
          have hwk : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hwS).2
          exact div_nonneg (by linarith) (by linarith))
        (fun w hw _ => by
          have hwk : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
          have hk0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
          rw [one_le_div (by linarith)]
          linarith)
    rw [Finset.prod_singleton] at h1
    have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := h1.trans hadm2
    have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hc2q : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc2
    rw [div_le_iff₀ (by linarith)] at hle
    have h2625 : (2625 : ℚ) < (z : ℚ) := by linarith
    have h2625n : 2625 < z := by exact_mod_cast h2625
    omega
  have hex : ∃ z ∈ S, z ≤ 1100219 := by
    by_contra hallbig
    push Not at hallbig
    have hle : ∑ z ∈ S, (1 / (z : ℚ)) ≤ ∑ _z ∈ S, (1 / (1100220 : ℚ)) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hzg : (1100220 : ℚ) ≤ (z : ℚ) := by exact_mod_cast Nat.succ_le_of_lt (hallbig z hz)
      exact one_div_le_one_div_of_le (by norm_num) hzg
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hc44 : (S.card : ℚ) ≤ 44 := by exact_mod_cast hcard
    have hmul : (S.card : ℚ) * (1 / 1100220) ≤ 44 * (1 / 1100220) :=
      mul_le_mul_of_nonneg_right hc44 (by norm_num)
    linarith
  exact ⟨hcard, hall, hex⟩

-- Unitary-perfect divisor forcing helpers.

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2 * d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2 * d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2 * d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

-- Exclude a residue when q | p^d + 1 and q | r + 1 for a simple prime r < 2626 dividing n (q < 2626).
lemma excluded_residue_pair {n p r q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hp : p.Prime) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 2626) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2626)
    (hqr : q ∣ r + 1) (hqp : q ∣ p ^ d + 1) :
    n.factorization p % (2 * d) ≠ d := by
  intro he
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpM : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  have hrM : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩
  have hrnsq : ¬ r ^ 2 ∣ n := fun hsq => by
    have := hge r ((hS r).mpr ⟨hr, hr2, hsq⟩)
    omega
  have hrfac : n.factorization r = 1 := by
    have h1 : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hpos.ne' hrn
    have hlt2 : n.factorization r < 2 := by
      by_contra hge2
      exact hrnsq ((Nat.pow_dvd_pow r (by omega)).trans (Nat.ordProj_dvd n r))
    omega
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpM
    · exact hrM
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hpr, hs] at h1
    exact h1
  have hdp : q ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hqp.trans (odd_multiple_factor he)
  have hdr : q ∣ 1 + r ^ n.factorization r := by
    rw [hrfac, pow_one, add_comm]
    exact hqr
  have hq2dvd : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hdp hdr).trans hprod_dvd
  have hcop : (q ^ 2).Coprime 2 :=
    (hq.coprime_iff_not_dvd.mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).pow_left 2
  have hqn2 : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2dvd
  have := hge q ((hS q).mpr ⟨hq, hq2, hqn2⟩)
  omega

lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2 * d) ≠ d) :
    2 * d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2 * d * v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n :=
  Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)

lemma dvd_pow_add_one_of_eq {q b k : ℕ} (hq : 1 ≤ q)
    (h : (b : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma dvd_pow_add_one_mod {q b r k : ℕ} (hq : 1 ≤ q) (hr : b % q = r)
    (h : (r : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod b q, hr, h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma dvd_1024_of_128 {a : ℕ} (h128 : 128 ∣ a) (h1 : a % 256 ≠ 128) (h2 : a % 512 ≠ 256)
    (h3 : a % 1024 ≠ 512) : 1024 ∣ a := by
  obtain ⟨m, rfl⟩ := h128
  exact ⟨m / 8, by omega⟩

lemma natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

-- Lucas primality certificates for the Fermat factors of F_7 and F_8.

theorem prime_1896229 : Nat.Prime 1896229 := by
  refine lucas_primality 1896229 (2 : ZMod 1896229) ?_ (fun q hq hd => ?_)
  · rw [show 1896229 - 1 = 1896228 from by norm_num]; reduce_mod_char
  · have e : 1896229 - 1 = [2 ^ 2, 3 ^ 2, 52673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 2 = 948114 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 948114 = ((1896228 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 3 = 632076 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 632076 = ((1634291 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1896229 - 1) / 52673 = 36 from by norm_num]
      have h2 : (2 : ZMod 1896229) ^ 36 = ((137776 : ℕ) : ZMod 1896229) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]; reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1896229).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]; reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_1 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]; reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]; reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_2 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]; reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]; reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F8_1 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]; reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F9_1 : Nat.Prime 2424833 := by norm_num

-- Branch H1 (a % 256 = 128): F_7 prime powers.
theorem fermat7_powers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (h2 : 2 ∣ n) (h223 : 223 ∣ n) (ha : padicValNat 2 n % 256 = 128)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    59649589127497217 ^ 16 ∣ n ∧ n.factorization 59649589127497217 % 128 ≠ 64 ∧
    5704689200685129054721 ^ 8 ∣ n ∧ n.factorization 5704689200685129054721 % 128 ≠ 64 := by
  have he : n.factorization 2 % (2 * 128) = 128 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF1_dvd : 59649589127497217 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF2_dvd : 5704689200685129054721 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF1n : 59649589127497217 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF1_dvd he
  have hF2n : 5704689200685129054721 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF2_dvd he
  have h1_733 : n.factorization 59649589127497217 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 732) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 733 (by norm_num) (by norm_num) (by decide))
  have h1_17 : n.factorization 59649589127497217 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 13) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h1_97 : n.factorization 59649589127497217 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 64) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 97 (by norm_num) (by norm_num) (by decide))
  have h1_113 : n.factorization 59649589127497217 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 71) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 113 (by norm_num) (by norm_num) (by decide))
  have h1_1409 : n.factorization 59649589127497217 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_F7_1 hF1n (by norm_num)
      (dvd_pow_add_one_mod (r := 208) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 1409 (by norm_num) (by norm_num) (by decide))
  have hx1_2 := lift_power_of_two (by decide) (one_dvd _) h1_733
  have hx1_4 := lift_power_of_two (by decide) hx1_2 h1_17
  have hx1_8 := lift_power_of_two (by decide) hx1_4 h1_97
  have hx1_16 := lift_power_of_two (by decide) hx1_8 h1_113
  have h2_7 : n.factorization 5704689200685129054721 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge prime_F7_2 hF2n
      (r := 223) (q := 7) (by norm_num) (by norm_num) h223 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 6) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h2_277 : n.factorization 5704689200685129054721 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 217) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 277 (by norm_num) (by norm_num) (by decide))
  have h2_17 : n.factorization 5704689200685129054721 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h2_769 : n.factorization 5704689200685129054721 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 751) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 769 (by norm_num) (by norm_num) (by decide))
  have hx2_2 := lift_power_of_two (by decide) (one_dvd _) h2_7
  have hx2_4 := lift_power_of_two (by decide) hx2_2 h2_277
  have hx2_8 := lift_power_of_two (by decide) hx2_4 h2_17
  exact ⟨power_divides hn prime_F7_1 hF1n hx1_16, h1_1409,
    power_divides hn prime_F7_2 hF2n hx2_8, h2_769⟩

-- Branch H2 (a % 512 = 256): F_8 prime power.
theorem fermat8_powers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (ha : padicValNat 2 n % 512 = 256)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    1238926361552897 ^ 8 ∣ n ∧
    n.factorization 1238926361552897 % 32 ≠ 16 ∧
    n.factorization 1238926361552897 % 64 ≠ 32 := by
  have he : n.factorization 2 % (2 * 256) = 256 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 1238926361552897 ∣ 2 ^ 256 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 1238926361552897 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1_3 : n.factorization 1238926361552897 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge prime_F8_1 hFn
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h2_5 : n.factorization 1238926361552897 % (2 * 2) ≠ 2 :=
    excluded_residue_pair hn hS hge prime_F8_1 hFn
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 2) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h4_17 : n.factorization 1238926361552897 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h16_929 : n.factorization 1238926361552897 % (2 * 16) ≠ 16 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 656) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 929 (by norm_num) (by norm_num) (by decide))
  have h32_257 : n.factorization 1238926361552897 % (2 * 32) ≠ 32 :=
    excluded_residue hn prime_F8_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 44) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 257 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_3
  have hx4 := lift_power_of_two (by decide) hx2 h2_5
  have hx8 := lift_power_of_two (by decide) hx4 h4_17
  exact ⟨power_divides hn prime_F8_1 hFn hx8, h16_929, h32_257⟩

-- Branch H3 (a % 1024 = 512): F_9 prime power.
theorem fermat9_powers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 1024 = 512)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    2424833 ^ 4 ∣ n ∧ n.factorization 2424833 % 16 ≠ 8 := by
  have he : n.factorization 2 % (2 * 512) = 512 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF_dvd : 2424833 ∣ 2 ^ 512 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hFn : 2424833 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF_dvd he
  have h1_107 : n.factorization 2424833 % (2 * 1) ≠ 1 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 106) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 107 (by norm_num) (by norm_num) (by decide))
  have h2_13 : n.factorization 2424833 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 13 (by norm_num) (by norm_num) (by decide))
  have h8_97 : n.factorization 2424833 % (2 * 8) ≠ 8 :=
    excluded_residue hn prime_F9_1 hFn (by norm_num)
      (dvd_pow_add_one_mod (r := 27) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 97 (by norm_num) (by norm_num) (by decide))
  have hx2 := lift_power_of_two (by decide) (one_dvd _) h1_107
  have hx4 := lift_power_of_two (by decide) hx2 h2_13
  exact ⟨power_divides hn prime_F9_1 hFn hx4, h8_97⟩

-- Branch H4 (1024 | a): high Fermat kernel prime (adapted from @jaredsaintaubin PR #39881).
theorem high_fermat_factor_10 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (ha : 1024 ∣ padicValNat 2 n) (ha0 : padicValNat 2 n ≠ 0) :
    ∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1 := by
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd ha0
  have hk : 10 ≤ k := by
    by_contra! hsmall
    obtain ⟨u, hu⟩ := ht
    rw [he, hu] at ha
    interval_cases k <;> norm_num at ha <;> omega
  have hF3 : Nat.fermatNumber k % 3 = 2 := by
    obtain ⟨i, hi⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hpow : (2 : ℕ) ^ 2 ^ k % 3 = 1 := by
      rw [hi, pow_succ', pow_mul, Nat.pow_mod]
      norm_num
    unfold Nat.fermatNumber
    omega
  obtain ⟨z, hzp, hzF, hz3⟩ := exists_prime_mod3 _ hF3
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt k z (by omega) hzp hzF
  have hpow : 8 ≤ (2 : ℕ) ^ (k + 2) := le_trans (by decide : 8 ≤ (2 : ℕ) ^ 3)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hzbig : 5 < z := by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; exact hzp.ne_one hb
    have hbpos : 1 ≤ b := by omega
    have := Nat.mul_le_mul_right (2 ^ (k + 2)) hbpos
    simp only [one_mul] at this
    omega
  have hroot : z ∣ 2 ^ padicValNat 2 n + 1 := by
    have hmul := ht.nat_add_dvd_pow_add_pow ((2 : ℕ) ^ 2 ^ k) 1
    rw [one_pow, ← pow_mul, ← he] at hmul
    exact hzF.trans hmul
  obtain ⟨K, K', P, hP, hK, -, -, E, hm⟩ := setup7 hn hS h2
  obtain ⟨-, hrootP, hsingle, -, -, -, -, -⟩ := facts hP hK E
  have hout : ∀ p : ℕ, p < 2626 → p ∉ S := fun p hp hs => absurd (hge p hs) (not_le.mpr hp)
  have hfive : 5 ∈ P := (hm 5).mpr ⟨by norm_num, by decide, h5, hout 5 (by decide)⟩
  have hzS : z ∈ S := by
    by_contra hno
    have hzp' := hrootP z hzp (by omega) hno hroot
    have heq := hsingle 3 (by decide) (by decide) (hout 3 (by decide)) z hzp' 5 hfive
      (by omega) (by decide)
    omega
  exact ⟨k, t, z, hk, ht, he, hzS, hz3, hzF, ⟨b, by rw [hb, Nat.add_sub_cancel, mul_comm]⟩⟩

end Erdos1052C22

-- Case H1: a % 256 = 128 with forced F_7 prime powers and kernel bounds.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 256 = 128 →
    59649589127497217 ^ 16 ∣ n → n.factorization 59649589127497217 % 128 ≠ 64 →
    5704689200685129054721 ^ 8 ∣ n → n.factorization 5704689200685129054721 % 128 ≠ 64 →
    padicValNat 2 n ≤ A

-- Case H2: a % 512 = 256 with forced F_8 prime power and kernel bounds.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 512 = 256 →
    1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 →
    n.factorization 1238926361552897 % 64 ≠ 32 →
    padicValNat 2 n ≤ A

-- Case H3: a % 1024 = 512 with forced F_9 prime power and kernel bounds.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    padicValNat 2 n ≤ A

-- Case H4: 1024 | a with forced high Fermat kernel prime and kernel bounds.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64
    h31 hl h223 h607 h48 hthick hc2 h128 => ?_⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have ha0 : padicValNat 2 n ≠ 0 := by intro h0; rw [h0] at h48; exact absurd h48 (by norm_num)
  obtain ⟨hc44, hge2626, hexsmall⟩ := Erdos1052C22.thick_kernel_bounds hadm1 hadm2 hthick hc2
  have hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n := by
    intro q hqp hqlt hqout hqn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqout
    exact hqout (hl q hqp hqn hqlt)
  by_cases ha1 : padicValNat 2 n % 256 = 128
  · obtain ⟨hF1, hF1m, hF2, hF2m⟩ :=
      Erdos1052C22.fermat7_powers h hS hge2626 h2 h223 ha1 hforb
    exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48 hthick
      hc2 hc44 hge2626 hexsmall ha1 hF1 hF1m hF2 hF2m).trans
      (le_trans (le_max_left _ _) (le_max_left _ _))
  · by_cases ha2 : padicValNat 2 n % 512 = 256
    · obtain ⟨hF, hFm1, hFm2⟩ :=
        Erdos1052C22.fermat8_powers h hS hge2626 h2 h5 h19 ha2 hforb
      exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48 hthick
        hc2 hc44 hge2626 hexsmall ha2 hF hFm1 hFm2).trans
        (le_trans (le_max_right _ _) (le_max_left _ _))
    · by_cases ha3 : padicValNat 2 n % 1024 = 512
      · obtain ⟨hF, hFm⟩ := Erdos1052C22.fermat9_powers h h2 ha3 hforb
        exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48
          hthick hc2 hc44 hge2626 hexsmall ha3 hF hFm).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · have h1024 : 1024 ∣ padicValNat 2 n := Erdos1052C22.dvd_1024_of_128 h128 ha1 ha2 ha3
        have hferm := Erdos1052C22.high_fermat_factor_10 h hS hge2626 h2 h5 h1024 ha0
        exact (hA4 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl h223 h607 h48
          hthick hc2 hc44 hge2626 hexsmall h1024 hferm).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
