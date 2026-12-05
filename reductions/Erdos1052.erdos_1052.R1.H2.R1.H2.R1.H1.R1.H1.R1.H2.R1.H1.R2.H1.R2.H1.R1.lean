import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.H1.R1

The step is the branch `e % 32 = 16` (`e = n.factorization 65537`, so `e / 16` is odd) of reduction `..R2.H1.R2`.
Proved here from the tools of that reduction, with no extra hypothesis: for every odd `u` in
3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205 we have `e % (2 * (16 * u)) ≠ 16 * u`, i.e. `u ∤ e / 16`.
If `e % (2 * (16 * u)) = 16 * u` then `65537 ^ (16 * u) + 1` divides the unitary factor `65537 ^ e + 1`, hence `2 * n`,
and the prime `c` below divides it, hence divides `n`; each case is impossible:
* `c` below 5057 and outside the list 2, 3, 5, 7, 19, 31, 223, 607, 3967:
  u = 3: 193; 13: 1249; 29: 929; 35: 4481; 43: 4129; 53: 1697; 83: 2657;
* `c` below 25000, so simple, and `c + 1` (which divides `2 * n`) has a prime factor below 5057 outside the list:
  u = 61: 5857 (29 ∣ 5858); 101: 9697 (13 ∣ 9698); 205: 19681 (13 ∣ 19682);
* `c` below 25000, so simple, and `3 ∣ c + 1`, while 3 already has the simple source 5 (`3 ∣ 5 + 1`), so `9 ∣ n`:
  u = 11: 14081; 161: 5153; 191: 6113.
`H1` and `H2` are the step with these thirteen exclusions added, split on `n.factorization 4365089 % 4`
(it is even by hypothesis): `H1` is the case `≡ 2 (mod 4)`, `H2` the case `4 ∣ n.factorization 4365089`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2 (ufactor_dvd odd_prime_dvd layer_dvd simple_fact wl_layer dup_layer small_not_sq
  below_floor_not_sq pow_pow_dvd)

-- c below 5057 outside the list divides 65537 ^ (16 * u) + 1.
theorem e_wl {n c u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (hz : 65537 ∣ n) (hc : c.Prime) (hlt : c < 5057)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607 ∧ c ≠ 3967)
    (hcd : c ∣ (65537 ^ 16) ^ u + 1) : n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u :=
  wl_layer h hw (by norm_num) hz hc hlt hne (pow_pow_dvd hcd)

-- c below 25000 (so simple) divides 65537 ^ (16 * u) + 1 and c + 1 has a prime factor q below 5057 outside the list.
theorem e_fb {n c q u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (hz : 65537 ∣ n) (hc : c.Prime) (hc2 : c ≠ 2) (hclt : c < 25000) (hcd : c ∣ (65537 ^ 16) ^ u + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 5057)
    (hne : q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 607 ∧ q ≠ 3967)
    (hqc : q ∣ c + 1) : n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u := by
  intro hl
  have hcn : c ∣ n := layer_dvd h (by norm_num) hz hc hc2 (pow_pow_dvd hcd) hl
  have f1 : n.factorization c = 1 := simple_fact h.2.ne' hc hcn (below_floor_not_sq hS hfloor hc hc2 hclt)
  have hu := ufactor_dvd h hc hcn
  rw [f1, pow_one] at hu
  have hqn : q ∣ n := odd_prime_dvd hq hq2 (hqc.trans hu)
  rcases hw q hq hqn hqlt with e | e | e | e | e | e | e | e | e <;> omega

-- c below 25000 (so simple) divides 65537 ^ (16 * u) + 1 and 3 ∣ c + 1: then 3 has two sources, c and 5.
theorem e_dup {n c u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z) (h5 : 5 ∣ n) (hz : 65537 ∣ n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hclt : c < 25000) (hcd : c ∣ (65537 ^ 16) ^ u + 1)
    (h3c : 3 ∣ c + 1) : n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u := by
  intro hl
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have hcn : c ∣ n := layer_dvd h (by norm_num) hz hc hc2 (pow_pow_dvd hcd) hl
  have f1 : n.factorization c = 1 := simple_fact h.2.ne' hc hcn (below_floor_not_sq hS hfloor hc hc2 hclt)
  have hk : n.factorization c % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) hc hc5 hcn (d := 1) (by rw [pow_one]; exact h3c)
  rw [f1] at hk
  exact hk (by norm_num)

theorem ex_3 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 3)) ≠ 16 * 3 :=
  e_wl h hw hz (c := 193) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_11 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 11)) ≠ 16 * 11 :=
  e_dup h hS hadm1 hfloor h5 hz (c := 14081) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num)

theorem ex_13 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 13)) ≠ 16 * 13 :=
  e_wl h hw hz (c := 1249) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_29 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 29)) ≠ 16 * 29 :=
  e_wl h hw hz (c := 929) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_35 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 35)) ≠ 16 * 35 :=
  e_wl h hw hz (c := 4481) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_43 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 43)) ≠ 16 * 43 :=
  e_wl h hw hz (c := 4129) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_53 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 53)) ≠ 16 * 53 :=
  e_wl h hw hz (c := 1697) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_61 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 61)) ≠ 16 * 61 :=
  e_fb h hS hfloor hw hz (c := 5857) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem ex_83 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 83)) ≠ 16 * 83 :=
  e_wl h hw hz (c := 2657) (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem ex_101 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 101)) ≠ 16 * 101 :=
  e_fb h hS hfloor hw hz (c := 9697) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem ex_161 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 161)) ≠ 16 * 161 :=
  e_dup h hS hadm1 hfloor h5 hz (c := 5153) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num)

theorem ex_191 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 191)) ≠ 16 * 191 :=
  e_dup h hS hadm1 hfloor h5 hz (c := 6113) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num)

theorem ex_205 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hfloor : ∀ z ∈ S, 25000 ≤ z)
    (hw : (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967))
    (h5 : 5 ∣ n) (hz : 65537 ∣ n) : n.factorization 65537 % (2 * (16 * 205)) ≠ 16 * 205 :=
  e_fb h hS hfloor hw hz (c := 19681) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    2 ∣ n.factorization 4365089 → 4365089 ^ 2 ∣ n → n.factorization 4365089 % 16 ≠ 8 → n.factorization 4365089 % 32 ≠ 16 →
    n.factorization 4365089 % 64 ≠ 32 → n.factorization 4365089 % 256 ≠ 128 → n.factorization 4365089 % 1024 ≠ 512 →
    n.factorization 4365089 % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u) →
    n.factorization 4365089 % 4 = 2 →
    padicValNat 2 n ≤ A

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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    2 ∣ n.factorization 4365089 → 4365089 ^ 2 ∣ n → n.factorization 4365089 % 16 ≠ 8 → n.factorization 4365089 % 32 ≠ 16 →
    n.factorization 4365089 % 64 ≠ 32 → n.factorization 4365089 % 256 ≠ 128 → n.factorization 4365089 % 1024 ≠ 512 →
    n.factorization 4365089 % 4096 ≠ 2048 →
    (∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u) →
    4 ∣ n.factorization 4365089 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n h hsq S hS hadm1 hprod h4 h3n h5 h7 h19 hN h16 h64 h31 hw h223 h607 h3967 h80 hprod5 hfloor h8191 h8191sq h32 hd1 h65 he16 he64 he128 hd2 he32 hy2 hysq hy16 hy32 hy64 hy256 hy1024 hy4096
  have hz : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 two_ne_zero) ((hS 65537).mp h65).2.2
  have hex : ∀ u ∈ ({3, 11, 13, 29, 35, 43, 53, 61, 83, 101, 161, 191, 205} : Finset ℕ),
      n.factorization 65537 % (2 * (16 * u)) ≠ 16 * u := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ex_3 h hS hadm1 hfloor hw h5 hz
    · exact ex_11 h hS hadm1 hfloor hw h5 hz
    · exact ex_13 h hS hadm1 hfloor hw h5 hz
    · exact ex_29 h hS hadm1 hfloor hw h5 hz
    · exact ex_35 h hS hadm1 hfloor hw h5 hz
    · exact ex_43 h hS hadm1 hfloor hw h5 hz
    · exact ex_53 h hS hadm1 hfloor hw h5 hz
    · exact ex_61 h hS hadm1 hfloor hw h5 hz
    · exact ex_83 h hS hadm1 hfloor hw h5 hz
    · exact ex_101 h hS hadm1 hfloor hw h5 hz
    · exact ex_161 h hS hadm1 hfloor hw h5 hz
    · exact ex_191 h hS hadm1 hfloor hw h5 hz
    · exact ex_205 h hS hadm1 hfloor hw h5 hz
  have hcase : n.factorization 4365089 % 4 = 2 ∨ 4 ∣ n.factorization 4365089 := by
    clear * - hy2
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n h hsq S hS hadm1 hprod h4 h3n h5 h7 h19 hN h16 h64 h31 hw h223 h607 h3967 h80 hprod5 hfloor h8191 h8191sq h32 hd1 h65 he16 he64 he128 hd2 he32 hy2 hysq hy16 hy32 hy64 hy256 hy1024 hy4096 hex hc) (le_max_left _ _)
  · exact le_trans (hA2 n h hsq S hS hadm1 hprod h4 h3n h5 h7 h19 hN h16 h64 h31 hw h223 h607 h3967 h80 hprod5 hfloor h8191 h8191sq h32 hd1 h65 he16 he64 he128 hd2 he32 hy2 hysq hy16 hy32 hy64 hy256 hy1024 hy4096 hex hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H1_R1
