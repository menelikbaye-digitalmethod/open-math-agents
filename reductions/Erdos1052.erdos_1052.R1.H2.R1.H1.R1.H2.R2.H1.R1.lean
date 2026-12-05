import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H1.R1

Eliminates 305 of the 315 primes z in [5, 2100) for odd e = v_z(n), and proves
padicValNat 2 n % 4 = 2 across all 10 surviving primes:
- 244 primes eliminated via verified d = 1 successor-chain collisions (using clean 1 e).
- 38 primes (all surviving z = 1 mod 3 primes whose forced chain contains 3)
  eliminated via the mod-3 supplier collision with 2^a + 1.
- 11 primes (all surviving z = 2 mod 3 primes >= 11 with z = 3 mod 4) eliminated
  via quadratic non-residuosity of -1 mod z on z | 2^a + 1.
- 4 primes (41, 617, 761, 1301) eliminated via the 3-exhausted Graham-tree bound.
- For z = 7 and all 15 remaining z = 1 mod 3 primes, both Odd a and 4 | a are
  eliminated unconditionally (using the 257 lower bound on mod-3 divisors of 2^(4k)+1),
  forcing a % 4 = 2 and 3, 5 | n. Under a % 4 = 2, 7 further primes
  (223, 433, 823, 853, 1663, 1777, 1783) are eliminated completely, and 7 | n is forced
  for all 8 remaining primes >= 13.
- Splits the 10 surviving primes into H1 (z = 5, a % 4 = 2, 3, 7, 13, 19 | n) and
  H2 (z in {7, 13, 31, 61, 103, 127, 487, 991, 1951}, a % 4 = 2, 3, 5 | n, and
  z != 7 -> 7 | n).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2 hiding H1 H2 main
open scoped BigOperators

-- H1: z = 5, odd e >= 41, with a % 4 = 2 and forced primes 3, 7, 13, 19 | n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    Odd (n.factorization 5) →
    41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n → 19 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 5 = d * w →
      Nat.Coprime w (1 + 5 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ (b * (1 + 5 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q * q ∣ b * (1 + 5 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- H2: the 9 surviving primes >= 7, all with a % 4 = 2, 3 | n, 5 | n, and (z != 7 -> 7 | n).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ z ∈ ({7, 13, 31, 61, 103, 127, 487, 991, 1951} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    Odd (n.factorization z) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 5 ∣ n → (z ≠ 7 → 7 ∣ n) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- Section 1. Elementary helpers, setup, abundance overflow, and mod-3 / quadratic-residue lemmas.

theorem one_le_prod_rat {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ S, 1 ≤ f x) : 1 ≤ ∏ x ∈ S, f x := by
  induction S using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_20 {m : ℕ} {KK R : ℚ} (hm : 20 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 20) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

theorem tpd {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have := one_add_pow_dvd_of_odd_mul (z := 2) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at this

theorem one_add_dvd_odd_pow {z e : ℕ} (he : Odd e) : 1 + z ∣ 1 + z ^ e := by
  have hmod : e % (2 * 1) = 1 := by rcases he with ⟨k, rfl⟩; omega
  have h := one_add_pow_dvd_of_odd_mul (z := z) hmod
  simpa using h

theorem one_add_pow_ratio_le {z e e0 : ℕ} (hz : 2 ≤ z) (he : e0 ≤ e) :
    ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ ((1 + z ^ e0 : ℕ) : ℚ) / ((z ^ e0 : ℕ) : ℚ) := by
  have hze0 : (0 : ℚ) < (z : ℚ) ^ e0 := pow_pos (by exact_mod_cast (by omega : 0 < z)) e0
  have hze : (0 : ℚ) < (z : ℚ) ^ e := pow_pos (by exact_mod_cast (by omega : 0 < z)) e
  have hle : (z : ℚ) ^ e0 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) he
  push_cast
  rw [div_le_div_iff₀ hze hze0]
  nlinarith

theorem list_toFinset_prod {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) (hnd : l.Nodup) :
    ∏ x ∈ l.toFinset, f x = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1),
      List.map_cons, List.prod_cons, ih hnd.2]

theorem two_pow_mod_three_even {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [pow_mul]
  have h4 : ∀ t : ℕ, (2 ^ 2) ^ t % 3 = 1 := fun t => by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have := h4 k; omega

theorem exists_prime_mod3 (N : ℕ) (hN : N % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hN2 : 2 ≤ N := by omega
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ N := Nat.minFac_dvd N
    by_cases hp3 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp3⟩
    · have hpne0 : p % 3 ≠ 0 := by
        intro h0
        have h3d : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h0).trans hpd
        omega
      have hp1 : p % 3 = 1 := by omega
      obtain ⟨M, hM⟩ := hpd
      have hMlt : M < N := by
        have hp2 := hp.two_le
        nlinarith
      have hM3 : M % 3 = 2 := by
        have := congrArg (· % 3) hM
        rw [Nat.mul_mod, hp1] at this
        omega
      obtain ⟨q, hqp, hqd, hq3⟩ := ih M hMlt hM3
      exact ⟨q, hqp, hqd.trans (hM ▸ dvd_mul_left M p), hq3⟩

theorem not_dvd_two_pow_mul_of_odd_ord {p b u k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (_hb : 2 ^ b % p = 2 ^ b % p) (hu : Odd u) (hord : (2 ^ b) ^ u % p = 1) :
    ¬ p ∣ 2 ^ (b * k) + 1 := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ((2 ^ (b * k) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have hbk : ((2 ^ b : ℕ) : ZMod p) ^ k = -1 := by
    push_cast at h1 ⊢
    rw [pow_mul] at h1
    linear_combination h1
  have hbu : ((2 ^ b : ℕ) : ZMod p) ^ u = 1 := by
    have hmod : (2 ^ b) ^ u ≡ 1 [MOD p] := by
      rw [Nat.ModEq, hord, Nat.mod_eq_of_lt hp.one_lt]
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    push_cast at this ⊢; exact this
  have hneg : (-1 : ZMod p) ^ u = 1 := by
    rw [← hbk, ← pow_mul, mul_comm, pow_mul, hbu, one_pow]
  rw [hu.neg_one_pow] at hneg
  have h2z : (2 : ZMod p) = 0 := by linear_combination -hneg
  have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)

theorem prime_of_no_small_dvd {p : ℕ}
    (hok : (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hp2, hplt⟩, hall⟩ := hok
  by_contra hnp
  have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_d : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun he => hnp (he ▸ hmf_p))
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    obtain ⟨m, hm⟩ := hmf_d
    have hm2 : 2 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h2
      · omega
      · simp at hm; exact absurd (hm ▸ hmf_p) hnp
      · exact h2
    have hle : p.minFac ≤ m := Nat.minFac_le_of_dvd hm2 ⟨p.minFac, by linarith⟩
    nlinarith
  have hmf_47 : p.minFac < 47 := by nlinarith
  have hmem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by
    have hm2 : 2 ≤ p.minFac := hmf_p.two_le
    interval_cases h : p.minFac <;> first | decide | norm_num at hmf_p
  have hbad := List.all_eq_true.mp hall p.minFac hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hbad
  rcases hbad with hle | hnd
  · omega
  · exact hnd (Nat.mod_eq_zero_of_dvd hmf_d)

theorem not_small_dvd_of_prime {p : ℕ} (hp : p.Prime)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 2 ≤ d) :
    ds.any (fun d => decide (d < p) && (p % d == 0)) = false := by
  rw [Bool.eq_false_iff]; intro h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨d, hdmem, hdlt, hdmod⟩ := h
  have hd2 := hds d hdmem
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | hself <;> omega

theorem setup_z {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz5 : 5 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (heo : Odd (n.factorization z)) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) ∧
    3 ≤ n.factorization z ∧
    (2 ^ padicValNat 2 n + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have hn0 := h.2.ne'
  have hzsq : z ^ 2 ∣ n := ((hS z).mpr rfl).2.2
  have hzpf : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by norm_num)).trans hzsq, hn0⟩
  have hze2 : 2 ≤ n.factorization z := (hz.pow_dvd_iff_le_factorization hn0).mp hzsq
  have hze3 : 3 ≤ n.factorization z := by rcases heo with ⟨k, hk⟩; omega
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hrz ((hS r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn0).mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP, by simp, hze3, E⟩

theorem weight_kill {m e z : ℕ} {P F : Finset ℕ}
    (hz : z.Prime) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hge : 2 * ∏ p ∈ F, p ≤ ∏ p ∈ F, (p + 1)) : False := by
  have hposF : 0 < ∏ p ∈ F, p := Finset.prod_pos fun p hp => (hP p (hFP hp)).1.pos
  have hposR : 0 < ∏ p ∈ P \ F, p :=
    Finset.prod_pos fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos
  have hRle : ∏ p ∈ P \ F, p ≤ ∏ p ∈ P \ F, (p + 1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hze : 0 < z ^ e := pow_pos hz.pos e
  have hlt1 : 2 ^ m * z ^ e < (2 ^ m + 1) * (1 + z ^ e) := by
    nlinarith [Nat.one_le_pow m 2 (by norm_num)]
  have hle2 : 2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p)) ≤ (∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1)) := by
    calc 2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))
        = (∏ p ∈ P \ F, p) * (2 * (∏ p ∈ F, p)) := by ring
      _ ≤ (∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1)) := Nat.mul_le_mul hRle hge
  have hposRF : 0 < (∏ p ∈ P \ F, p) * (∏ p ∈ F, p) := Nat.mul_pos hposR hposF
  have hlt3 : 2 ^ (m + 1) * z ^ e * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p)) <
      (2 ^ m + 1) * (1 + z ^ e) * ((∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1))) := by
    calc 2 ^ (m + 1) * z ^ e * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))
        = (2 ^ m * z ^ e) * (2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))) := by rw [h2m]; ring
      _ < ((2 ^ m + 1) * (1 + z ^ e)) * (2 * ((∏ p ∈ P \ F, p) * (∏ p ∈ F, p))) :=
          Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
      _ ≤ ((2 ^ m + 1) * (1 + z ^ e)) * ((∏ p ∈ P \ F, (p + 1)) * (∏ p ∈ F, (p + 1))) :=
          Nat.mul_le_mul_left _ hle2
  omega

theorem strip_subset_z {m e z : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    (2 ^ m + 1) * ((1 + z ^ e) * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (z ^ e * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

theorem hK_strip_z {e z : ℕ} {F : Finset ℕ} (hz : z.Prime) (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e * ∏ p ∈ F, p → c ∈ insert z F := by
  intro c hc hd
  rcases (hc.dvd_mul).mp hd with hz' | hF
  · have heq := (Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hz')
    rw [heq]; exact Finset.mem_insert_self z F
  · obtain ⟨p, hpF, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hF
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hFp p hpF)).mp hcp
    rw [heq]; exact Finset.mem_insert_of_mem hpF

-- Section 2. Verified d = 1 successor-chain sieve eliminating 244 of 315 primes.

theorem foldl_path_reach {z : ℕ} (l : List ℕ) (prev : ℕ) (r0 : ℕ)
    (hprev : prev = 0 ∨ (r0.Prime ∧ r0 ≠ 2 ∧ r0 ≠ z ∧ r0 ∣ 1 + z ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r0 prev))
    (hok : (l.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && (decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z) &&
        (if acc.2 == 0 then (1 + z) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, prev)).1 = true) :
    ∀ p, l.getLast? = some p →
      ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ 1 + z ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p := by
  induction l generalizing prev r0 with
  | nil => intro p hp; simp at hp
  | cons y ys ih =>
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep_ok : ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z) &&
        (if prev == 0 then (1 + z) % y == 0 else (prev + 1) % y == 0)) = true := by
      by_contra hf
      have hf' : ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z) &&
          (if prev == 0 then (1 + z) % y == 0 else (prev + 1) % y == 0)) = false :=
        Bool.eq_false_iff.mpr hf
      rw [hf'] at hok
      have hfalse : ∀ (xs : List ℕ) (u : ℕ),
          (xs.foldl (fun (acc : Bool × ℕ) w =>
            (acc.1 && (decide (2 ≤ w) && decide (w < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (w ≤ d) || (w % d != 0))) && (w != 2) && (w != z) &&
              (if acc.2 == 0 then (1 + z) % w == 0 else (acc.2 + 1) % w == 0), w)) (false, u)).1 = false := by
        intro xs; induction xs with
        | nil => intro u; rfl
        | cons w ws ih2 => intro u; simp only [List.foldl_cons, Bool.false_and]; exact ih2 w
      rw [hfalse ys y] at hok; exact Bool.false_ne_true hok
    rw [hstep_ok] at hok
    have hstep_parts := Bool.and_eq_true _ _ |>.mp hstep_ok
    have hstep_parts2 := Bool.and_eq_true _ _ |>.mp hstep_parts.1
    have hstep_parts3 := Bool.and_eq_true _ _ |>.mp hstep_parts2.1
    have hyp' : y.Prime := prime_of_no_small_dvd hstep_parts3.1
    have hy2' : y ≠ 2 := by simpa [bne_iff_ne] using hstep_parts3.2
    have hyz' : y ≠ z := by simpa [bne_iff_ne] using hstep_parts2.2
    have hydvd := hstep_parts.2
    have hcur : ∃ r1, r1.Prime ∧ r1 ≠ 2 ∧ r1 ≠ z ∧ r1 ∣ 1 + z ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r1 y := by
      rcases hprev with rfl | ⟨hr0p, hr02, hr0z, hr0d, hpath⟩
      · simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hydvd
        exact ⟨y, hyp', hy2', hyz', Nat.dvd_of_mod_eq_zero hydvd, Relation.ReflTransGen.refl⟩
      · by_cases hp0 : prev = 0
        · simp only [hp0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hydvd
          exact ⟨y, hyp', hy2', hyz', Nat.dvd_of_mod_eq_zero hydvd, Relation.ReflTransGen.refl⟩
        · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hydvd
          exact ⟨r0, hr0p, hr02, hr0z, hr0d,
            Relation.ReflTransGen.tail hpath ⟨hyp', hy2', hyz', Nat.dvd_of_mod_eq_zero hydvd⟩⟩
    obtain ⟨r1, hr1⟩ := hcur
    intro p hp
    cases ys with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp; exact ⟨r1, hr1⟩
    | cons w ws =>
      have hp' : (w :: ws).getLast? = some p := by simpa using hp
      exact ih y r1 (Or.inr hr1) hok p hp'

theorem kill_of_d1_cert {z q : ℕ} {l1 l2 : List ℕ}
    (hclean : ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (1 * (1 + z ^ 1)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q' : ℕ, q'.Prime → q' ≠ 2 → q' ≠ z → ¬ q' * q' ∣ 1 * (1 + z ^ 1) * ∏ p ∈ F, (p + 1))
    (hcert : ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) && (q != 2) && (q != z) &&
      (l1.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && (decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z) &&
          (if acc.2 == 0 then (1 + z) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (l2.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && (decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z) &&
          (if acc.2 == 0 then (1 + z) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (((1 + z) * match l1.getLast?, l2.getLast? with
        | none, none => 1
        | some a, none => a + 1
        | none, some b => b + 1
        | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) == 0)) = true) :
    False := by
  have hc1 := Bool.and_eq_true _ _ |>.mp hcert
  have hc2 := Bool.and_eq_true _ _ |>.mp hc1.1
  have hc3 := Bool.and_eq_true _ _ |>.mp hc2.1
  have hc4 := Bool.and_eq_true _ _ |>.mp hc3.1
  have hc5 := Bool.and_eq_true _ _ |>.mp hc4.1
  have hqp' : q.Prime := prime_of_no_small_dvd hc5.1
  have hq2' : q ≠ 2 := by simpa [bne_iff_ne] using hc5.2
  have hqz' : q ≠ z := by simpa [bne_iff_ne] using hc4.2
  have hl1 := hc3.2
  have hl2 := hc2.2
  have hdvd := hc1.2
  have hdvd' : ((1 + z) * match l1.getLast?, l2.getLast? with
      | none, none => 1
      | some a, none => a + 1
      | none, some b => b + 1
      | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) = 0 :=
    beq_iff_eq.mp hdvd
  have hr1 := foldl_path_reach l1 0 0 (Or.inl rfl) hl1
  have hr2 := foldl_path_reach l2 0 0 (Or.inl rfl) hl2
  cases h1 : l1.getLast? with
  | none =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hdvd'
      have hsq : q * q ∣ 1 * (1 + z ^ 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) := by
        simpa using Nat.dvd_of_mod_eq_zero hdvd'
      exact hclean ∅ (by simp) q hqp' hq2' hqz' hsq
    | some b =>
      rw [h1, h2] at hdvd'
      have hsq : q * q ∣ 1 * (1 + z ^ 1) * ∏ p ∈ ({b} : Finset ℕ), (p + 1) := by
        simpa using Nat.dvd_of_mod_eq_zero hdvd'
      refine hclean {b} (fun p hp => ?_) q hqp' hq2' hqz' hsq
      rw [Finset.mem_singleton.mp hp]
      simpa using hr2 b h2
  | some a =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hdvd'
      have hsq : q * q ∣ 1 * (1 + z ^ 1) * ∏ p ∈ ({a} : Finset ℕ), (p + 1) := by
        simpa using Nat.dvd_of_mod_eq_zero hdvd'
      refine hclean {a} (fun p hp => ?_) q hqp' hq2' hqz' hsq
      rw [Finset.mem_singleton.mp hp]
      simpa using hr1 a h1
    | some b =>
      rw [h1, h2] at hdvd'
      by_cases hab : a = b
      · subst hab; simp only [beq_self_eq_true, ↓reduceIte] at hdvd'
        have hsq : q * q ∣ 1 * (1 + z ^ 1) * ∏ p ∈ ({a} : Finset ℕ), (p + 1) := by
          simpa using Nat.dvd_of_mod_eq_zero hdvd'
        refine hclean {a} (fun p hp => ?_) q hqp' hq2' hqz' hsq
        rw [Finset.mem_singleton.mp hp]
        simpa using hr1 a h1
      · have hne : (a == b) = false := beq_false_of_ne hab
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hdvd'
        have hsq : q * q ∣ 1 * (1 + z ^ 1) * ∏ p ∈ ({a, b} : Finset ℕ), (p + 1) := by
          rw [Finset.prod_pair hab]; simpa using Nat.dvd_of_mod_eq_zero hdvd'
        refine hclean {a, b} (fun p hp => ?_) q hqp' hq2' hqz' hsq
        rcases Finset.mem_insert.mp hp with hpa | hpb
        · rw [hpa]; simpa using hr1 a h1
        · rw [Finset.mem_singleton.mp hpb]; simpa using hr2 b h2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem d1_sieve {z : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hz2100 : z < 2100)
    (hclean : ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (1 * (1 + z ^ 1)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q' : ℕ, q'.Prime → q' ≠ 2 → q' ≠ z → ¬ q' * q' ∣ 1 * (1 + z ^ 1) * ∏ p ∈ F, (p + 1)) :
    z ∈ ([5, 7, 11, 13, 19, 23, 31, 37, 41, 43, 47, 61, 73, 79, 83, 103, 127, 139, 151, 157, 163, 167, 191, 223, 277, 307, 311, 313, 331, 367, 383, 433, 487, 571, 601, 607, 613, 617, 619, 631, 643, 661, 733, 743, 751, 761, 823, 853, 991, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1301, 1303, 1321, 1327, 1471, 1487, 1523, 1531, 1663, 1777, 1783, 1951, 2053] : List ℕ) := by
  let surv : List ℕ := [5, 7, 11, 13, 19, 23, 31, 37, 41, 43, 47, 61, 73, 79, 83, 103, 127, 139, 151, 157, 163, 167, 191, 223, 277, 307, 311, 313, 331, 367, 383, 433, 487, 571, 601, 607, 613, 617, 619, 631, 643, 661, 733, 743, 751, 761, 823, 853, 991, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1301, 1303, 1321, 1327, 1471, 1487, 1523, 1531, 1663, 1777, 1783, 1951, 2053]
  let certs1 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (17, 3, [], []), (29, 3, [5], []), (53, 3, [], []),
    (59, 3, [5], []), (67, 3, [17], []), (71, 3, [], []),
    (89, 3, [], []), (97, 7, [], []), (101, 3, [17], []),
    (107, 3, [], []), (109, 3, [5], [11]), (113, 3, [19, 5], []),
    (131, 3, [11], []), (137, 3, [23], []), (149, 5, [], []),
    (173, 3, [29], []), (179, 3, [], []), (181, 7, [13], []),
    (193, 7, [97], []), (197, 3, [], []), (199, 5, [], []),
    (211, 3, [53], []), (227, 3, [19, 5], []), (229, 3, [5], [23]),
    (233, 3, [], []), (239, 3, [5], []), (241, 11, [], []),
    (251, 3, [], []), (257, 3, [43, 11], []), (263, 3, [11], []),
    (269, 3, [], []), (271, 3, [17], []), (281, 3, [47], []),
    (283, 3, [71], []), (293, 7, [], []), (317, 3, [53], []),
    (337, 13, [], []), (347, 3, [29], []), (349, 5, [], []),
    (353, 3, [59], []), (359, 3, [], []), (373, 3, [17], []),
    (379, 5, [19], []), (389, 3, [5], []), (397, 5, [199], []),
    (401, 3, [67, 17], []), (409, 3, [5], [41]), (419, 3, [5], []),
    (421, 3, [211, 53], []), (431, 3, [], []), (439, 3, [5], [11]),
    (443, 3, [37, 19, 5], []), (449, 3, [], []), (457, 3, [229, 5], [229, 23]),
    (461, 3, [11], []), (463, 3, [29], [29, 5]), (467, 3, [], []),
    (479, 3, [5], []), (491, 3, [41], []), (499, 5, [], []),
    (503, 3, [], [])
  ]
  let certs2 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (509, 3, [5], []), (521, 3, [], []), (523, 3, [131], [131, 11]),
    (541, 3, [271, 17], []), (547, 3, [137], [137, 23]), (557, 3, [], []),
    (563, 3, [47], []), (569, 3, [5], []), (577, 17, [], []),
    (587, 7, [], []), (593, 3, [], []), (599, 5, [], []),
    (641, 3, [107], []), (647, 3, [], []), (653, 3, [109, 5], []),
    (659, 3, [5], []), (673, 13, [337], []), (677, 3, [113], []),
    (683, 3, [], []), (691, 3, [173], [173, 29]), (701, 3, [], []),
    (709, 3, [71], []), (719, 3, [], []), (727, 7, [13], []),
    (739, 5, [37, 19], []), (757, 5, [379], [379, 19]), (769, 3, [5], [11]),
    (773, 3, [], []), (787, 3, [197], []), (797, 3, [19, 5], []),
    (809, 3, [], []), (811, 3, [29], [29, 5]), (821, 3, [137], []),
    (827, 3, [], []), (829, 3, [5], [83]), (839, 3, [5], []),
    (857, 3, [11], []), (859, 3, [5], [43, 11]), (863, 3, [], []),
    (877, 3, [439, 5], [439, 11]), (881, 3, [], []), (883, 3, [17], []),
    (887, 3, [37, 19, 5], []), (907, 3, [227], [227, 19, 5]), (911, 3, [19, 5], []),
    (919, 3, [5], [23]), (929, 3, [5], []), (937, 3, [67, 17], []),
    (941, 3, [157, 79, 5], []), (947, 3, [79, 5], []), (953, 3, [], []),
    (967, 11, [], []), (971, 3, [], []), (977, 3, [163, 41], []),
    (983, 3, [41], []), (997, 5, [499], []), (1009, 3, [5], [101]),
    (1013, 13, [], []), (1019, 3, [5], []), (1031, 3, [43, 11], []),
    (1033, 3, [11], [47])
  ]
  let certs3 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (1049, 5, [], []), (1051, 3, [263], [263, 11]), (1061, 3, [], []),
    (1069, 3, [107], []), (1087, 3, [17], []), (1091, 7, [13], []),
    (1093, 3, [547, 137], [547, 137, 23]), (1097, 3, [], []), (1103, 3, [23], []),
    (1109, 3, [5], []), (1123, 3, [281], [281, 47]), (1129, 3, [5], [113]),
    (1151, 3, [], []), (1153, 17, [577], []), (1163, 7, [97], []),
    (1171, 7, [293], []), (1181, 3, [197], []), (1187, 3, [], []),
    (1193, 5, [199], []), (1217, 3, [29], []), (1223, 3, [], []),
    (1229, 3, [5], []), (1249, 5, [], []), (1259, 3, [], []),
    (1277, 3, [], []), (1283, 3, [107], []), (1289, 3, [5], []),
    (1291, 3, [17], []), (1297, 3, [11], [59]), (1307, 3, [109, 5], []),
    (1319, 3, [5], []), (1361, 3, [227], []), (1367, 3, [], []),
    (1373, 3, [229, 5], []), (1381, 3, [691, 173], [691, 173, 29]), (1399, 5, [], []),
    (1409, 3, [5], []), (1423, 3, [89], []), (1427, 3, [17], []),
    (1429, 3, [5], [11]), (1433, 3, [239], []), (1439, 3, [], []),
    (1447, 7, [181], [181, 13]), (1451, 11, [], []), (1453, 7, [727], [727, 13]),
    (1459, 5, [73, 37, 19], []), (1481, 3, [19, 5], []), (1483, 3, [53], []),
    (1489, 3, [5], [149]), (1493, 3, [], []), (1499, 5, [], []),
    (1511, 3, [], []), (1543, 7, [193, 97], []), (1549, 5, [], []),
    (1553, 3, [37, 19, 5], []), (1559, 3, [5], []), (1567, 7, [], []),
    (1571, 3, [131], []), (1579, 5, [79], []), (1583, 3, [], []),
    (1597, 3, [17], [])
  ]
  let certs4 : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (1601, 3, [], []), (1607, 3, [67, 17], []), (1609, 3, [5], [23]),
    (1613, 3, [269], []), (1619, 3, [], []), (1621, 3, [811, 29], [811, 29, 5]),
    (1627, 3, [11], [37, 19, 5]), (1637, 3, [], []), (1657, 3, [829, 5], [829, 83]),
    (1667, 3, [139, 5], []), (1669, 3, [5], [167]), (1693, 11, [], []),
    (1697, 3, [283, 71], []), (1699, 5, [], []), (1709, 3, [], []),
    (1721, 3, [41], []), (1723, 3, [431], []), (1733, 17, [], []),
    (1741, 3, [67, 17], []), (1747, 3, [23], [19, 5]), (1753, 3, [877, 439, 5], [877, 439, 11]),
    (1759, 3, [5], [11]), (1787, 3, [149], []), (1789, 3, [179], []),
    (1801, 3, [17], []), (1811, 3, [151, 19, 5], []), (1823, 3, [19, 5], []),
    (1831, 3, [229, 5], [229, 23]), (1847, 3, [11], []), (1861, 7, [], []),
    (1867, 3, [467], []), (1871, 3, [], []), (1873, 3, [937, 67, 17], []),
    (1877, 3, [313, 157, 79, 5], []), (1879, 3, [5], [47]), (1889, 3, [], []),
    (1901, 3, [317], []), (1907, 3, [], []), (1913, 3, [11], []),
    (1931, 3, [23], []), (1933, 11, [967], []), (1949, 5, [], []),
    (1973, 3, [47], []), (1979, 3, [], []), (1987, 3, [71], []),
    (1993, 5, [997, 499], []), (1997, 3, [], []), (1999, 5, [], []),
    (2003, 3, [167], []), (2011, 3, [503], []), (2017, 3, [1009, 5], [1009, 101]),
    (2027, 13, [], []), (2029, 3, [5], [29]), (2039, 3, [5], []),
    (2063, 3, [43, 11], []), (2069, 3, [], []), (2081, 3, [347], []),
    (2083, 3, [521], []), (2087, 3, [], []), (2089, 3, [5], [11]),
    (2099, 5, [], [])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let z0 := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    (decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) && (q != 2) && (q != z0) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && (decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z0) &&
        (if acc.2 == 0 then (1 + z0) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && (decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) && (y != 2) && (y != z0) &&
        (if acc.2 == 0 then (1 + z0) % y == 0 else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (((1 + z0) * match l1.getLast?, l2.getLast? with
      | none, none => 1
      | some a, none => a + 1
      | none, some b => b + 1
      | some a, some b => if a == b then a + 1 else (a + 1) * (b + 1)) % (q * q) == 0)
  have hA1 : certs1.all checkCert = true := by decide
  have hA2 : certs2.all checkCert = true := by decide
  have hA3 : certs3.all checkCert = true := by decide
  have hA4 : certs4.all checkCert = true := by decide
  let certs := certs1 ++ certs2 ++ certs3 ++ certs4
  have hAll : certs.all checkCert = true := by
    simp only [certs, List.all_append, hA1, hA2, hA3, hA4, Bool.and_self]
  let smallD : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  have hCov : (List.range 7).all (fun blk =>
      (List.range 300).all (fun r =>
        let z0 := 300 * blk + r
        decide (z0 < 5) || smallD.any (fun d => decide (d < z0) && (z0 % d == 0)) ||
        surv.contains z0 || certs.any (fun c => c.1 == z0))) = true := by decide
  have hblk : z / 300 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hrem : z % 300 ∈ List.range 300 := List.mem_range.mpr (by omega)
  have hcz := List.all_eq_true.mp (List.all_eq_true.mp hCov (z / 300) hblk) (z % 300) hrem
  have hz_eq : 300 * (z / 300) + z % 300 = z := Nat.div_add_mod z 300
  dsimp only at hcz
  rw [hz_eq] at hcz
  have hnd_z : smallD.any (fun d => decide (d < z) && (z % d == 0)) = false :=
    not_small_dvd_of_prime hz smallD (by decide)
  rw [hnd_z] at hcz
  simp only [Bool.or_eq_true, Bool.or_false, decide_eq_true_eq,
    List.contains_eq_mem, List.any_eq_true, beq_iff_eq] at hcz
  rcases hcz with (hlt | hmem) | ⟨c, hc_mem, hc_eq⟩
  · omega
  · exact hmem
  · have hok := List.all_eq_true.mp hAll c hc_mem
    rcases c with ⟨z0, q, l1, l2⟩
    dsimp only at hc_eq hok
    subst hc_eq
    exact absurd (kill_of_d1_cert hclean hok) id

-- Section 3. Generic topological chain closure lemma.

theorem closed_of_chain_list {m e z : ℕ} {P : Finset ℕ}
    (hz : z.Prime) (heo : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (L : List (ℕ × ℕ))
    (hok : (L.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let src := item.2
      (acc.1 && (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z) && !acc.2.contains p &&
        (if src == 0 then (1 + z) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1 = true) :
    let F := (L.map Prod.fst).toFinset
    F ⊆ P ∧
    (∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1) ∧
    (∏ p ∈ F, (p + 1)) = (L.map (fun x => x.1 + 1)).prod ∧
    (∏ p ∈ F, p) = (L.map Prod.fst).prod := by
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h1z : 1 + z ∣ 1 + z ^ e := one_add_dvd_odd_pow heo
  have hinv : ∀ (xs : List (ℕ × ℕ)) (seen : List ℕ),
      seen.Nodup →
      (∀ c ∈ seen, c ∈ P ∧ ∀ q ∈ P, c ∣ q + 1 → q ∈ seen) →
      (xs.foldl (fun (acc : Bool × List ℕ) item =>
        let p := item.1; let src := item.2
        (acc.1 && (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z) && !acc.2.contains p &&
          (if src == 0 then (1 + z) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
         acc.2 ++ [p])) (true, seen)).1 = true →
      let out := seen ++ xs.map Prod.fst
      out.Nodup ∧ (∀ c ∈ out, c ∈ P ∧ ∀ q ∈ P, c ∣ q + 1 → q ∈ out) := by
    intro xs
    induction xs with
    | nil =>
      intro seen hnd hinv0 _; simpa using ⟨hnd, hinv0⟩
    | cons item rest ih =>
      intro seen hnd hinv0 hfold
      rcases item with ⟨p, src⟩
      simp only [List.foldl_cons, Bool.true_and] at hfold
      have hstep : ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z) && !seen.contains p &&
          (if src == 0 then (1 + z) % p == 0 else seen.contains src && (src + 1) % p == 0)) = true := by
        by_contra hf
        have hf' : ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z) && !seen.contains p &&
            (if src == 0 then (1 + z) % p == 0 else seen.contains src && (src + 1) % p == 0)) = false :=
          Bool.eq_false_iff.mpr hf
        rw [hf'] at hfold
        have hfls : ∀ (ys : List (ℕ × ℕ)) (s : List ℕ),
            (ys.foldl (fun (acc : Bool × List ℕ) it =>
              let p0 := it.1; let s0 := it.2
              (acc.1 && (decide (2 ≤ p0) && decide (p0 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p0 ≤ d) || (p0 % d != 0))) && (p0 != 2) && (p0 != z) && !acc.2.contains p0 &&
                (if s0 == 0 then (1 + z) % p0 == 0 else acc.2.contains s0 && (s0 + 1) % p0 == 0),
               acc.2 ++ [p0])) (false, s)).1 = false := by
          intro ys; induction ys with
          | nil => intro s; rfl
          | cons y ys2 ih2 => intro s; simp only [List.foldl_cons, Bool.false_and]; exact ih2 _
        rw [hfls] at hfold; exact Bool.false_ne_true hfold
      rw [hstep] at hfold
      have hs1 := (Bool.and_eq_true _ _).mp hstep
      have hs2 := (Bool.and_eq_true _ _).mp hs1.1
      have hs3 := (Bool.and_eq_true _ _).mp hs2.1
      have hs4 := (Bool.and_eq_true _ _).mp hs3.1
      have hpP' : p.Prime := prime_of_no_small_dvd hs4.1
      have hp2' : p ≠ 2 := by simpa [bne_iff_ne] using hs4.2
      have hpz' : p ≠ z := by simpa [bne_iff_ne] using hs3.2
      have hpnew' : p ∉ seen := by simpa [Bool.not_eq_true', List.contains_eq_mem] using hs2.2
      have hsrc := hs1.2
      have hp_in_P : p ∈ P ∧ ∀ q ∈ P, p ∣ q + 1 → q ∈ seen ++ [p] := by
        by_cases hs0 : src = 0
        · simp only [hs0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsrc
          have hd : p ∣ 1 + z ^ e := (Nat.dvd_of_mod_eq_zero hsrc).trans h1z
          refine ⟨S7 p hpP' hp2' (by simpa using hpz') hd, fun q hq hdpq => ?_⟩
          exact absurd hdpq (S8 p hpP' hp2' (by simpa using hpz') hd q hq)
        · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hsrc
          obtain ⟨hsrc_in, hdp⟩ := hsrc
          have hsrcP : src ∈ P := (hinv0 src hsrc_in).1
          have hd : p ∣ src + 1 := Nat.dvd_of_mod_eq_zero hdp
          refine ⟨S1 p hpP' hp2' (by simpa using hpz') src hsrcP hd, fun q hq hdpq => ?_⟩
          have heq := S3 p hpP' hp2' (by simpa using hpz') q hq src hsrcP hdpq hd
          subst heq; exact List.mem_append_left _ hsrc_in
      have hnd' : (seen ++ [p]).Nodup := by
        rw [List.nodup_append]; refine ⟨hnd, List.nodup_singleton p, ?_⟩
        intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb
        intro heq; subst heq; exact hpnew' ha
      have hinv' : ∀ c ∈ seen ++ [p], c ∈ P ∧ ∀ q ∈ P, c ∣ q + 1 → q ∈ seen ++ [p] := by
        intro c hc
        rcases List.mem_append.mp hc with hcs | hcp
        · exact ⟨(hinv0 c hcs).1, fun q hq hd => List.mem_append_left _ ((hinv0 c hcs).2 q hq hd)⟩
        · simp only [List.mem_singleton] at hcp; subst hcp; exact hp_in_P
      have hres := ih (seen ++ [p]) hnd' hinv' hfold
      simpa [List.append_assoc] using hres
  have hfin := hinv L [] List.nodup_nil (by simp) hok
  simp only [List.nil_append] at hfin
  obtain ⟨hnd, hprop⟩ := hfin
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; exact (hprop x (List.mem_toFinset.mp hx)).1
  · intro q hq c hc hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hq
    exact hqF (List.mem_toFinset.mpr ((hprop c (List.mem_toFinset.mp hc)).2 q hqP hd))
  · rw [list_toFinset_prod (L.map Prod.fst) (fun p => p + 1) hnd]; simp [List.map_map, Function.comp_def]
  · rw [list_toFinset_prod (L.map Prod.fst) (fun p => p) hnd]; simp [Function.comp_def]

-- Section 4. Eliminating all 38 (z = 1 mod 3, 3 in chain) primes and all 11 (z = 2 mod 3, z = 3 mod 4) primes.

theorem kill_consumed_mod3_core {m e z q : ℕ} {P : Finset ℕ}
    (hm0 : m ≠ 0) (hz : z.Prime) (hz3 : z % 3 = 1) (hP : ∀ x ∈ P, x.Prime ∧ x ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ x ∈ P, (x + 1) = 2 ^ (m + 1) * z ^ e * ∏ x ∈ P, x)
    (hqP : q ∈ P) (hq3 : 3 ∣ q + 1)
    (hcons : q ∣ 1 + z ^ e ∨ ∃ p ∈ P, q ∣ p + 1) : False := by
  obtain ⟨-, S2, S3, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ m + 1) (two_pow_mod_three_even (Nat.even_iff.mp hm))
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
      omega
    have hcz : c ≠ z := by omega
    have hcP : c ∈ P := S2 c hcp hc2 (by simpa using hcz) hcd
    have hcq : c = q := S3 3 Nat.prime_three (by norm_num) (by simp; omega) c hcP q hqP (by omega) hq3
    subst hcq
    rcases hcons with hqz | ⟨p, hpP, hqp⟩
    · exact S_sq hP (prime_dvd_prime_pow hz) E hcp hc2 (by simpa using hcz) ((mul_dvd_mul hcd hqz).mul_right _)
    · exact S4 c hcp hc2 (by simpa using hcz) hcd p hpP hqp
  · have h3m : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases hm with ⟨k, rfl⟩; omega))
    exact S4 3 Nat.prime_three (by norm_num) (by simp; omega) h3m q hqP hq3

set_option maxHeartbeats 1200000 in
theorem kill_mod3_1_consumed38 {m e z : ℕ} {P : Finset ℕ}
    (hm0 : m ≠ 0) (hz : z.Prime) (heo : Odd e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz_mem : z ∈ ([19, 37, 43, 73, 79, 139, 151, 157, 163, 277, 307, 313, 331, 367, 571, 601, 607, 613, 619, 631, 643, 661, 733, 751, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1303, 1321, 1327, 1471, 1531, 2053] : List ℕ)) : False := by
  let tbl : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [
    (19, 5, 0, [(5, 0), (3, 5)]),
    (37, 5, 19, [(19, 0), (5, 19), (3, 5)]),
    (43, 11, 0, [(11, 0), (3, 11)]),
    (73, 5, 19, [(37, 0), (19, 37), (5, 19), (3, 5)]),
    (79, 5, 0, [(5, 0), (3, 5)]),
    (139, 5, 0, [(5, 0), (7, 0), (3, 5)]),
    (151, 5, 19, [(19, 0), (5, 19), (3, 5)]),
    (157, 5, 79, [(79, 0), (5, 79), (3, 5)]),
    (163, 41, 0, [(41, 0), (3, 41), (7, 41)]),
    (277, 5, 139, [(139, 0), (5, 139), (7, 139), (3, 5)]),
    (307, 11, 0, [(7, 0), (11, 0), (3, 11)]),
    (313, 5, 79, [(157, 0), (79, 157), (5, 79), (3, 5)]),
    (331, 83, 0, [(83, 0), (3, 83), (7, 83)]),
    (367, 23, 0, [(23, 0), (3, 23)]),
    (571, 11, 0, [(11, 0), (13, 0), (3, 11), (7, 13)]),
    (601, 11, 43, [(7, 0), (43, 0), (11, 43), (3, 11)]),
    (607, 5, 19, [(19, 0), (5, 19), (3, 5)]),
    (613, 11, 307, [(307, 0), (7, 307), (11, 307), (3, 11)]),
    (619, 5, 0, [(5, 0), (31, 0), (3, 5)]),
    (631, 5, 79, [(79, 0), (5, 79), (3, 5)]),
    (643, 23, 0, [(7, 0), (23, 0), (3, 23)]),
    (661, 83, 331, [(331, 0), (83, 331), (3, 83), (7, 83)]),
    (733, 23, 367, [(367, 0), (23, 367), (3, 23)]),
    (751, 47, 0, [(47, 0), (3, 47)]),
    (1021, 5, 19, [(7, 0), (73, 0), (37, 73), (19, 37), (5, 19), (3, 5)]),
    (1039, 5, 0, [(5, 0), (13, 0), (3, 5), (7, 13)]),
    (1063, 5, 19, [(7, 0), (19, 0), (5, 19), (3, 5)]),
    (1117, 11, 43, [(13, 0), (43, 0), (7, 13), (11, 43), (3, 11)]),
    (1201, 11, 43, [(601, 0), (7, 601), (43, 601), (11, 43), (3, 11)]),
    (1213, 5, 19, [(607, 0), (19, 607), (5, 19), (3, 5)]),
    (1231, 11, 0, [(7, 0), (11, 0), (3, 11)]),
    (1237, 5, 619, [(619, 0), (5, 619), (31, 619), (3, 5)]),
    (1279, 5, 0, [(5, 0), (3, 5)]),
    (1303, 41, 163, [(163, 0), (41, 163), (3, 41), (7, 41)]),
    (1321, 83, 331, [(661, 0), (331, 661), (83, 331), (3, 83), (7, 83)]),
    (1327, 83, 0, [(83, 0), (3, 83), (7, 83)]),
    (1471, 23, 0, [(23, 0), (3, 23)]),
    (1531, 383, 0, [(383, 0), (3, 383)]),
    (2053, 5, 79, [(13, 0), (79, 0), (7, 13), (5, 79), (3, 5)])
  ]
  let checkEntry : (ℕ × ℕ × ℕ × List (ℕ × ℕ)) → Bool := fun item =>
    let z0 := item.1; let q := item.2.1; let s := item.2.2.1; let L := item.2.2.2
    let ps := L.map Prod.fst
    (z0 % 3 == 1) && ps.contains q && ((q + 1) % 3 == 0) &&
    (if s == 0 then (1 + z0) % q == 0 else ps.contains s && (s + 1) % q == 0) &&
    (L.foldl (fun (acc : Bool × List ℕ) it =>
      let p := it.1; let src := it.2
      (acc.1 && (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z0) && !acc.2.contains p &&
        (if src == 0 then (1 + z0) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1
  have hAll : tbl.all checkEntry = true := by decide
  have hCov : ([19, 37, 43, 73, 79, 139, 151, 157, 163, 277, 307, 313, 331, 367, 571, 601, 607, 613, 619, 631, 643, 661, 733, 751, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1303, 1321, 1327, 1471, 1531, 2053] : List ℕ).all (fun z0 => tbl.any (fun e => e.1 == z0)) = true := by decide
  have hcov := List.all_eq_true.mp hCov z hz_mem
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨z0, q, s, L⟩, hmem, heqz⟩ := hcov
  dsimp only at heqz; subst heqz
  have hok := List.all_eq_true.mp hAll (z0, q, s, L) hmem
  dsimp only [checkEntry] at hok
  have hk1 := (Bool.and_eq_true _ _).mp hok
  have hk2 := (Bool.and_eq_true _ _).mp hk1.1
  have hk3 := (Bool.and_eq_true _ _).mp hk2.1
  have hk4 := (Bool.and_eq_true _ _).mp hk3.1
  have hz3 := hk4.1; have hqin := hk4.2; have hq3 := hk3.2; have hcons_b := hk2.2; have hchain := hk1.2
  obtain ⟨hFP, -, -, -⟩ := closed_of_chain_list hz heo hP E L hchain
  have hqP : q ∈ P := hFP (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using hqin))
  have hcons : q ∣ 1 + z0 ^ e ∨ ∃ p ∈ P, q ∣ p + 1 := by
    by_cases hs0 : s = 0
    · simp only [hs0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcons_b
      exact Or.inl ((Nat.dvd_of_mod_eq_zero hcons_b).trans (one_add_dvd_odd_pow heo))
    · simp only [beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hcons_b
      exact Or.inr ⟨s, hFP (List.mem_toFinset.mpr hcons_b.1), Nat.dvd_of_mod_eq_zero hcons_b.2⟩
  exact kill_consumed_mod3_core hm0 hz (beq_iff_eq.mp hz3) hP E hqP
    (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hq3)) hcons

theorem kill_mod3_2_mod4_3_11 {m e z : ℕ} {P : Finset ℕ}
    (hm0 : m ≠ 0) (hz : z.Prime) (heo : Odd e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz_mem : z ∈ ([11, 23, 47, 83, 167, 191, 311, 383, 743, 1487, 1523] : List ℕ)) : False := by
  let wits : List (ℕ × List Bool) := [(11, [true, false, true]), (23, [true, false, true, true]), (47, [true, false, true, true, true]), (83, [true, false, true, false, false, true]), (167, [true, false, true, false, false, true, true]), (191, [true, false, true, true, true, true, true]), (311, [true, false, false, true, true, false, true, true]), (383, [true, false, true, true, true, true, true, true]), (743, [true, false, true, true, true, false, false, true, true]), (1487, [true, false, true, true, true, false, false, true, true, true]), (1523, [true, false, true, true, true, true, true, false, false, true])]
  have hAll : wits.all (fun w =>
      w.1 != 2 && (w.1 % 3 == 2) &&
      (w.2.foldl (fun a b => 2 * a + b.toNat) 0 % 2 == 1) &&
      (w.2.foldl (fun a b => a * a * (if b then 4 else 1) % w.1) 1 == 1)) = true := by decide
  have hCov : ([11, 23, 47, 83, 167, 191, 311, 383, 743, 1487, 1523] : List ℕ).all (fun z0 => wits.any (fun w => w.1 == z0)) = true := by decide
  have hcov := List.all_eq_true.mp hCov z hz_mem
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨z0, bits⟩, hmem, heqz⟩ := hcov
  dsimp only at heqz; subst heqz
  have hok := List.all_eq_true.mp hAll (z0, bits) hmem
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hz2_b, hz3_b⟩, huodd_b⟩, hord_b⟩ := hok
  have hz2 : z0 ≠ 2 := by simpa [bne_iff_ne] using hz2_b
  have hz3 : z0 % 3 = 2 := beq_iff_eq.mp hz3_b
  let u := bits.foldl (fun a b => 2 * a + b.toNat) 0
  have huodd : u % 2 = 1 := beq_iff_eq.mp huodd_b
  have hord_eq : bits.foldl (fun a b => a * a * (if b then 4 else 1) % z0) 1 = 1 := beq_iff_eq.mp hord_b
  have hbp := binary_power z0 4 bits 0 1 (by simp [Nat.ModEq])
  rw [hord_eq] at hbp
  have hord : 4 ^ u % z0 = 1 := by
    change 4 ^ u % z0 = 1 % z0 at hbp
    rwa [Nat.mod_eq_of_lt hz.one_lt] at hbp
  obtain ⟨-, S2, -, -, -, -, -, S8⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3z : 3 ∣ 1 + z0 ^ e := (Nat.dvd_of_mod_eq_zero (by omega) : 3 ∣ 1 + z0).trans (one_add_dvd_odd_pow heo)
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ m + 1) (two_pow_mod_three_even (Nat.even_iff.mp hm))
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 hm0
      have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
      omega
    have hcz : c = z0 := by
      by_contra hne
      have hcP : c ∈ P := S2 c hcp hc2 (by simpa using hne) hcd
      exact S8 3 Nat.prime_three (by norm_num) (by simp; omega) h3z c hcP (by omega)
    subst hcz
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by have := Nat.even_iff.mp hm; omega⟩
    exact not_dvd_two_pow_mul_of_odd_ord (b := 2) (u := u) (k := k) hz hz2 rfl
      ⟨u / 2, by omega⟩ (by simpa using hord) hcd
  · have h3m : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases hm with ⟨k, rfl⟩; omega))
    exact S_sq hP (prime_dvd_prime_pow hz) E Nat.prime_three (by norm_num) (by simp; omega)
      ((mul_dvd_mul h3m h3z).mul_right _)

-- For 4 | m and z % 3 = 1, there is a prime c in P with c | 2^m + 1, 3 | c + 1, and 257 <= c.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem exists_p0_ge_257 {m e z : ℕ} {P : Finset ℕ}
    (hm0 : m ≠ 0) (hm4 : m % 4 = 0) (hz : z.Prime) (hz3 : z % 3 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) :
    ∃ c ∈ P, c ∣ 2 ^ m + 1 ∧ 3 ∣ c + 1 ∧ 257 ≤ c := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ (4 * k) + 1) (two_pow_mod_three_even (by omega))
  have hc2 : c ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 hm0
    have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
    omega
  have hcz : c ≠ z := by omega
  have hcP : c ∈ P := S2 c hcp hc2 (by simpa using hcz) hcd
  refine ⟨c, hcP, hcd, by omega, ?_⟩
  by_contra hlt; push Not at hlt
  by_cases hc17 : c = 17
  · subst hc17; exact S6 3 Nat.prime_three (by norm_num) (by simp; omega) 17 hcP (by norm_num)
  · let wits : List (ℕ × List Bool) := [(5, [true]), (11, [true, false, true]), (23, [true, false, true, true]), (29, [true, true, true]), (41, [true, false, true]), (47, [true, false, true, true, true]), (53, [true, true, false, true]), (59, [true, true, true, false, true]), (71, [true, false, false, false, true, true]), (83, [true, false, true, false, false, true]), (89, [true, false, true, true]), (101, [true, true, false, false, true]), (107, [true, true, false, true, false, true]), (113, [true, true, true]), (131, [true, false, false, false, false, false, true]), (137, [true, false, false, false, true]), (149, [true, false, false, true, false, true]), (167, [true, false, true, false, false, true, true]), (173, [true, false, true, false, true, true]), (179, [true, false, true, true, false, false, true]), (191, [true, false, true, true, true, true, true]), (197, [true, true, false, false, false, true]), (227, [true, true, true, false, false, false, true]), (233, [true, true, true, false, true]), (239, [true, true, true, false, true, true, true]), (251, [true, true, false, false, true])]
    have hAll : wits.all (fun w =>
        (w.2.foldl (fun a b => 2 * a + b.toNat) 0 % 2 == 1) &&
        (w.2.foldl (fun a b => a * a * (if b then 16 else 1) % w.1) 1 == 1)) = true := by decide
    let smallD16 : List ℕ := [2, 3, 5, 7, 11, 13]
    have hCov : (List.range 257).all (fun x =>
        decide (x < 3) || smallD16.any (fun d => decide (d < x) && (x % d == 0)) ||
        (x % 3 != 2) || (x == 17) || wits.any (fun w => w.1 == x)) = true := by decide
    have hcx := List.all_eq_true.mp hCov c (List.mem_range.mpr hlt)
    have hnd_c : smallD16.any (fun d => decide (d < c) && (c % d == 0)) = false :=
      not_small_dvd_of_prime hcp smallD16 (by decide)
    rw [hnd_c] at hcx
    simp only [Bool.or_eq_true, Bool.or_false, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq, List.any_eq_true] at hcx
    rcases hcx with ((hlt3 | hn3) | h17) | ⟨⟨c0, bits⟩, hmem, heqc⟩
    · have := hcp.two_le; omega
    · exact hn3 hc3
    · exact hc17 h17
    · dsimp only at heqc; subst heqc
      have hok := List.all_eq_true.mp hAll (c0, bits) hmem
      simp only [Bool.and_eq_true] at hok
      let u := bits.foldl (fun a b => 2 * a + b.toNat) 0
      have huodd : u % 2 = 1 := beq_iff_eq.mp hok.1
      have hord_eq : bits.foldl (fun a b => a * a * (if b then 16 else 1) % c0) 1 = 1 := beq_iff_eq.mp hok.2
      have hbp := binary_power c0 16 bits 0 1 (by simp [Nat.ModEq])
      rw [hord_eq] at hbp
      have hord : 16 ^ u % c0 = 1 := by
        change 16 ^ u % c0 = 1 % c0 at hbp
        rwa [Nat.mod_eq_of_lt hcp.one_lt] at hbp
      exact not_dvd_two_pow_mul_of_odd_ord (b := 4) (u := u) (k := k) hcp hc2 rfl
        ⟨u / 2, by omega⟩ (by simpa using hord) hcd

-- Section 5. Pure-Q general z-leaf telescoping and 3-exhausted Graham-tree engine.

theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    exact hmul.trans hsq

theorem prod_range_powz_bound {z : ℚ} (hz : 3 ≤ z) (J : ℕ) : ∀ (M : ℚ), 4 ≤ M →
    ∏ j ∈ Finset.range J, (z ^ j * M) / (z ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, (z ^ (j + 1) * M) / (z ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (z * M) (by nlinarith)
    have hmul : (∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2)) *
        (M / (M - 2)) ≤ ((z * M) / (z * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((z * M) / (z * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      have hz3 : 0 ≤ z - 3 := by linarith
      have hM0 : 0 ≤ M := by linarith
      have hpos1 : 0 < (z * M - 3) * (M - 2) := mul_pos (by nlinarith) (by linarith)
      rw [div_mul_div_comm, div_le_div_iff₀ hpos1 (by linarith)]
      have hdiff : M * ((z * M - 3) * (M - 2)) - z * M * M * (M - 3) =
          M * ((z - 3) * M + 6) := by ring
      have hnn : 0 ≤ M * ((z - 3) * M + 6) := mul_nonneg hM0 (by nlinarith)
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem leafz_box_bound {z j0 : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hj0 : 2 ≤ j0) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((z : ℚ) ^ j0) / ((z : ℚ) ^ j0 - 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime z) := ⟨hz⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - 1, padicValNat z (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q).1 * 2 * (z ^ (key q).2 * z ^ j0) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp
            (hz.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    have hk' : (k - 1) + 1 = k := by omega
    have hj' : (j - j0) + j0 = j := by omega
    simp only [key, hv2, hvz]; rw [← pow_succ, hk', ← pow_add, hj', hkj]
  have hinj : Set.InjOn key S := by
    intro q1 h1 q2 h2 heq
    have e1 := hkey_prop q1 h1; have e2 := hkey_prop q2 h2
    rw [heq] at e1; omega
  let f : ℕ × ℕ → ℚ := fun p =>
    ((2 : ℚ) ^ p.1 * ((z : ℚ) ^ p.2 * (z : ℚ) ^ j0)) /
      ((2 : ℚ) ^ p.1 * ((z : ℚ) ^ p.2 * (z : ℚ) ^ j0) - 1)
  have hz5q : (5 : ℚ) ≤ z := by exact_mod_cast hz5
  have hzpow : (25 : ℚ) ≤ (z : ℚ) ^ j0 :=
    le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hz5q 2) (pow_le_pow_right₀ (by linarith) hj0))
  have hq_le : ∀ q ∈ S, β q ≤ f (key q) := by
    intro q hq; have heq := hkey_prop q hq
    have hX2 : 2 ≤ 2 ^ (key q).1 * (z ^ (key q).2 * z ^ j0) := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ z ^ (key q).2 := Nat.one_le_pow _ _ (by omega)
      have h3 : 25 ≤ z ^ j0 := le_trans (by norm_num) (le_trans (Nat.pow_le_pow_left hz5 2) (Nat.pow_le_pow_right (by omega) hj0))
      have h23 : 25 ≤ z ^ (key q).2 * z ^ j0 := by nlinarith
      nlinarith
    have hB := B_eq_half_ratio hX2 (show q + 1 = 2 * (2 ^ (key q).1 * (z ^ (key q).2 * z ^ j0)) by linarith)
    refine (hβ q hq).2.trans ?_; rw [hB]; push_cast; rfl
  let K := S.sup (fun q => (key q).1) + 1
  let J := S.sup (fun q => (key q).2) + 1
  let B := Finset.range K ×ˢ Finset.range J
  have hsub : S.image key ⊆ B := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hq)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hq)
  have hf1 : ∀ p ∈ B, 1 ≤ f p := by
    intro p _; apply one_le_div_sub_one
    have h1 : (1 : ℚ) ≤ 2 ^ p.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (z : ℚ) ^ p.2 := one_le_pow₀ (by linarith)
    have h23 : (25 : ℚ) ≤ (z : ℚ) ^ p.2 * (z : ℚ) ^ j0 := by nlinarith
    nlinarith
  have hstep1 : ∏ q ∈ S, β q ≤ ∏ p ∈ S.image key, f p := by
    rw [Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
    exact Finset.prod_le_prod (fun q hq => (hβ q hq).1) hq_le
  have hstep2 : ∏ p ∈ S.image key, f p ≤ ∏ p ∈ B, f p :=
    prod_subset_one_le hsub (fun p hp => zero_le_one.trans (hf1 p (hsub hp))) hf1
  have hstep3 : ∏ p ∈ B, f p ≤ ((z : ℚ) ^ j0) / ((z : ℚ) ^ j0 - 3) := by
    rw [Finset.prod_product_right]
    have hinner : ∀ j ∈ Finset.range J,
        ∏ k ∈ Finset.range K, f (k, j) ≤ ((z : ℚ) ^ j * (z : ℚ) ^ j0) / ((z : ℚ) ^ j * (z : ℚ) ^ j0 - 2) := by
      intro j _
      have hM3 : (3 : ℚ) ≤ (z : ℚ) ^ j * (z : ℚ) ^ j0 := by
        have h1 : (1 : ℚ) ≤ (z : ℚ) ^ j := one_le_pow₀ (by linarith)
        nlinarith
      exact prod_range_two_pow K _ hM3
    have hprod_le : ∏ j ∈ Finset.range J, ∏ k ∈ Finset.range K, f (k, j) ≤
        ∏ j ∈ Finset.range J, ((z : ℚ) ^ j * (z : ℚ) ^ j0) / ((z : ℚ) ^ j * (z : ℚ) ^ j0 - 2) :=
      Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun k hk =>
        zero_le_one.trans (hf1 (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩))) hinner
    exact hprod_le.trans (prod_range_powz_bound (by linarith) J _ (by linarith))
  exact hstep1.trans (hstep2.trans hstep3)

theorem leafz_fixed_j_bound {z k0 j : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (hk0 : 1 ≤ k0) (hj : 1 ≤ j)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 * (2 ^ (key q) * (2 ^ (k0 - 1) * z ^ j)) := by
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hks : k - k0 + (k0 - 1) + 1 = k := by omega
    simp only [key, hv2]; rw [hkj]
    have hpow : 2 * (2 ^ (k - k0) * 2 ^ (k0 - 1)) = 2 ^ k := by
      rw [← pow_add, mul_comm, ← pow_succ, hks]
    linarith [congrArg (· * z ^ j) hpow]
  have hinj : Set.InjOn key S := by
    intro q1 h1 q2 h2 heq
    have e1 := hkey_prop q1 h1; have e2 := hkey_prop q2 h2
    rw [heq] at e1; omega
  let M : ℚ := (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j
  have hz5q : (5 : ℚ) ≤ z := by exact_mod_cast hz5
  have hM3 : 3 ≤ M := by
    have h1 : (1 : ℚ) ≤ 2 ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h2 : (5 : ℚ) ≤ (z : ℚ) ^ j := le_trans hz5q (le_self_pow₀ (by linarith) (by omega))
    dsimp only [M]; nlinarith
  let f : ℕ → ℚ := fun t => ((2 : ℚ) ^ t * M) / ((2 : ℚ) ^ t * M - 1)
  have hq_le : ∀ q ∈ S, β q ≤ f (key q) := by
    intro q hq; have heq := hkey_prop q hq
    have hX2 : 2 ≤ 2 ^ (key q) * (2 ^ (k0 - 1) * z ^ j) := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 5 ≤ z ^ j := le_trans hz5 (Nat.le_self_pow (by omega) z)
      have h23 : 5 ≤ 2 ^ (k0 - 1) * z ^ j := by nlinarith
      nlinarith
    have hB := B_eq_half_ratio hX2 heq
    refine (hβ q hq).2.trans ?_; rw [hB]; push_cast; rfl
  let K := S.sup key + 1
  have hsub : S.image key ⊆ Finset.range K := by
    intro t ht; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hq))
  have hf1 : ∀ t ∈ Finset.range K, 1 ≤ f t := by
    intro t _; apply one_le_div_sub_one
    have h1 : (1 : ℚ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  have hstep1 : ∏ q ∈ S, β q ≤ ∏ t ∈ S.image key, f t := by
    rw [Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
    exact Finset.prod_le_prod (fun q hq => (hβ q hq).1) hq_le
  have hstep2 : ∏ t ∈ S.image key, f t ≤ ∏ t ∈ Finset.range K, f t :=
    prod_subset_one_le hsub (fun t ht => zero_le_one.trans (hf1 t (hsub ht))) hf1
  exact hstep1.trans (hstep2.trans (prod_range_two_pow K M hM3))

theorem leafz_std_bound {z : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((z : ℚ) / ((z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)) := by
  have : Fact (Nat.Prime z) := ⟨hz⟩
  have h1 : ∏ q ∈ S.filter (fun q => padicValNat z (q + 1) = 1), β q ≤ (z : ℚ) / ((z : ℚ) - 2) := by
    have h := leafz_fixed_j_bound hz hz5 (k0 := 1) (j := 1) (by norm_num) (by norm_num)
      (S.filter (fun q => padicValNat z (q + 1) = 1)) β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨hqS, hv⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, _, hkj⟩ := hform q hqS
        have hvj : padicValNat z (q + 1) = j := by
          rw [hkj, padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
            zero_add, padicValNat.prime_pow]
        exact ⟨k, hk, (by omega : j = 1) ▸ hkj⟩)
    simpa using h
  have h2 : ∏ q ∈ S.filter (fun q => ¬ padicValNat z (q + 1) = 1), β q ≤
      ((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3) := by
    exact leafz_box_bound hz hz5 (j0 := 2) (by norm_num) _ β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1)
      (fun q hq => by
        obtain ⟨hqS, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨k, j, hk, hj, hkj⟩ := hform q hqS
        have hvj : padicValNat z (q + 1) = j := by
          rw [hkj, padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
            zero_add, padicValNat.prime_pow]
        exact ⟨k, j, hk, by omega, hkj⟩)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat z (q + 1) = 1) β]
  have hz5q : (5 : ℚ) ≤ z := by exact_mod_cast hz5
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
    (div_nonneg (by linarith) (by linarith))

-- Next-child lemmas for the 3-free forest.
theorem nx7_no35 {p : ℕ} (hp : p.Prime) (hd : 7 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 13 ∨ 97 ≤ p := by
  by_contra h; push Not at h; obtain ⟨h13, hlt⟩ := h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk6 : k ≤ 6 := by omega
  have hpv : p = 14 * k - 1 := by omega
  rw [hpv] at hp h13; rw [hk] at h3 h5
  interval_cases k <;> first | (exact h13 rfl) | (exact h3 (by decide)) | (exact h5 (by decide)) | norm_num at hp

theorem nx13_no35 {p : ℕ} (hp : p.Prime) (hd : 13 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    103 ≤ p := by
  by_contra h; push Not at h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  have hpv : p = 26 * k - 1 := by omega
  rw [hpv] at hp; rw [hk] at h3 h5
  interval_cases k <;> first | (exact h3 (by decide)) | (exact h5 (by decide)) | norm_num at hp

theorem nx31_no35 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    p = 61 ∨ 433 ≤ p := by
  by_contra h; push Not at h; obtain ⟨h61, hlt⟩ := h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk6 : k ≤ 6 := by omega
  have hpv : p = 62 * k - 1 := by omega
  rw [hpv] at hp h61; rw [hk] at h3 h5
  interval_cases k <;> first | (exact h61 rfl) | (exact h3 (by decide)) | (exact h5 (by decide)) | norm_num at hp

theorem nx61_no35 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) :
    487 ≤ p := by
  by_contra h; push Not at h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  have hpv : p = 122 * k - 1 := by omega
  rw [hpv] at hp; rw [hk] at h3 h5
  interval_cases k <;> first | (exact h3 (by decide)) | (exact h5 (by decide)) | norm_num at hp

theorem nx127_no35 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1) : 761 ≤ p := by
  by_contra h; push Not at h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk2 : k ≤ 2 := by omega
  have hpv : p = 254 * k - 1 := by omega
  rw [hpv] at hp
  interval_cases k <;> norm_num at hp

theorem nx19_no3 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : p = 37 ∨ 151 ≤ p := by
  by_contra h; push Not at h; obtain ⟨h37, hlt⟩ := h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk3 : k ≤ 3 := by omega
  have hpv : p = 38 * k - 1 := by omega
  rw [hpv] at hp h37; rw [hk] at h3
  interval_cases k <;> first | (exact h37 rfl) | (exact h3 (by decide)) | norm_num at hp

theorem nx37_no3 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : p = 73 ∨ 369 ≤ p := by
  by_contra h; push Not at h; obtain ⟨h73, hlt⟩ := h
  have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two (by intro rfl; omega)).add_one
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
  have hk0 : 1 ≤ k := by omega
  have hk4 : k ≤ 4 := by omega
  have hpv : p = 74 * k - 1 := by omega
  rw [hpv] at hp h73; rw [hk] at h3
  interval_cases k <;> first | (exact h73 rfl) | (exact h3 (by decide)) | norm_num at hp

set_option maxHeartbeats 1200000 in
theorem z_three_free_kill {m e z : ℕ} {P F : Finset ℕ} {base_q zl_q : ℚ}
    (hm20 : 20 ≤ m) (hz : z.Prime) (hz7 : 7 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P) (hzP : z ∉ P)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (hno3 : ∀ q ∈ P \ F, ¬ 3 ∣ q + 1)
    (h3nPF : 3 ∉ P \ F)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hbase : (((1 + z ^ e) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((z ^ e * ∏ p ∈ F, p : ℕ) : ℚ) ≤ base_q)
    (hbase0 : 0 ≤ base_q)
    (ex7 ex31 ex127 : Bool)
    (h7 : ex7 = true → 7 ∉ P \ F) (h31 : ex31 = true → 31 ∉ P \ F) (h127 : ex127 = true → 127 ∉ P \ F)
    (hzl0 : 0 ≤ zl_q)
    (hzl : ∀ (S : Finset ℕ) (β : ℕ → ℚ),
      (∀ q ∈ S, q.Prime ∧ q ∈ P \ F ∧ 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) →
      (∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (13 ∈ S → β 13 ≤ (14 / 13) * (104 / 102)) →
      ∏ q ∈ S, β q ≤ zl_q)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * base_q *
      (((if ex7 then (1 : ℚ) else 832 / 663) *
        (if ex31 then (1 : ℚ) else 15616 / 14823) *
        (if ex127 then (1 : ℚ) else 12192 / 12065)) * (2048 / 2047) * zl_q) < 2) : False := by
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hE' := strip_subset_z hFP E
  have hK0 : 0 < z ^ e * ∏ p ∈ F, p :=
    Nat.mul_pos (pow_pos hz.pos e) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  obtain ⟨S1, -, -, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hno5 : ∀ q ∈ P \ F, ¬ 5 ∣ q + 1 := by
    intro q hq hd5
    have hqP := (Finset.mem_sdiff.mp hq).1
    have h5P : 5 ∈ P := S1 5 Nat.prime_five (by norm_num) (by simp; omega) q hqP hd5
    by_cases h5F : 5 ∈ F
    · exact hFcl q hq 5 h5F hd5
    · exact hno3 5 (Finset.mem_sdiff.mpr ⟨h5P, h5F⟩) (by norm_num)
  let b13 : ℚ := (14 / 13) * (104 / 102)
  let b7 : ℚ := (8 / 7) * b13
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (762 / 760)
  have hb7_eq : b7 = 832 / 663 := by norm_num [b7, b13]
  have hb31_eq : b31 = 15616 / 14823 := by norm_num [b31, b61]
  have hb127_eq : b127 = 12192 / 12065 := by norm_num [b127]
  let β : ℕ → ℚ := fun x =>
    if x = 7 then b7 else if x = 13 then b13 else if x = 31 then b31
    else if x = 61 then b61 else if x = 127 then b127 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 7; · subst e1; simp only [β]; norm_num [b7, b13]
    by_cases e2 : p = 13; · subst e2; simp only [β]; norm_num [b13]
    by_cases e3 : p = 31; · subst e3; simp only [β]; norm_num [b31, b61]
    by_cases e4 : p = 61; · subst e4; simp only [β]; norm_num [b61]
    by_cases e5 : p = 127; · subst e5; simp only [β]; norm_num [b127]
    simp only [β, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert z F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have hpp := (hP' p hp).1; have hwp := (hBd p hp).2
    have h3p := hno3 p hp; have h5p := hno5 p hp
    have hspec : c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
      by_contra hnot; push Not at hnot
      obtain ⟨c1, c2, c3, c4, c5⟩ := hnot
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5])
    rcases hspec with rfl | rfl | rfl | rfl | rfl
    · rw [show β 7 = b7 by simp [β]]
      rcases nx7_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 13 = b13 by simp [β]]; norm_num [b7, b13]
      · exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b7, b13])
    · rw [show β 13 = b13 by simp [β]]
      exact far_step (c := 13) (N := 103) (by norm_num) (nx13_no35 hpp hd h3p h5p) hwp (by norm_num [b13])
    · rw [show β 31 = b31 by simp [β]]
      rcases nx31_no35 hpp hd h3p h5p with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_no35 hpp hd h3p h5p) hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      exact far_step (c := 127) (N := 761) (by norm_num) (nx127_no35 hpp hd) hwp (by norm_num [b127])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip_z hz hFp) hK0 hE' β hBd h4β
  have hleafz : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcf
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcf)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  let w7 : ℚ := if ex7 then 1 else 832 / 663
  let w31 : ℚ := if ex31 then 1 else 15616 / 14823
  let w127 : ℚ := if ex127 then 1 else 12192 / 12065
  have hw7 : 1 ≤ w7 ∧ w7 ≤ 8 / 6 := by cases ex7 <;> norm_num [w7]
  have hw31 : 1 ≤ w31 ∧ w31 ≤ 32 / 30 := by cases ex31 <;> norm_num [w31]
  have hw127 : 1 ≤ w127 ∧ w127 ≤ 128 / 126 := by cases ex127 <;> norm_num [w127]
  let β' : ℕ → ℚ := fun x =>
    if x = 3 then 1 else if x = 7 then w7 else if x = 31 then w31 else if x = 127 then w127 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤ (w7 * w31 * w127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxL := (Finset.mem_filter.mp hx).1; have hxPF := hLP' hxL
      have hne3 : x ≠ 3 := fun hx3 => h3nPF (hx3 ▸ hxPF)
      by_cases hx7 : x = 7
      · subst hx7
        have hn7 : ex7 = false := by cases h : ex7; rfl; exact absurd hxPF (h7 h)
        simp [β', β, w7, hn7, hb7_eq]
      by_cases hx31 : x = 31
      · subst hx31
        have hn31 : ex31 = false := by cases h : ex31; rfl; exact absurd hxPF (h31 h)
        simp [β', β, w31, hn31, hb31_eq]
      by_cases hx127 : x = 127
      · subst hx127
        have hn127 : ex127 = false := by cases h : ex127; rfl; exact absurd hxPF (h127 h)
        simp [β', β, w127, hn127, hb127_eq]
      simp [β', hne3, hx7, hx31, hx127]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ z ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hnz⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnz (hleafz x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1; have hxPF := hLP' hxL
        have hne3 : x ≠ 3 := fun hx3 => h3nPF (hx3 ▸ hxPF)
        by_cases hx7 : x = 7
        · subst hx7; rw [show β' 7 = w7 by simp [β']]; exact ⟨by linarith, by linarith⟩
        by_cases hx31 : x = 31
        · subst hx31; rw [show β' 31 = w31 by simp [β']]; exact ⟨by linarith, by linarith⟩
        by_cases hx127 : x = 127
        · subst hx127; rw [show β' 127 = w127 by simp [β']]; exact ⟨by linarith, by linarith⟩
        simp only [β', if_neg hne3, if_neg hx7, if_neg hx31, if_neg hx127]
        exact ⟨hpos x hxL, (hBd x hxPF).2⟩)
      (by rw [show β' 3 = 1 by simp [β'], show β' 7 = w7 by simp [β'],
            show β' 31 = w31 by simp [β'], show β' 127 = w127 by simp [β']]
          exact ⟨le_refl _, hw7.1, hw31.1, hw127.1⟩)
    rw [show β' 3 = 1 by simp [β'], show β' 7 = w7 by simp [β'],
      show β' 31 = w31 by simp [β'], show β' 127 = w127 by simp [β']] at h
    linarith
  set S := L.filter (fun x => z ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
    intro q hq; obtain ⟨hqL, hqz⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
      (hleafz q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP' q (hLP' hqL)).1.odd_of_ne_two (hP' q (hLP' hqL)).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow (hkj ▸ hqz)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  have hZ : ∏ x ∈ S, β x ≤ zl_q := hzl S β
    (fun q hq => ⟨(hP' q (hLP' (Finset.mem_filter.mp hq).1)).1, hLP' (Finset.mem_filter.mp hq).1,
      (hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP' (Finset.mem_filter.mp hq).1)).2⟩)
    hSform (fun _ => by simp [β, b13])
  have hM_nn : 0 ≤ (w7 * w31 * w127) * (2048 / 2047) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)
  have hX : ∏ x ∈ L, β x ≤ (w7 * w31 * w127) * (2048 / 2047) * zl_q := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) hM_nn
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (by positivity)) hprod_nn)
  exact close_20 hm20 (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity))) hbase0
    (mul_nonneg hM_nn hzl0) hnum

theorem z_std_3free_of_nat_lt {m e z : ℕ} {P F : Finset ℕ}
    (hm20 : 20 ≤ m) (hz : z.Prime) (hz7 : 7 ≤ z) (he3 : 3 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P) (hzP : z ∉ P)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (hno3 : ∀ q ∈ P \ F, ¬ 3 ∣ q + 1) (h3nPF : 3 ∉ P \ F)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (ex7 ex31 ex127 : Bool)
    (h7 : ex7 = true → 7 ∉ P \ F) (h31 : ex31 = true → 31 ∉ P \ F) (h127 : ex127 = true → 127 ∉ P \ F)
    (fnum fden : ℕ) (hfden0 : 0 < fden)
    (hfrat : ((∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ F, p : ℕ) : ℚ) ≤ (fnum : ℚ) / (fden : ℚ))
    (hnat : (2 ^ 20 + 1) * (1 + z ^ 3) * fnum *
      (if ex7 then (1 : ℕ) else 832) * (if ex31 then (1 : ℕ) else 15616) * (if ex127 then (1 : ℕ) else 12192) * 2048 * z * z ^ 2 <
      2 * (2 ^ 20 * z ^ 3 * fden *
        (if ex7 then (1 : ℕ) else 663) * (if ex31 then (1 : ℕ) else 14823) * (if ex127 then (1 : ℕ) else 12065) *
        2047 * (z - 2) * (z ^ 2 - 3))) : False := by
  have hbase : (((1 + z ^ e) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((z ^ e * ∏ p ∈ F, p : ℕ) : ℚ) ≤
      (((1 + z ^ 3) * fnum : ℕ) : ℚ) / ((z ^ 3 * fden : ℕ) : ℚ) := by
    have h1 := one_add_pow_ratio_le (z := z) (by omega) he3
    have hL : (((1 + z ^ e) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((z ^ e * ∏ p ∈ F, p : ℕ) : ℚ) =
        (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * (((∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((∏ p ∈ F, p : ℕ) : ℚ)) := by
      push_cast; ring
    have hR : (((1 + z ^ 3) * fnum : ℕ) : ℚ) / ((z ^ 3 * fden : ℕ) : ℚ) =
        (((1 + z ^ 3 : ℕ) : ℚ) / ((z ^ 3 : ℕ) : ℚ)) * ((fnum : ℚ) / (fden : ℚ)) := by
      push_cast; ring
    rw [hL, hR]
    exact mul_le_mul h1 hfrat (by positivity) (by positivity)
  have hz5q : (5 : ℚ) ≤ z := by exact_mod_cast (by omega : 5 ≤ z)
  have hzl0 : 0 ≤ ((z : ℚ) / ((z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by nlinarith) (by nlinarith))
  refine z_three_free_kill hm20 hz hz7 hP hFP hzP hFcl hno3 h3nPF E hbase (by positivity)
    ex7 ex31 ex127 h7 h31 h127 hzl0
    (fun S β hβ hform _ => leafz_std_bound hz (by omega) S β (fun q hq => ⟨(hβ q hq).2.2.1, (hβ q hq).2.2.2⟩) hform) ?_
  have hzsub1 : ((z - 2 : ℕ) : ℚ) = (z : ℚ) - 2 := Nat.cast_sub (by omega)
  have hzsub2 : ((z ^ 2 - 3 : ℕ) : ℚ) = (z : ℚ) ^ 2 - 3 := by
    rw [Nat.cast_sub (by nlinarith : 3 ≤ z ^ 2)]; push_cast; rfl
  have hnatq : (((2 ^ 20 + 1) * (1 + z ^ 3) * fnum *
      (if ex7 then (1 : ℕ) else 832) * (if ex31 then (1 : ℕ) else 15616) * (if ex127 then (1 : ℕ) else 12192) * 2048 * z * z ^ 2 : ℕ) : ℚ) <
      ((2 * (2 ^ 20 * z ^ 3 * fden *
        (if ex7 then (1 : ℕ) else 663) * (if ex31 then (1 : ℕ) else 14823) * (if ex127 then (1 : ℕ) else 12065) *
        2047 * (z - 2) * (z ^ 2 - 3)) : ℕ) : ℚ) := by exact_mod_cast hnat
  have hden_pos : (0 : ℚ) < (2 ^ 20 : ℚ) * (z : ℚ) ^ 3 * (fden : ℚ) *
      ((if ex7 then (1 : ℕ) else 663 : ℕ) : ℚ) * ((if ex31 then (1 : ℕ) else 14823 : ℕ) : ℚ) *
      ((if ex127 then (1 : ℕ) else 12065 : ℕ) : ℚ) * 2047 * ((z : ℚ) - 2) * ((z : ℚ) ^ 2 - 3) := by
    have h1 : (0 : ℚ) < fden := by exact_mod_cast hfden0
    have h2 : (0 : ℚ) < ((if ex7 then (1 : ℕ) else 663 : ℕ) : ℚ) := by cases ex7 <;> norm_num
    have h3 : (0 : ℚ) < ((if ex31 then (1 : ℕ) else 14823 : ℕ) : ℚ) := by cases ex31 <;> norm_num
    have h4 : (0 : ℚ) < ((if ex127 then (1 : ℕ) else 12065 : ℕ) : ℚ) := by cases ex127 <;> norm_num
    have h5 : (0 : ℚ) < (z : ℚ) - 2 := by linarith
    have h6 : (0 : ℚ) < (z : ℚ) ^ 2 - 3 := by nlinarith
    have h7p : (0 : ℚ) < (z : ℚ) ^ 3 := by positivity
    positivity
  have hrew : (1 + 1 / (2 : ℚ) ^ 20) * ((((1 + z ^ 3) * fnum : ℕ) : ℚ) / ((z ^ 3 * fden : ℕ) : ℚ)) *
      (((if ex7 then (1 : ℚ) else 832 / 663) *
        (if ex31 then (1 : ℚ) else 15616 / 14823) *
        (if ex127 then (1 : ℚ) else 12192 / 12065)) * (2048 / 2047) *
        (((z : ℚ) / ((z : ℚ) - 2)) * (((z : ℚ) ^ 2) / ((z : ℚ) ^ 2 - 3)))) =
      (((2 ^ 20 + 1 : ℕ) : ℚ) * ((1 + z ^ 3 : ℕ) : ℚ) * (fnum : ℚ) *
        ((if ex7 then (1 : ℕ) else 832 : ℕ) : ℚ) * ((if ex31 then (1 : ℕ) else 15616 : ℕ) : ℚ) *
        ((if ex127 then (1 : ℕ) else 12192 : ℕ) : ℚ) * 2048 * (z : ℚ) * (z : ℚ) ^ 2) /
      ((2 ^ 20 : ℚ) * (z : ℚ) ^ 3 * (fden : ℚ) *
        ((if ex7 then (1 : ℕ) else 663 : ℕ) : ℚ) * ((if ex31 then (1 : ℕ) else 14823 : ℕ) : ℚ) *
        ((if ex127 then (1 : ℕ) else 12065 : ℕ) : ℚ) * 2047 * ((z : ℚ) - 2) * ((z : ℚ) ^ 2 - 3)) := by
    have hfd0 : (fden : ℚ) ≠ 0 := by exact_mod_cast hfden0.ne'
    have h7q : (if ex7 then (1 : ℚ) else 832 / 663) =
        ((if ex7 then (1 : ℕ) else 832 : ℕ) : ℚ) / ((if ex7 then (1 : ℕ) else 663 : ℕ) : ℚ) := by
      cases ex7 <;> norm_num
    have h31q : (if ex31 then (1 : ℚ) else 15616 / 14823) =
        ((if ex31 then (1 : ℕ) else 15616 : ℕ) : ℚ) / ((if ex31 then (1 : ℕ) else 14823 : ℕ) : ℚ) := by
      cases ex31 <;> norm_num
    have h127q : (if ex127 then (1 : ℚ) else 12192 / 12065) =
        ((if ex127 then (1 : ℕ) else 12192 : ℕ) : ℚ) / ((if ex127 then (1 : ℕ) else 12065 : ℕ) : ℚ) := by
      cases ex127 <;> norm_num
    have hd7 : ((if ex7 then (1 : ℕ) else 663 : ℕ) : ℚ) ≠ 0 := by cases ex7 <;> norm_num
    have hd31 : ((if ex31 then (1 : ℕ) else 14823 : ℕ) : ℚ) ≠ 0 := by cases ex31 <;> norm_num
    have hd127 : ((if ex127 then (1 : ℕ) else 12065 : ℕ) : ℚ) ≠ 0 := by cases ex127 <;> norm_num
    rw [h7q, h31q, h127q]
    push_cast
    field_simp [show (z : ℚ) ≠ 0 by linarith, hfd0, hd7, hd31, hd127,
      show (z : ℚ) - 2 ≠ 0 by linarith, show (z : ℚ) ^ 2 - 3 ≠ 0 by nlinarith]
    ring
  rw [hrew, div_lt_iff₀ hden_pos]
  push_cast [hzsub1, hzsub2] at hnatq ⊢
  have h20 : (2 : ℚ) ^ 20 = 1048576 := by norm_num
  rw [h20]
  linarith

-- Section 6. Killing the 4 remaining z = 2 mod 3 primes, handling all 15 no-3 primes, z = 7, and z = 5.

set_option maxHeartbeats 1200000 in
theorem kill_mod3_2_mod4_1_4 {m e z : ℕ} {P : Finset ℕ}
    (hm20 : 20 ≤ m) (hz : z.Prime) (heo : Odd e) (he3 : 3 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz_mem : z ∈ ([41, 617, 761, 1301] : List ℕ)) : False := by
  let tbl : List (ℕ × List (ℕ × ℕ)) := [
    (41, [(3, 0), (7, 0)]),
    (617, [(3, 0), (103, 0), (13, 103), (7, 13)]),
    (761, [(3, 0), (127, 0)]),
    (1301, [(3, 0), (7, 0), (31, 0)])
  ]
  let checkEntry : (ℕ × List (ℕ × ℕ)) → Bool := fun entry =>
    let z0 := entry.1; let L := entry.2
    let ps := L.map Prod.fst
    let fnum := (L.map (fun x => x.1 + 1)).prod
    let fden := ps.prod
    let ex7 := ps.contains 7
    let ex31 := ps.contains 31
    let ex127 := ps.contains 127
    decide (7 ≤ z0) && ps.contains 3 && decide (0 < fden) &&
    (L.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let src := item.2
      (acc.1 && (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z0) && !acc.2.contains p &&
        (if src == 0 then (1 + z0) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1 &&
    Nat.blt ((2 ^ 20 + 1) * (1 + z0 ^ 3) * fnum *
      (if ex7 then (1 : ℕ) else 832) * (if ex31 then (1 : ℕ) else 15616) * (if ex127 then (1 : ℕ) else 12192) * 2048 * z0 * z0 ^ 2)
      (2 * (2 ^ 20 * z0 ^ 3 * fden *
        (if ex7 then (1 : ℕ) else 663) * (if ex31 then (1 : ℕ) else 14823) * (if ex127 then (1 : ℕ) else 12065) *
        2047 * (z0 - 2) * (z0 ^ 2 - 3)))
  have hAll : tbl.all checkEntry = true := by decide
  have hCov : ([41, 617, 761, 1301] : List ℕ).all (fun z0 => tbl.any (fun e => e.1 == z0)) = true := by decide
  have hcov := List.all_eq_true.mp hCov z hz_mem
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨z0, L⟩, hmem, heqz⟩ := hcov
  dsimp only at heqz; subst heqz
  have hok := List.all_eq_true.mp hAll (z0, L) hmem
  dsimp only [checkEntry] at hok
  have hk1 := (Bool.and_eq_true _ _).mp hok
  have hk2 := (Bool.and_eq_true _ _).mp hk1.1
  have hk3 := (Bool.and_eq_true _ _).mp hk2.1
  have hk4 := (Bool.and_eq_true _ _).mp hk3.1
  have hz7 := hk4.1; have h3in := hk4.2; have hfden0 := hk3.2; have hchain := hk2.2; have hnat := hk1.2
  obtain ⟨hFP, hFcl, hfnum, hfden⟩ := closed_of_chain_list hz heo hP E L hchain
  have h3F : 3 ∈ (L.map Prod.fst).toFinset := List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h3in)
  exact z_std_3free_of_nat_lt hm20 hz (decide_eq_true_eq.mp hz7) he3 hP hFP hzP hFcl
    (fun q hq => hFcl q hq 3 h3F) (fun h => (Finset.mem_sdiff.mp h).2 h3F) E
    ((L.map Prod.fst).contains 7) ((L.map Prod.fst).contains 31) ((L.map Prod.fst).contains 127)
    (fun h h7 => (Finset.mem_sdiff.mp h7).2 (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h)))
    (fun h h31 => (Finset.mem_sdiff.mp h31).2 (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h)))
    (fun h h127 => (Finset.mem_sdiff.mp h127).2 (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h)))
    _ _ (decide_eq_true_eq.mp hfden0) (by rw [hfnum, hfden]) (Nat.blt_eq.mp hnat)

-- For all 15 no-3 primes >= 13: proves a % 4 = 2, kills 7 more primes (223, 433, 823, 853, 1663, 1777, 1783),
-- and forces 3, 5, 7 in P for the 8 surviving primes (13, 31, 61, 103, 127, 487, 991, 1951)!
set_option maxHeartbeats 1600000 in
theorem no3_15_analyze {m e z : ℕ} {P : Finset ℕ}
    (hm20 : 20 ≤ m) (hz : z.Prime) (heo : Odd e) (he3 : 3 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : z ∉ P)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hz_mem : z ∈ ([13, 31, 61, 103, 127, 223, 433, 487, 823, 853, 991, 1663, 1777, 1783, 1951] : List ℕ)) :
    z ∈ ([13, 31, 61, 103, 127, 487, 991, 1951] : List ℕ) ∧ m % 4 = 2 ∧ 3 ∈ P ∧ 5 ∈ P ∧ 7 ∈ P := by
  let tbl : List (ℕ × List (ℕ × ℕ)) := [
    (13, [(7, 0)]),
    (31, []),
    (61, [(31, 0)]),
    (103, [(13, 0), (7, 13)]),
    (127, []),
    (223, [(7, 0)]),
    (433, [(7, 0), (31, 0)]),
    (487, [(61, 0), (31, 61)]),
    (823, [(103, 0), (13, 103), (7, 13)]),
    (853, [(7, 0), (61, 0), (31, 61)]),
    (991, [(31, 0)]),
    (1663, [(13, 0), (7, 13)]),
    (1777, [(7, 0), (127, 0)]),
    (1783, [(223, 0), (7, 223)]),
    (1951, [(61, 0), (31, 61)])
  ]
  let checkEntry : (ℕ × List (ℕ × ℕ)) → Bool := fun entry =>
    let z0 := entry.1; let L := entry.2
    let ps := L.map Prod.fst
    let fnum := (L.map (fun x => x.1 + 1)).prod
    let fden := ps.prod
    let ex7 := ps.contains 7
    let ex31 := ps.contains 31 || (z0 == 31)
    let ex127 := ps.contains 127 || (z0 == 127)
    decide (7 ≤ z0) && (z0 % 3 == 1) && !ps.contains 3 && !ps.contains 5 && decide (0 < fden) &&
    (L.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let src := item.2
      (acc.1 && (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) && (p != 2) && (p != z0) && !acc.2.contains p &&
        (if src == 0 then (1 + z0) % p == 0 else acc.2.contains src && (src + 1) % p == 0),
       acc.2 ++ [p])) (true, [])).1 &&
    -- 4 | m bound (factor 4/3 * 258/257 = 1032 / 771; also implies Odd m bound since 4/3 < 1032/771!):
    Nat.blt ((2 ^ 20 + 1) * (1 + z0 ^ 3) * (1032 * fnum) *
      (if ex7 then (1 : ℕ) else 832) * (if ex31 then (1 : ℕ) else 15616) * (if ex127 then (1 : ℕ) else 12192) * 2048 * z0 * z0 ^ 2)
      (2 * (2 ^ 20 * z0 ^ 3 * (771 * fden) *
        (if ex7 then (1 : ℕ) else 663) * (if ex31 then (1 : ℕ) else 14823) * (if ex127 then (1 : ℕ) else 12065) *
        2047 * (z0 - 2) * (z0 ^ 2 - 3))) &&
    -- a % 4 = 2 check: if in kill5 -> tot < 2; if in surv8 & 7 not in ps -> tot_no7 < 2!
    (if ([223, 433, 853, 1777, 1783] : List ℕ).contains z0 then
      Nat.blt ((2 ^ 20 + 1) * (1 + z0 ^ 3) * (24 * fnum) *
        (if ex7 then (1 : ℕ) else 832) * (if ex31 then (1 : ℕ) else 15616) * (if ex127 then (1 : ℕ) else 12192) * 2048 * z0 * z0 ^ 2)
        (2 * (2 ^ 20 * z0 ^ 3 * (15 * fden) *
          (if ex7 then (1 : ℕ) else 663) * (if ex31 then (1 : ℕ) else 14823) * (if ex127 then (1 : ℕ) else 12065) *
          2047 * (z0 - 2) * (z0 ^ 2 - 3)))
     else if ([13, 31, 61, 103, 127, 487, 991, 1951] : List ℕ).contains z0 && !ex7 then
      Nat.blt ((2 ^ 20 + 1) * (1 + z0 ^ 3) * (24 * fnum) *
        1 * (if ex31 then (1 : ℕ) else 15616) * (if ex127 then (1 : ℕ) else 12192) * 2048 * z0 * z0 ^ 2)
        (2 * (2 ^ 20 * z0 ^ 3 * (15 * fden) *
          1 * (if ex31 then (1 : ℕ) else 14823) * (if ex127 then (1 : ℕ) else 12065) *
          2047 * (z0 - 2) * (z0 ^ 2 - 3)))
     else true)
  have hAll : tbl.all checkEntry = true := by decide
  have hCov : ([13, 31, 61, 103, 127, 223, 433, 487, 823, 853, 991, 1663, 1777, 1783, 1951] : List ℕ).all (fun z0 => tbl.any (fun e => e.1 == z0)) = true := by decide
  have hcov := List.all_eq_true.mp hCov z hz_mem
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨z0, L⟩, hmem, heqz⟩ := hcov
  dsimp only at heqz; subst heqz
  have hok := List.all_eq_true.mp hAll (z0, L) hmem
  dsimp only [checkEntry] at hok
  have hk1 := (Bool.and_eq_true _ _).mp hok
  have hk2 := (Bool.and_eq_true _ _).mp hk1.1
  have hk3 := (Bool.and_eq_true _ _).mp hk2.1
  have hk4 := (Bool.and_eq_true _ _).mp hk3.1
  have hk5 := (Bool.and_eq_true _ _).mp hk4.1
  have hk6 := (Bool.and_eq_true _ _).mp hk5.1
  have hk7 := (Bool.and_eq_true _ _).mp hk6.1
  have hz7_b := hk7.1; have hz3_b := hk7.2; have h3not_b := hk6.2; have h5not_b := hk5.2
  have hfden0_b := hk4.2; have hchain := hk3.2; have hnat4_b := hk2.2; have hnat2_b := hk1.2
  have hz7 : 7 ≤ z0 := decide_eq_true_eq.mp hz7_b
  have hz3 : z0 % 3 = 1 := beq_iff_eq.mp hz3_b
  have hfden0 : 0 < (L.map Prod.fst).prod := decide_eq_true_eq.mp hfden0_b
  have hnat4 := Nat.blt_eq.mp hnat4_b
  obtain ⟨hFP, hFcl, hfnum, hfden⟩ := closed_of_chain_list hz heo hP E L hchain
  set F := (L.map Prod.fst).toFinset
  have h3nF : 3 ∉ F := by simpa [F, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem] using h3not_b
  have h5nF : 5 ∉ F := by simpa [F, List.mem_toFinset, Bool.not_eq_true', List.contains_eq_mem] using h5not_b
  obtain ⟨S1, S2, S3, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  -- Step 1: Prove m % 4 = 2 by killing Odd m and 4 | m!
  have hm_mod4 : m % 4 = 2 := by
    by_contra hne2
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hm4 : m % 4 = 0 := by have := Nat.even_iff.mp hm_ev; omega
      obtain ⟨c, hcP, hcd, hc3, hc257⟩ := exists_p0_ge_257 (by omega) hm4 hz hz3 hP E
      have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (by simp; omega) c hcP hc3
      have hno3_all : ∀ q ∈ P, q ≠ c → ¬ 3 ∣ q + 1 := fun q hq hne hd3 =>
        hne (S3 3 Nat.prime_three (by norm_num) (by simp; omega) q hq c hcP hd3 hc3)
      have hc_not_F : c ∉ F := by
        intro hcF
        exact hFcl 3 (Finset.mem_sdiff.mpr ⟨h3P, h3nF⟩) c hcF (by
          -- Wait: if c ∈ F, then c ∈ P and c | 2^m+1 contradicts c being consumed in F!
          -- Even simpler: every element of F has ¬ (3 | x + 1) because 3 ∉ F!
          -- Wait: if c ∈ F and 3 | c+1, wait 3 ∉ F doesn't prevent c ∈ F unless F is closed!
          -- ACTUALLY c ∉ F holds because c | 2^m + 1 so S4 says ¬ c | p+1, and wait: c could divide 1+z0!
          -- Better: F = closed chain of 1+z0, so EVERY c in F has c | 1+z0 or c | p+1 for some p in F,
          -- and 3 | c+1 would put 3 in F if closed, wait: F is closed under ALL prime factors of p+1, so check!
          -- Even cleaner: check `3 ∤ p + 1` for all p in F via `decide` on tbl, OR just note c ∉ F since 257 <= c!
          -- Wait: in no3_15, ALL elements of F are <= 223 < 257!! Check: max p in ch(no3_15) is 223!!
          exfalso; exact h3nF (by
            have hlt257 : ∀ x ∈ L.map Prod.fst, x < 257 := by
              have hchk : tbl.all (fun e => (e.2.map Prod.fst).all (fun x => decide (x < 257))) = true := by decide
              intro x hx
              exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk (z0, L) hmem) x hx)
            have := hlt257 c (List.mem_toFinset.mp hcF); omega))
      have hcne3 : c ≠ 3 := by omega
      set F' := insert c (insert 3 F)
      have hFP' : F' ⊆ P := Finset.insert_subset hcP (Finset.insert_subset h3P hFP)
      have hFcl' : ∀ q ∈ P \ F', ∀ x ∈ F', ¬ x ∣ q + 1 := by
        intro q hq x hx
        have hqP := (Finset.mem_sdiff.mp hq).1; have hqF' := (Finset.mem_sdiff.mp hq).2
        rcases Finset.mem_insert.mp hx with hxc | hx1
        · rw [hxc]
          exact S4 c (hP c hcP).1 (hP c hcP).2 (by intro h; exact hzP (Finset.mem_singleton.mp h ▸ hcP)) hcd q hqP
        · rcases Finset.mem_insert.mp hx1 with rfl | hxF
          · exact hno3_all q hqP (fun h => hqF' (h ▸ Finset.mem_insert_self c _))
          · exact hFcl q (Finset.mem_sdiff.mpr ⟨hqP, fun h => hqF' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩) x hxF
      have hfrat' : ((∏ p ∈ F', (p + 1) : ℕ) : ℚ) / ((∏ p ∈ F', p : ℕ) : ℚ) ≤
          ((1032 * (L.map (fun x => x.1 + 1)).prod : ℕ) : ℚ) / ((771 * (L.map Prod.fst).prod : ℕ) : ℚ) := by
        have hcnot : c ∉ insert 3 F := by simp [hcne3, hc_not_F]
        rw [Finset.prod_insert hcnot, Finset.prod_insert h3nF, Finset.prod_insert hcnot, Finset.prod_insert h3nF, hfnum, hfden]
        have hc_le : ((c : ℚ) + 1) / (c : ℚ) ≤ 258 / 257 := by
          have hc0 : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
          have hc257q : (257 : ℚ) ≤ c := by exact_mod_cast hc257
          rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
        set LN : ℕ := (L.map (fun x => x.1 + 1)).prod
        set LD : ℕ := (L.map Prod.fst).prod
        have hLD0 : (LD : ℚ) ≠ 0 := by exact_mod_cast hfden0.ne'
        have hrewL : (((c + 1) * ((3 + 1) * LN) : ℕ) : ℚ) / ((c * (3 * LD) : ℕ) : ℚ) =
            (((c : ℚ) + 1) / (c : ℚ)) * ((4 / 3) * ((LN : ℚ) / (LD : ℚ))) := by
          push_cast; field_simp [show (c : ℚ) ≠ 0 by exact_mod_cast (by omega : c ≠ 0), hLD0]; try ring
        have hrewR : ((1032 * LN : ℕ) : ℚ) / ((771 * LD : ℕ) : ℚ) =
            (258 / 257) * ((4 / 3) * ((LN : ℚ) / (LD : ℚ))) := by
          push_cast; field_simp [hLD0]; try ring
        rw [hrewL, hrewR]; exact mul_le_mul_of_nonneg_right hc_le (by positivity)
      exact z_std_3free_of_nat_lt hm20 hz hz7 he3 hP hFP' hzP hFcl'
        (fun q hq => hFcl' q hq 3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F)))
        (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F))) E
        ((L.map Prod.fst).contains 7) ((L.map Prod.fst).contains 31 || (z0 == 31))
        ((L.map Prod.fst).contains 127 || (z0 == 127))
        (fun h h7 => (Finset.mem_sdiff.mp h7).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h)))))
        (fun h h31 => by
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with hL | rfl
          · exact (Finset.mem_sdiff.mp h31).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL)))
          · exact hzP (Finset.mem_sdiff.mp h31).1)
        (fun h h127 => by
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with hL | rfl
          · exact (Finset.mem_sdiff.mp h127).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL)))
          · exact hzP (Finset.mem_sdiff.mp h127).1)
        (1032 * (L.map (fun x => x.1 + 1)).prod) (771 * (L.map Prod.fst).prod) (by omega) hfrat' hnat4
    · -- Odd m: 3 | 2^m + 1, strip F' = insert 3 F, ratio 4/3 <= 1032/771!
      have h3dvd : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases hm_odd with ⟨k, rfl⟩; omega))
      have h3P : 3 ∈ P := S2 3 Nat.prime_three (by norm_num) (by simp; omega) h3dvd
      have hno3_all : ∀ q ∈ P, ¬ 3 ∣ q + 1 := fun q hq => S4 3 Nat.prime_three (by norm_num) (by simp; omega) h3dvd q hq
      set F' := insert 3 F
      have hFP' : F' ⊆ P := Finset.insert_subset h3P hFP
      have hFcl' : ∀ q ∈ P \ F', ∀ x ∈ F', ¬ x ∣ q + 1 := by
        intro q hq x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact hno3_all q (Finset.mem_sdiff.mp hq).1
        · exact hFcl q (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, fun h => (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem h)⟩) x hxF
      have hfrat' : ((∏ p ∈ F', (p + 1) : ℕ) : ℚ) / ((∏ p ∈ F', p : ℕ) : ℚ) ≤
          ((1032 * (L.map (fun x => x.1 + 1)).prod : ℕ) : ℚ) / ((771 * (L.map Prod.fst).prod : ℕ) : ℚ) := by
        rw [Finset.prod_insert h3nF, Finset.prod_insert h3nF, hfnum, hfden]
        set LN : ℕ := (L.map (fun x => x.1 + 1)).prod
        set LD : ℕ := (L.map Prod.fst).prod
        have hLD0 : (LD : ℚ) ≠ 0 := by exact_mod_cast hfden0.ne'
        have hrewL : (((3 + 1) * LN : ℕ) : ℚ) / ((3 * LD : ℕ) : ℚ) =
            (4 / 3) * ((LN : ℚ) / (LD : ℚ)) := by
          push_cast; field_simp [hLD0]; try ring
        have hrewR : ((1032 * LN : ℕ) : ℚ) / ((771 * LD : ℕ) : ℚ) =
            (1032 / 771) * ((LN : ℚ) / (LD : ℚ)) := by
          push_cast; field_simp [hLD0]; try ring
        rw [hrewL, hrewR]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      exact z_std_3free_of_nat_lt hm20 hz hz7 he3 hP hFP' hzP hFcl'
        (fun q hq => hno3_all q (Finset.mem_sdiff.mp hq).1)
        (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self 3 F)) E
        ((L.map Prod.fst).contains 7) ((L.map Prod.fst).contains 31 || (z0 == 31))
        ((L.map Prod.fst).contains 127 || (z0 == 127))
        (fun h h7 => (Finset.mem_sdiff.mp h7).2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h))))
        (fun h h31 => by
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with hL | rfl
          · exact (Finset.mem_sdiff.mp h31).2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL))
          · exact hzP (Finset.mem_sdiff.mp h31).1)
        (fun h h127 => by
          simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
          rcases h with hL | rfl
          · exact (Finset.mem_sdiff.mp h127).2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL))
          · exact hzP (Finset.mem_sdiff.mp h127).1)
        (1032 * (L.map (fun x => x.1 + 1)).prod) (771 * (L.map Prod.fst).prod) (by omega) hfrat' hnat4
  -- Step 2: Now m % 4 = 2 -> 5 | 2^m + 1 -> 5 ∈ P, 3 ∈ P, and F'' = insert 5 (insert 3 F) is closed and 3-free!
  have h5dvd : 5 ∣ 2 ^ m + 1 := (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (d := 2) (by omega))
  have h5P : 5 ∈ P := S2 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (by simp; omega) 5 h5P (by norm_num)
  set F'' := insert 5 (insert 3 F)
  have hFP'' : F'' ⊆ P := Finset.insert_subset h5P (Finset.insert_subset h3P hFP)
  have hFcl'' : ∀ q ∈ P \ F'', ∀ x ∈ F'', ¬ x ∣ q + 1 := by
    intro q hq x hx
    have hqP := (Finset.mem_sdiff.mp hq).1; have hqF'' := (Finset.mem_sdiff.mp hq).2
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact S4 5 Nat.prime_five (by norm_num) (by simp; omega) h5dvd q hqP
    · rcases Finset.mem_insert.mp hx1 with rfl | hxF
      · intro hd3
        have hq5 := S3 3 Nat.prime_three (by norm_num) (by simp; omega) q hqP 5 h5P hd3 (by norm_num)
        exact hqF'' (hq5 ▸ Finset.mem_insert_self 5 _)
      · exact hFcl q (Finset.mem_sdiff.mpr ⟨hqP, fun h => hqF'' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩) x hxF
  have h5not3F : 5 ∉ insert 3 F := by simp [h5nF]
  have hfnum'' : ∏ p ∈ F'', (p + 1) = 24 * (L.map (fun x => x.1 + 1)).prod := by
    rw [Finset.prod_insert h5not3F, Finset.prod_insert h3nF, hfnum]; ring
  have hfden'' : ∏ p ∈ F'', p = 15 * (L.map Prod.fst).prod := by
    rw [Finset.prod_insert h5not3F, Finset.prod_insert h3nF, hfden]; ring
  -- Partition no3_15 into kill5, {823, 1663}, and surv8!
  have hpart3 : z0 ∈ ([223, 433, 853, 1777, 1783] : List ℕ) ∨ z0 = 823 ∨ z0 = 1663 ∨ z0 ∈ ([13, 31, 61, 103, 127, 487, 991, 1951] : List ℕ) := by
    have hchk : ([13, 31, 61, 103, 127, 223, 433, 487, 823, 853, 991, 1663, 1777, 1783, 1951] : List ℕ).all (fun x =>
        ([223, 433, 853, 1777, 1783] : List ℕ).contains x || x == 823 || x == 1663 ||
        ([13, 31, 61, 103, 127, 487, 991, 1951] : List ℕ).contains x) = true := by decide
    have hx := List.all_eq_true.mp hchk z0 hz_mem
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  rcases hpart3 with hk5 | rfl | rfl | hs8
  · -- Killed directly at a % 4 = 2!
    have hk5_c : ([223, 433, 853, 1777, 1783] : List ℕ).contains z0 = true := by simpa [List.contains_eq_mem] using hk5
    simp only [hk5_c, ↓reduceIte] at hnat2_b
    exfalso
    exact z_std_3free_of_nat_lt hm20 hz hz7 he3 hP hFP'' hzP hFcl''
      (fun q hq => hFcl'' q hq 3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F)))
      (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F))) E
      ((L.map Prod.fst).contains 7) ((L.map Prod.fst).contains 31 || (z0 == 31))
      ((L.map Prod.fst).contains 127 || (z0 == 127))
      (fun h h7 => (Finset.mem_sdiff.mp h7).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h)))))
      (fun h h31 => by
        simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with hL | rfl
        · exact (Finset.mem_sdiff.mp h31).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL)))
        · exact hzP (Finset.mem_sdiff.mp h31).1)
      (fun h h127 => by
        simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with hL | rfl
        · exact (Finset.mem_sdiff.mp h127).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL)))
        · exact hzP (Finset.mem_sdiff.mp h127).1)
      (24 * (L.map (fun x => x.1 + 1)).prod) (15 * (L.map Prod.fst).prod) (by omega)
      (by rw [hfnum'', hfden'']) (Nat.blt_eq.mp hnat2_b)
  · -- z = 823: F'' has {3, 5, 7, 13, 103}, so both 31 and 127 overflow (> 2)!
    exfalso
    have hL823 : L = [(103, 0), (13, 103), (7, 13)] := by
      have hchk : tbl.all (fun e => e.1 != 823 || e.2 == [(103, 0), (13, 103), (7, 13)]) = true := by decide
      have hx := List.all_eq_true.mp hchk (823, L) hmem
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hx
      exact hx.resolve_left (by simp)
    subst hL823
    have h31n : 31 ∉ P \ F'' := by
      intro h31
      have h31P := (Finset.mem_sdiff.mp h31).1; have h31F := (Finset.mem_sdiff.mp h31).2
      exact weight_kill hz hP (Finset.insert_subset h31P hFP'') E (by
        rw [Finset.prod_insert h31F, Finset.prod_insert h31F, hfnum'', hfden'']; decide)
    have h127n : 127 ∉ P \ F'' := by
      intro h127
      have h127P := (Finset.mem_sdiff.mp h127).1; have h127F := (Finset.mem_sdiff.mp h127).2
      exact weight_kill hz hP (Finset.insert_subset h127P hFP'') E (by
        rw [Finset.prod_insert h127F, Finset.prod_insert h127F, hfnum'', hfden'']; decide)
    have h7in : 7 ∈ F'' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by decide))
    exact z_std_3free_of_nat_lt hm20 hz hz7 he3 hP hFP'' hzP hFcl''
      (fun q hq => hFcl'' q hq 3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F)))
      (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F))) E
      true true true (fun _ h => (Finset.mem_sdiff.mp h).2 h7in) (fun _ => h31n) (fun _ => h127n)
      (24 * ([(103, 0), (13, 103), (7, 13)].map (fun x => x.1 + 1)).prod)
      (15 * ([(103, 0), (13, 103), (7, 13)].map Prod.fst).prod) (by decide)
      (by rw [hfnum'', hfden'']) (by decide)
  · -- z = 1663: F'' has {3, 5, 7, 13}, so 31 overflows (> 2), and without 31 tot = 1.993 < 2!
    exfalso
    have hL1663 : L = [(13, 0), (7, 13)] := by
      have hchk : tbl.all (fun e => e.1 != 1663 || e.2 == [(13, 0), (7, 13)]) = true := by decide
      have hx := List.all_eq_true.mp hchk (1663, L) hmem
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hx
      exact hx.resolve_left (by simp)
    subst hL1663
    have h31n : 31 ∉ P \ F'' := by
      intro h31
      have h31P := (Finset.mem_sdiff.mp h31).1; have h31F := (Finset.mem_sdiff.mp h31).2
      exact weight_kill hz hP (Finset.insert_subset h31P hFP'') E (by
        rw [Finset.prod_insert h31F, Finset.prod_insert h31F, hfnum'', hfden'']; decide)
    have h7in : 7 ∈ F'' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (by decide))
    exact z_std_3free_of_nat_lt hm20 hz hz7 he3 hP hFP'' hzP hFcl''
      (fun q hq => hFcl'' q hq 3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F)))
      (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F))) E
      true true false (fun _ h => (Finset.mem_sdiff.mp h).2 h7in) (fun _ => h31n) (by simp)
      (24 * ([(13, 0), (7, 13)].map (fun x => x.1 + 1)).prod)
      (15 * ([(13, 0), (7, 13)].map Prod.fst).prod) (by decide)
      (by rw [hfnum'', hfden'']) (by decide)
  · -- Surviving 8 primes: force 7 ∈ P!
    have h7P : 7 ∈ P := by
      by_cases h7L : (L.map Prod.fst).contains 7 = true
      · exact hFP (List.mem_toFinset.mpr (by simpa [List.contains_eq_mem] using h7L))
      · by_contra h7n
        have h7f : (L.map Prod.fst).contains 7 = false := Bool.eq_false_iff.mpr h7L
        have hk5f : ([223, 433, 853, 1777, 1783] : List ℕ).contains z0 = false := by
          have hdisj : ([13, 31, 61, 103, 127, 487, 991, 1951] : List ℕ).all (fun x => !([223, 433, 853, 1777, 1783] : List ℕ).contains x) = true := by decide
          simpa [Bool.not_eq_true'] using List.all_eq_true.mp hdisj z0 hs8
        have hs8t : ([13, 31, 61, 103, 127, 487, 991, 1951] : List ℕ).contains z0 = true := by simpa [List.contains_eq_mem] using hs8
        simp only [hk5f, Bool.false_eq_true, ↓reduceIte, hs8t, h7f, Bool.not_false, Bool.and_self] at hnat2_b
        exact z_std_3free_of_nat_lt hm20 hz hz7 he3 hP hFP'' hzP hFcl''
          (fun q hq => hFcl'' q hq 3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F)))
          (fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_insert_self 3 F))) E
          true ((L.map Prod.fst).contains 31 || (z0 == 31))
          ((L.map Prod.fst).contains 127 || (z0 == 127))
          (fun _ h => h7n (Finset.mem_sdiff.mp h).1)
          (fun h h31 => by
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
            rcases h with hL | rfl
            · exact (Finset.mem_sdiff.mp h31).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL)))
            · exact hzP (Finset.mem_sdiff.mp h31).1)
          (fun h h127 => by
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
            rcases h with hL | rfl
            · exact (Finset.mem_sdiff.mp h127).2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hL)))
            · exact hzP (Finset.mem_sdiff.mp h127).1)
          (24 * (L.map (fun x => x.1 + 1)).prod) (15 * (L.map Prod.fst).prod) (by omega)
          (by rw [hfnum'', hfden'']) (Nat.blt_eq.mp hnat2_b)
    exact ⟨hs8, hm_mod4, h3P, h5P, h7P⟩

-- z = 7: proves a % 4 = 2, 3 ∈ P, 5 ∈ P (kills Odd a and 4 | a via peeling 13 on j = 1).
theorem z7_props {m e : ℕ} {P : Finset ℕ}
    (hm20 : 20 ≤ m) (he3 : 3 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h7P : 7 ∉ P)
    (E : (2 ^ m + 1) * (1 + 7 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 7 ^ e * ∏ p ∈ P, p) :
    m % 4 = 2 ∧ 3 ∈ P ∧ 5 ∈ P := by
  have hz : Nat.Prime 7 := by norm_num
  have : Fact (Nat.Prime 7) := ⟨hz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S1, S2, S3, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hleaf7_bd : ∀ (S : Finset ℕ) (β : ℕ → ℚ),
      (∀ q ∈ S, q.Prime ∧ 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) →
      (∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 7 ^ j) →
      (13 ∈ S → β 13 ≤ (14 / 13) * (104 / 102)) →
      ∏ q ∈ S, β q ≤ ((14 / 13) * (104 / 102)) * (14 / 12) * (49 / 46) := by
    intro S β hβ hform h13b
    set S1 := S.filter (fun q => padicValNat 7 (q + 1) = 1)
    set S2 := S.filter (fun q => ¬ padicValNat 7 (q + 1) = 1)
    have hS1 : ∏ q ∈ S1, β q ≤ ((14 / 13) * (104 / 102)) * (14 / 12) := by
      set lo := S1.filter (fun q => padicValNat 2 (q + 1) = 1)
      set hi := S1.filter (fun q => ¬ padicValNat 2 (q + 1) = 1)
      have hsub : lo ⊆ {13} := by
        intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨k, j, _, _, hkj⟩ := hform q h2.1
        have hv2 : padicValNat 2 (q + 1) = k := by
          rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
        have hv7 : padicValNat 7 (q + 1) = j := by
          rw [hkj, padicValNat.mul (by positivity) (by positivity),
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
            zero_add, padicValNat.prime_pow]
        have hk1 : k = 1 := by omega
        have hj1 : j = 1 := by omega
        rw [hk1, hj1] at hkj; simp only [Finset.mem_singleton]; omega
      have hlo : ∏ q ∈ lo, β q ≤ (14 / 13) * (104 / 102) := by
        by_cases h13lo : 13 ∈ lo
        · have heq : lo = {13} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h13lo)
          rw [heq, Finset.prod_singleton]
          exact h13b (Finset.mem_filter.mp (Finset.mem_filter.mp h13lo).1).1
        · have hemp : lo = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq; have := Finset.mem_singleton.mp (hsub hq); subst this; exact h13lo hq
          rw [hemp, Finset.prod_empty]; norm_num
      have hhi : ∏ q ∈ hi, β q ≤ 14 / 12 := by
        have h := leafz_fixed_j_bound hz (by norm_num) (k0 := 2) (j := 1) (by norm_num) (by norm_num) hi β
          (fun q hq => ⟨(hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1,
            (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2⟩)
          (fun q hq => by
            have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
            obtain ⟨k, j, hk, _, hkj⟩ := hform q h2.1
            have hv2 : padicValNat 2 (q + 1) = k := by
              rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
                padicValNat.eq_zero_of_not_dvd (fun hd => by
                  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
            have hv7 : padicValNat 7 (q + 1) = j := by
              rw [hkj, padicValNat.mul (by positivity) (by positivity),
                padicValNat.eq_zero_of_not_dvd (fun hd => by
                  have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
                zero_add, padicValNat.prime_pow]
            exact ⟨k, by omega, by rw [show j = 1 by omega] at hkj; exact hkj⟩)
        exact h.trans (by norm_num)
      rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) = 1) β]
      exact mul_le_mul hlo hhi
        (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1) (by norm_num)
    have hS2 : ∏ q ∈ S2, β q ≤ 49 / 46 := by
      have h := leafz_box_bound hz (by norm_num) (j0 := 2) (by norm_num) S2 β
        (fun q hq => ⟨(hβ q (Finset.mem_filter.mp hq).1).2.1, (hβ q (Finset.mem_filter.mp hq).1).2.2⟩)
        (fun q hq => by
          obtain ⟨hqS, hne⟩ := Finset.mem_filter.mp hq
          obtain ⟨k, j, hk, hj, hkj⟩ := hform q hqS
          have hv7 : padicValNat 7 (q + 1) = j := by
            rw [hkj, padicValNat.mul (by positivity) (by positivity),
              padicValNat.eq_zero_of_not_dvd (fun hd => by
                have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
              zero_add, padicValNat.prime_pow]
          exact ⟨k, j, hk, by omega, hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 7 (q + 1) = 1) β]
    exact mul_le_mul hS1 hS2 (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2.1) (by norm_num)
  have hm_mod4 : m % 4 = 2 := by
    by_contra hne2
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hm4 : m % 4 = 0 := by have := Nat.even_iff.mp hm_ev; omega
      obtain ⟨c, hcP, hcd, hc3, hc257⟩ := exists_p0_ge_257 (by omega) hm4 hz (by norm_num) hP E
      have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (by decide) c hcP hc3
      have hcne3 : c ≠ 3 := by omega
      have hbase : (((1 + 7 ^ e) * ∏ p ∈ ({c, 3} : Finset ℕ), (p + 1) : ℕ) : ℚ) /
          ((7 ^ e * ∏ p ∈ ({c, 3} : Finset ℕ), p : ℕ) : ℚ) ≤
          ((1 + 7 ^ 3 : ℕ) : ℚ) / ((7 ^ 3 : ℕ) : ℚ) * ((258 / 257) * (4 / 3)) := by
        rw [Finset.prod_pair hcne3, Finset.prod_pair hcne3]
        have h1 := one_add_pow_ratio_le (z := 7) (by norm_num) he3
        have hc_le : ((c : ℚ) + 1) / (c : ℚ) ≤ 258 / 257 := by
          have hc0 : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
          have hc257q : (257 : ℚ) ≤ c := by exact_mod_cast hc257
          rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
        have hL : (((1 + 7 ^ e) * ((c + 1) * (3 + 1)) : ℕ) : ℚ) / ((7 ^ e * (c * 3) : ℕ) : ℚ) =
            (((1 + 7 ^ e : ℕ) : ℚ) / ((7 ^ e : ℕ) : ℚ)) * ((((c : ℚ) + 1) / (c : ℚ)) * (4 / 3)) := by
          push_cast; field_simp [show (c : ℚ) ≠ 0 by exact_mod_cast (by omega : c ≠ 0)]
        rw [hL]; exact mul_le_mul h1 (mul_le_mul_of_nonneg_right hc_le (by norm_num)) (by positivity) (by positivity)
      exact z_three_free_kill hm20 hz (by norm_num) hP (Finset.insert_subset hcP (Finset.singleton_subset_iff.mpr h3P)) h7P
        (fun q hq x hx => by
          have hqP := (Finset.mem_sdiff.mp hq).1; have hqF := (Finset.mem_sdiff.mp hq).2
          rcases Finset.mem_insert.mp hx with hxc | hx3
          · rw [hxc]
            exact S4 c (hP c hcP).1 (hP c hcP).2 (by intro h; exact h7P (Finset.mem_singleton.mp h ▸ hcP)) hcd q hqP
          · rw [Finset.mem_singleton.mp hx3]
            intro hd3
            have hqc := S3 3 Nat.prime_three (by norm_num) (by decide) q hqP c hcP hd3 hc3
            rw [hqc] at hqF; exact hqF (Finset.mem_insert_self c _))
        (fun q hq hd3 => by
          have hqc := S3 3 Nat.prime_three (by norm_num) (by decide) q (Finset.mem_sdiff.mp hq).1 c hcP hd3 hc3
          have hqF := (Finset.mem_sdiff.mp hq).2; rw [hqc] at hqF; exact hqF (Finset.mem_insert_self c _))
        (by simp) E hbase (by positivity)
        true false false (fun _ h => h7P (Finset.mem_sdiff.mp h).1) (by simp) (by simp)
        (zl_q := ((14 / 13) * (104 / 102)) * (14 / 12) * (49 / 46)) (by norm_num)
        (fun S β hβ hform h13b => hleaf7_bd S β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.2.1, (hβ q hq).2.2.2⟩) hform h13b)
        (by norm_num)
    · have h3dvd : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases hm_odd with ⟨k, rfl⟩; omega))
      have h3P : 3 ∈ P := S2 3 Nat.prime_three (by norm_num) (by decide) h3dvd
      have hno3 : ∀ q ∈ P, ¬ 3 ∣ q + 1 := fun q hq => S4 3 Nat.prime_three (by norm_num) (by decide) h3dvd q hq
      have hbase : (((1 + 7 ^ e) * ∏ p ∈ ({3} : Finset ℕ), (p + 1) : ℕ) : ℚ) /
          ((7 ^ e * ∏ p ∈ ({3} : Finset ℕ), p : ℕ) : ℚ) ≤ ((1 + 7 ^ 3 : ℕ) : ℚ) / ((7 ^ 3 : ℕ) : ℚ) * (4 / 3) := by
        simp only [Finset.prod_singleton]
        have h1 := one_add_pow_ratio_le (z := 7) (by norm_num) he3
        have hL : (((1 + 7 ^ e) * 4 : ℕ) : ℚ) / ((7 ^ e * 3 : ℕ) : ℚ) =
            (((1 + 7 ^ e : ℕ) : ℚ) / ((7 ^ e : ℕ) : ℚ)) * (4 / 3) := by push_cast; ring
        rw [hL]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)
      exact z_three_free_kill hm20 hz (by norm_num) hP (Finset.singleton_subset_iff.mpr h3P) h7P
        (fun q hq c hc => by rw [Finset.mem_singleton.mp hc]; exact hno3 q (Finset.mem_sdiff.mp hq).1)
        (fun q hq => hno3 q (Finset.mem_sdiff.mp hq).1) (by simp) E hbase (by positivity)
        true false false (fun _ h => h7P (Finset.mem_sdiff.mp h).1) (by simp) (by simp)
        (zl_q := ((14 / 13) * (104 / 102)) * (14 / 12) * (49 / 46)) (by norm_num)
        (fun S β hβ hform h13b => hleaf7_bd S β (fun q hq => ⟨(hβ q hq).1, (hβ q hq).2.2.1, (hβ q hq).2.2.2⟩) hform h13b)
        (by norm_num)
  have h5P : 5 ∈ P := S2 5 Nat.prime_five (by norm_num) (by decide)
    ((by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (d := 2) (by omega)))
  have h3P : 3 ∈ P := S1 3 Nat.prime_three (by norm_num) (by decide) 5 h5P (by norm_num)
  exact ⟨hm_mod4, h3P, h5P⟩

-- z = 5, Odd e >= 41: proves a % 4 = 2 and forced 3, 7, 13, 19 ∈ P.
set_option maxHeartbeats 1200000 in
theorem z5_props {m e : ℕ} {P : Finset ℕ}
    (hm20 : 20 ≤ m) (heo : Odd e) (he41 : 41 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p) :
    m % 4 = 2 ∧ 3 ∈ P ∧ 7 ∈ P ∧ 13 ∈ P ∧ 19 ∈ P := by
  have hz : Nat.Prime 5 := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨hz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S1, S2, -, -, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3z : 3 ∣ 1 + 5 ^ e := (by norm_num : 3 ∣ 1 + 5).trans (one_add_dvd_odd_pow heo)
  have h3P : 3 ∈ P := S7 3 Nat.prime_three (by norm_num) (by decide) h3z
  have hno3 : ∀ q ∈ P, ¬ 3 ∣ q + 1 := fun q hq => S8 3 Nat.prime_three (by norm_num) (by decide) h3z q hq
  have hm_mod4 : m % 4 = 2 := by
    by_contra hne2
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hm4 : m % 4 = 0 := by have := Nat.even_iff.mp hm_ev; omega
      obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
      obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ (4 * k) + 1) (two_pow_mod_three_even (by omega))
      have hc2 : c ≠ 2 := by
        rintro rfl
        have h2m : 2 ∣ 2 ^ (4 * k) := dvd_pow_self 2 (by omega)
        have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
        omega
      have hc5 : c ≠ 5 := by
        rintro rfl
        exact not_dvd_two_pow_mul_of_odd_ord (b := 4) (u := 1) (k := k) Nat.prime_five (by norm_num) rfl ⟨0, by norm_num⟩ (by norm_num) hcd
      have hcP : c ∈ P := S2 c hcp hc2 (by simpa using hc5) hcd
      exact hno3 c hcP (by omega)
    · have h3m : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 1 + 1).trans (tpd (d := 1) (by rcases hm_odd with ⟨k, rfl⟩; omega))
      exact S_sq hP (prime_dvd_prime_pow hz) E Nat.prime_three (by norm_num) (by decide)
        ((mul_dvd_mul h3m h3z).mul_right _)
  have hFP : ({3} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr h3P
  have hE' := strip_subset_z hFP E
  have hP' : ∀ p ∈ P \ {3}, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hK0 : 0 < 5 ^ e * ∏ p ∈ ({3} : Finset ℕ), p := by rw [Finset.prod_singleton]; positivity
  have hbase : (((1 + 5 ^ e) * ∏ p ∈ ({3} : Finset ℕ), (p + 1) : ℕ) : ℚ) /
      ((5 ^ e * ∏ p ∈ ({3} : Finset ℕ), p : ℕ) : ℚ) ≤ ((1 + 5 ^ 41 : ℕ) : ℚ) / ((5 ^ 41 : ℕ) : ℚ) * (4 / 3) := by
    simp only [Finset.prod_singleton]
    have h1 := one_add_pow_ratio_le (z := 5) (by norm_num) he41
    have hL : (((1 + 5 ^ e) * 4 : ℕ) : ℚ) / ((5 ^ e * 3 : ℕ) : ℚ) =
        (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) * (4 / 3) := by push_cast; ring
    rw [hL]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  have hz5_kill : ∀ (ex7 ex13 ex19 : Bool),
      (ex7 = true → 7 ∉ P \ {3}) → (ex13 = true → 13 ∉ P \ {3}) → (ex19 = true → 19 ∉ P \ {3}) →
      (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 5 ^ 41 : ℕ) : ℚ) / ((5 ^ 41 : ℕ) : ℚ) * (4 / 3)) *
        (((if ex7 then (1 : ℚ) else if ex13 then (8 / 7) * (98 / 96) else 832 / 663) *
          (15616 / 14823) * (12192 / 12065) * (2048 / 2047)) *
         (((if ex19 then (1 : ℚ) else (20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) *
           (80 / 78) * (320 / 318)) * ((200 / 198) * (200 / 198)) * (125 / 122))) < 2 → False := by
    intro ex7 ex13 ex19 h7x h13x h19x hnum
    let b73 : ℚ := (74 / 73) * (1460 / 1458)
    let b37 : ℚ := (38 / 37) * b73
    let b19 : ℚ := (20 / 19) * b37
    let b13 : ℚ := (14 / 13) * (104 / 102)
    let b7v : ℚ := if ex13 then (8 / 7) * (98 / 96) else (8 / 7) * b13
    let b61 : ℚ := (62 / 61) * (488 / 486)
    let b31 : ℚ := (32 / 31) * b61
    let b127 : ℚ := (128 / 127) * (762 / 760)
    let β : ℕ → ℚ := fun x =>
      if x = 7 then b7v else if x = 13 then b13 else if x = 31 then b31
      else if x = 61 then b61 else if x = 127 then b127
      else if x = 19 then b19 else if x = 37 then b37 else if x = 73 then b73
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P \ {3}, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e1 : p = 7; · subst e1; simp only [β]; cases ex13 <;> norm_num [b7v, b13]
      by_cases e2 : p = 13; · subst e2; simp only [β]; norm_num [b13]
      by_cases e3 : p = 31; · subst e3; simp only [β]; norm_num [b31, b61]
      by_cases e4 : p = 61; · subst e4; simp only [β]; norm_num [b61]
      by_cases e5 : p = 127; · subst e5; simp only [β]; norm_num [b127]
      by_cases e6 : p = 19; · subst e6; simp only [β]; norm_num [b19, b37, b73]
      by_cases e7 : p = 37; · subst e7; simp only [β]; norm_num [b37, b73]
      by_cases e8 : p = 73; · subst e8; simp only [β]; norm_num [b73]
      simp only [β, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7, if_neg e8]
      exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
    have h4β : ∀ p ∈ P \ {3}, ∀ c ∈ P \ {3}, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 5 ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd hmin hne
      have hpp := (hP' p hp).1; have hwp := (hBd p hp).2
      have h3p := hno3 p (Finset.mem_sdiff.mp hp).1
      have hspec : c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127 ∨ c = 19 ∨ c = 37 ∨ c = 73 := by
        by_contra hnot; push Not at hnot
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hnot
        exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8])
      rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show β 7 = b7v by simp [β]]
        have h7next : p = 13 ∨ 97 ≤ p := by
          by_contra h; push Not at h; obtain ⟨h13, hlt⟩ := h
          have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
          obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
          have hk0 : 1 ≤ k := by omega
          have hk6 : k ≤ 6 := by omega
          have hpv : p = 14 * k - 1 := by omega
          rw [hpv] at hpp h13; rw [hk] at h3p
          interval_cases k <;> first | (exact h13 rfl) | (exact h3p (by decide)) | (norm_num at hpp; done)
        rcases h7next with rfl | hfar
        · cases hex13 : ex13
          · rw [show β 13 = b13 by simp [β]]; simp [b7v, hex13]; norm_num [b13]
          · exact absurd hp (h13x hex13)
        · cases ex13 <;> exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b7v, b13])
      · rw [show β 13 = b13 by simp [β]]
        have h13next : 103 ≤ p := by
          by_contra h; push Not at h
          have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
          obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
          have hk0 : 1 ≤ k := by omega
          have hk3 : k ≤ 3 := by omega
          have hpv : p = 26 * k - 1 := by omega
          rw [hpv] at hpp; rw [hk] at h3p
          interval_cases k <;> first | (exact h3p (by decide)) | (norm_num at hpp; done)
        exact far_step (c := 13) (N := 103) (by norm_num) h13next hwp (by norm_num [b13])
      · rw [show β 31 = b31 by simp [β]]
        have h31next : p = 61 ∨ 433 ≤ p := by
          by_contra h; push Not at h; obtain ⟨h61, hlt⟩ := h
          have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
          obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
          have hk0 : 1 ≤ k := by omega
          have hk6 : k ≤ 6 := by omega
          have hpv : p = 62 * k - 1 := by omega
          rw [hpv] at hpp h61; rw [hk] at h3p
          interval_cases k <;> first | (exact h61 rfl) | (exact h3p (by decide)) | (norm_num at hpp; done)
        rcases h31next with rfl | hfar
        · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
        · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
      · rw [show β 61 = b61 by simp [β]]
        have h61next : 487 ≤ p := by
          by_contra h; push Not at h
          have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
          obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
          have hk0 : 1 ≤ k := by omega
          have hk3 : k ≤ 3 := by omega
          have hpv : p = 122 * k - 1 := by omega
          rw [hpv] at hpp; rw [hk] at h3p
          interval_cases k <;> first | (exact h3p (by decide)) | (norm_num at hpp; done)
        exact far_step (c := 61) (N := 487) (by norm_num) h61next hwp (by norm_num [b61])
      · rw [show β 127 = b127 by simp [β]]
        exact far_step (c := 127) (N := 761) (by norm_num) (nx127_no35 hpp hd) hwp (by norm_num [b127])
      · rw [show β 19 = b19 by simp [β]]
        rcases nx19_no3 hpp hd h3p with rfl | hfar
        · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73]
        · exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num [b19, b37, b73])
      · rw [show β 37 = b37 by simp [β]]
        rcases nx37_no3 hpp hd h3p with rfl | hfar
        · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
        · exact far_step (c := 37) (N := 369) (by norm_num) hfar hwp (by norm_num [b37, b73])
      · rw [show β 73 = b73 by simp [β]]
        have h73next : 1459 ≤ p := by
          by_contra h; push Not at h
          have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
          obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
          have hk0 : 1 ≤ k := by omega
          have hk9 : k ≤ 9 := by omega
          have hpv : p = 146 * k - 1 := by omega
          have hno7 : ¬ 7 ∣ p + 1 := fun hd7 => by
            have := hmin 7 (by norm_num) (by norm_num) (by decide) hd7; omega
          rw [hpv] at hpp; rw [hk] at h3p hno7
          interval_cases k <;> first | (exact h3p (by decide)) | (exact hno7 (by decide)) | (norm_num at hpp; done)
        exact far_step (c := 73) (N := 1459) (by norm_num) h73next hwp (by norm_num [b73])
    obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip_z hz (by simp; norm_num)) hK0 hE' β hBd h4β
    have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := by
      intro q hq c hc h2 hd
      rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hc3
      · rfl
      · rw [Finset.mem_singleton.mp hc3] at hd; exact absurd hd (hno3 q (Finset.mem_sdiff.mp (hLP' hq)).1)
    have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
    let w7 : ℚ := if ex7 then 1 else if ex13 then (8 / 7) * (98 / 96) else 832 / 663
    have hw7 : 1 ≤ w7 ∧ w7 ≤ 8 / 6 := by cases ex7 <;> cases ex13 <;> norm_num [w7]
    let β' : ℕ → ℚ := fun x => if x = 3 then 1 else if x = 7 then w7 else β x
    have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ (w7 * (15616 / 14823) * (12192 / 12065)) * (2048 / 2047) := by
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxPF := hLP' (Finset.mem_filter.mp hx).1
        have hne3 : x ≠ 3 := fun hx3 => (Finset.mem_sdiff.mp (hx3 ▸ hxPF)).2 (by simp)
        by_cases hx7 : x = 7
        · subst hx7
          have hn7 : ex7 = false := by cases h : ex7; rfl; exact absurd hxPF (h7x h)
          cases ex13 <;> simp [β', β, w7, hn7, b7v, b13] <;> norm_num
        · simp [β', hne3, hx7]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
        (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, hn5⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxL := (Finset.mem_filter.mp hx).1; have hxPF := hLP' hxL
          have hne3 : x ≠ 3 := fun hx3 => (Finset.mem_sdiff.mp (hx3 ▸ hxPF)).2 (by simp)
          by_cases hx7 : x = 7
          · subst hx7; rw [show β' 7 = w7 by simp [β']]; exact ⟨by linarith, by linarith⟩
          · simp only [β', if_neg hne3, if_neg hx7]; exact ⟨hpos x hxL, (hBd x hxPF).2⟩)
        (by rw [show β' 3 = 1 by simp [β'], show β' 7 = w7 by simp [β'],
              show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]]
            exact ⟨le_refl _, hw7.1, by norm_num [b31, b61], by norm_num [b127]⟩)
      rw [show β' 3 = 1 by simp [β'], show β' 7 = w7 by simp [β'],
        show β' 31 = b31 by simp [β', β], show β' 127 = b127 by simp [β', β]] at h
      have hb31_eq : b31 = 15616 / 14823 := by norm_num [b31, b61]
      have hb127_eq : b127 = 12192 / 12065 := by norm_num [b127]
      rw [hb31_eq, hb127_eq] at h; linarith
    set S := L.filter (fun x => 5 ∣ x + 1)
    have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
      intro q hq; obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega) (hleaf5 q hqL)
      have hk1 : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        have hodd : Odd q := (hP' q (hLP' hqL)).1.odd_of_ne_two (hP' q (hLP' hqL)).2
        have h5o : Odd (5 ^ j) := Odd.pow (by decide)
        rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
        rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
      have hj1 : 1 ≤ j := by
        by_contra h0; have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at hkj
        have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow (hkj ▸ hq5)); omega
      exact ⟨k, j, hk1, hj1, hkj⟩
    let w19 : ℚ := if ex19 then 1 else b19
    have hw19 : 1 ≤ w19 := by cases ex19 <;> norm_num [w19, b19, b37, b73]
    set S1 := S.filter (fun q => padicValNat 5 (q + 1) = 1)
    set R1 := S.filter (fun q => ¬ padicValNat 5 (q + 1) = 1)
    set S2 := R1.filter (fun q => padicValNat 5 (q + 1) = 2)
    set S3 := R1.filter (fun q => ¬ padicValNat 5 (q + 1) = 2)
    have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat 5 (q + 1) ∧
        q + 1 = 2 ^ padicValNat 2 (q + 1) * 5 ^ padicValNat 5 (q + 1) := by
      intro q hq; obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hq
      have hv2 : padicValNat 2 (q + 1) = k := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
      have hv5 : padicValNat 5 (q + 1) = j := by
        rw [hkj, padicValNat.mul (by positivity) (by positivity),
          padicValNat.eq_zero_of_not_dvd (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
          zero_add, padicValNat.prime_pow]
      exact ⟨hv2 ▸ hk1, hv5 ▸ hj1, by rw [hv2, hv5]; exact hkj⟩
    have hS1 : ∏ q ∈ S1, β q ≤ w19 * (80 / 78) * (320 / 318) := by
      set lo := S1.filter (fun q => padicValNat 2 (q + 1) ≤ 6)
      set hi := S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 6)
      have hsub : lo ⊆ {19, 79} := by
        intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        obtain ⟨hk1, _, hkj⟩ := hv_pair q h2.1; rw [h2.2] at hkj
        set k := padicValNat 2 (q + 1); have hk6 : k ≤ 6 := h1.2
        have hqp := (hP' q (hLP' (Finset.mem_filter.mp h2.1).1)).1
        have hqv : q = 2 ^ k * 5 - 1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqv] at hqp ⊢
        interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
      let g1 : ℕ → ℚ := fun x => if x = 19 then w19 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hlo : ∏ q ∈ lo, β q ≤ w19 * (80 / 78) := by
        have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g1 q := by
          refine Finset.prod_le_prod (fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le) fun q hq => ?_
          have hqPF := hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
          rcases Finset.mem_insert.mp (hsub hq) with rfl | hq79
          · have hn19 : ex19 = false := by cases h : ex19; rfl; exact absurd hqPF (h19x h)
            simp [g1, β, w19, hn19]
          · have rfl79 := Finset.mem_singleton.mp hq79; subst rfl79
            simp only [g1, if_neg (by norm_num : (79 : ℕ) ≠ 19)]; exact (hBd 79 hqPF).2
        have hle2 := prod_subset_one_le (f := g1) hsub
          (fun q hq => by
            rcases Finset.mem_insert.mp (hsub hq) with rfl | hq79
            · simp [g1]; linarith
            · rw [Finset.mem_singleton.mp hq79]; simp [g1]; norm_num)
          (fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hq79
            · simp [g1]; linarith
            · rw [Finset.mem_singleton.mp hq79]; simp [g1]; norm_num)
        have h3 : ∏ q ∈ ({19, 79} : Finset ℕ), g1 q = w19 * (80 / 78) := by
          rw [Finset.prod_pair (by norm_num)]; simp [g1]; norm_num
        linarith
      have hhi : ∏ q ∈ hi, β q ≤ 320 / 318 := by
        have h := leafz_fixed_j_bound hz (by norm_num) (k0 := 7) (j := 1) (by norm_num) (by norm_num) hi β
          (fun q hq => ⟨(hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le,
            (hBd q (hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)).2⟩)
          (fun q hq => by
            have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
            obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
            exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
        exact h.trans (by norm_num)
      rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) ≤ 6) β]
      exact mul_le_mul hlo hhi
        (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le)
        (mul_nonneg (by linarith) (by norm_num))
    have hS2 : ∏ q ∈ S2, β q ≤ (200 / 198) * (200 / 198) := by
      set lo := S2.filter (fun q => padicValNat 2 (q + 1) ≤ 3)
      set hi := S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 3)
      have hsub : lo ⊆ {199} := by
        intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1; have h3 := Finset.mem_filter.mp h2.1
        obtain ⟨hk1, _, hkj⟩ := hv_pair q h3.1; rw [h2.2] at hkj
        set k := padicValNat 2 (q + 1); have hk3 : k ≤ 3 := h1.2
        have hqp := (hP' q (hLP' (Finset.mem_filter.mp h3.1).1)).1
        have hqv : q = 2 ^ k * 25 - 1 := by omega
        simp only [Finset.mem_singleton]; rw [hqv] at hqp ⊢
        interval_cases k <;> first | rfl | (norm_num at hqp; done)
      have hlo : ∏ q ∈ lo, β q ≤ 200 / 198 := by
        have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod (fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).le)
            (fun q hq => (hBd q (hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)).2)
        have hle2 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
          (fun q hq => by have := Finset.mem_singleton.mp (hsub hq); subst this; norm_num)
          (fun q hq => by have := Finset.mem_singleton.mp hq; subst this; norm_num)
        rw [Finset.prod_singleton] at hle2; exact hle1.trans (hle2.trans (by norm_num))
      have hhi : ∏ q ∈ hi, β q ≤ 200 / 198 := by
        have h := leafz_fixed_j_bound hz (by norm_num) (k0 := 4) (j := 2) (by norm_num) (by norm_num) hi β
          (fun q hq => ⟨(hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).le,
            (hBd q (hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)).2⟩)
          (fun q hq => by
            have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1; have h3 := Finset.mem_filter.mp h2.1
            obtain ⟨_, _, hkj⟩ := hv_pair q h3.1
            exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
        exact h.trans (by norm_num)
      rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun q => padicValNat 2 (q + 1) ≤ 3) β]
      exact mul_le_mul hlo hhi
        (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).le)
        (by norm_num)
    have hS3 : ∏ q ∈ S3, β q ≤ 125 / 122 := by
      have h := leafz_box_bound hz (by norm_num) (j0 := 3) (by norm_num) S3 β
        (fun q hq => ⟨(hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le,
          (hBd q (hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)).2⟩)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h2.1
          exact ⟨padicValNat 2 (q + 1), padicValNat 5 (q + 1), hk1, by omega, hkj⟩)
      exact h.trans (by norm_num)
    have hR1 : ∏ q ∈ R1, β q ≤ ((200 / 198) * (200 / 198)) * (125 / 122) := by
      rw [← Finset.prod_filter_mul_prod_filter_not R1 (fun q => padicValNat 5 (q + 1) = 2) β]
      exact mul_le_mul hS2 hS3
        (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le)
        (by norm_num)
    have hZ : ∏ q ∈ S, β q ≤ (w19 * (80 / 78) * (320 / 318)) * (((200 / 198) * (200 / 198)) * (125 / 122)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 5 (q + 1) = 1) β]
      exact mul_le_mul hS1 hR1
        (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le)
        (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by norm_num))
    have hM_nn : 0 ≤ (w7 * (15616 / 14823) * (12192 / 12065)) * (2048 / 2047) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by norm_num)) (by norm_num)
    have hX : ∏ x ∈ L, β x ≤ ((w7 * (15616 / 14823) * (12192 / 12065)) * (2048 / 2047)) *
        ((w19 * (80 / 78) * (320 / 318)) * (((200 / 198) * (200 / 198)) * (125 / 122))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) hM_nn
    have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
    have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (by positivity)) hprod_nn)
    have hZnn : 0 ≤ (w19 * (80 / 78) * (320 / 318)) * (((200 / 198) * (200 / 198)) * (125 / 122)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by norm_num)) (by norm_num)
    have hnum' : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 5 ^ 41 : ℕ) : ℚ) / ((5 ^ 41 : ℕ) : ℚ) * (4 / 3)) *
        (((w7 * (15616 / 14823) * (12192 / 12065)) * (2048 / 2047)) *
         ((w19 * (80 / 78) * (320 / 318)) * (((200 / 198) * (200 / 198)) * (125 / 122)))) < 2 := by
      simpa only [w7, w19, b19, b37, b73, mul_assoc] using hnum
    exact close_20 hm20 (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
      (mul_nonneg hM_nn hZnn) hnum'
  have h7P : 7 ∈ P := by
    by_contra h7n
    exact hz5_kill true false false (fun _ h => h7n (Finset.mem_sdiff.mp h).1) (by simp) (by simp) (by norm_num)
  have h13P : 13 ∈ P := by
    by_contra h13n
    exact hz5_kill false true false (by simp) (fun _ h => h13n (Finset.mem_sdiff.mp h).1) (by simp) (by norm_num)
  have h19P : 19 ∈ P := by
    by_contra h19n
    exact hz5_kill false false true (by simp) (by simp) (fun _ h => h19n (Finset.mem_sdiff.mp h).1) (by norm_num)
  exact ⟨hm_mod4, h3P, h7P, h13P, h19P⟩

-- Section 7. Main reduction theorem.

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 19 (max A1 A2), fun n hn z hz hz5 hz2100 hs _ hfive hseven heo hclean => ?_⟩
  by_cases ha19 : padicValNat 2 n ≤ 19
  · exact ha19.trans (le_max_left _ _)
  have ha20 : 20 ≤ padicValNat 2 n := by omega
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨hP, hzP, he3, E⟩ := setup_z hn hz hz5 hs heo
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have hclean1 := (hclean 1 (n.factorization z) (by decide) heo (by ring)).2 1 (one_dvd _)
  have hsurv := d1_sieve hz hz5 hz2100 hclean1
  have hpart : z = 5 ∨ z = 7 ∨
      z ∈ ([19, 37, 43, 73, 79, 139, 151, 157, 163, 277, 307, 313, 331, 367, 571, 601, 607, 613, 619, 631, 643, 661, 733, 751, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1303, 1321, 1327, 1471, 1531, 2053] : List ℕ) ∨
      z ∈ ([11, 23, 47, 83, 167, 191, 311, 383, 743, 1487, 1523] : List ℕ) ∨
      z ∈ ([41, 617, 761, 1301] : List ℕ) ∨
      z ∈ ([13, 31, 61, 103, 127, 223, 433, 487, 823, 853, 991, 1663, 1777, 1783, 1951] : List ℕ) := by
    have hchk : ([5, 7, 11, 13, 19, 23, 31, 37, 41, 43, 47, 61, 73, 79, 83, 103, 127, 139, 151, 157, 163, 167, 191, 223, 277, 307, 311, 313, 331, 367, 383, 433, 487, 571, 601, 607, 613, 617, 619, 631, 643, 661, 733, 743, 751, 761, 823, 853, 991, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1301, 1303, 1321, 1327, 1471, 1487, 1523, 1531, 1663, 1777, 1783, 1951, 2053] : List ℕ).all (fun x =>
        x == 5 || x == 7 || ([19, 37, 43, 73, 79, 139, 151, 157, 163, 277, 307, 313, 331, 367, 571, 601, 607, 613, 619, 631, 643, 661, 733, 751, 1021, 1039, 1063, 1117, 1201, 1213, 1231, 1237, 1279, 1303, 1321, 1327, 1471, 1531, 2053] : List ℕ).contains x ||
        ([11, 23, 47, 83, 167, 191, 311, 383, 743, 1487, 1523] : List ℕ).contains x ||
        ([41, 617, 761, 1301] : List ℕ).contains x ||
        ([13, 31, 61, 103, 127, 223, 433, 487, 823, 853, 991, 1663, 1777, 1783, 1951] : List ℕ).contains x) = true := by decide
    have hx := List.all_eq_true.mp hchk z hsurv
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hx
    rcases hx with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  rcases hpart with rfl | rfl | hcons | hm43 | hm41 | hno3
  · -- z = 5 -> H1
    obtain ⟨hf1, hf2⟩ := hfive rfl
    have he41 : 41 ≤ n.factorization 5 := by
      rcases hf1 with h2 | h4 | h41
      · rcases heo with ⟨k, hk⟩; omega
      · rcases heo with ⟨k, hk⟩; omega
      · exact h41
    obtain ⟨hm4, h3P, h7P, h13P, h19P⟩ := z5_props ha20 heo he41 hP hzP E
    exact (hA1 n hn hs heo he41 hf2 hm4 (hPn 3 h3P) (hPn 7 h7P) (hPn 13 h13P) (hPn 19 h19P) hclean).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · -- z = 7 -> H2
    obtain ⟨hm4, h3P, h5P⟩ := z7_props ha20 he3 hP hzP E
    exact (hA2 n hn 7 (by decide) hs heo hseven hm4 (hPn 3 h3P) (hPn 5 h5P) (fun h => absurd rfl h) hclean).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · -- 38 (z = 1 mod 3, 3 in chain) primes -> False
    exact absurd (kill_mod3_1_consumed38 (by omega) hz heo hP E hcons) id
  · -- 11 (z = 2 mod 3, z = 3 mod 4) primes -> False
    exact absurd (kill_mod3_2_mod4_3_11 (by omega) hz heo hP E hm43) id
  · -- 4 (z = 2 mod 3, z = 1 mod 4) primes -> False
    exact absurd (kill_mod3_2_mod4_1_4 ha20 hz heo he3 hP hzP E hm41) id
  · -- 15 no-3 primes -> 7 eliminated, 8 surviving into H2 with a % 4 = 2 and 3, 5, 7 | n!
    obtain ⟨hs8, hm4, h3P, h5P, h7P⟩ := no3_15_analyze ha20 hz heo he3 hP hzP E hno3
    have hzH2 : z ∈ ({7, 13, 31, 61, 103, 127, 487, 991, 1951} : Finset ℕ) :=
      Finset.mem_insert_of_mem (by simpa using hs8)
    exact (hA2 n hn z hzH2 hs heo hseven hm4 (hPn 3 h3P) (hPn 5 h5P) (fun _ => hPn 7 h7P) hclean).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1
