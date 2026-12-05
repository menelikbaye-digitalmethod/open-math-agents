import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Exact prime-chain obstructions for the dyadic exponent of three. -/
namespace LTS1052Dyadic
open scoped BigOperators
private theorem zmod_ne_one {p v : ℕ} (hv1 : 1 < v) (hvp : v < p) : (v : ZMod p) ≠ 1 := by
  intro h
  have h1 : ((v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem prime_pow_mem {P : Finset ℕ} {u v p : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q) (hp : p.Prime) (hp3 : 3 < p)
    (hd : p ∣ 2^u * 3^v * ∏ q ∈ P, q) : p ∈ P := by
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
      omega
  · obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hp (hP q hq).1).mp hpq]

private theorem no_square {P : Finset ℕ} {u v p : ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q) (hp : p.Prime) (hp3 : 3 < p) :
    ¬ p*p ∣ 2^u*3^v*∏ q ∈ P,q := by
  intro hd
  have hpP := prime_pow_mem hP hp hp3 ((dvd_mul_right p p).trans hd)
  rw [← Finset.mul_prod_erase P (fun q => q) hpP,mul_left_comm] at hd
  have h := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
  have hP' : ∀ q ∈ P.erase p, q.Prime ∧ 3 < q := fun q hq => hP q (Finset.mem_of_mem_erase hq)
  exact (Finset.notMem_erase p P) (prime_pow_mem hP' hp hp3 h)

private theorem modpow_squares (p x s : ℕ) :
    x ^ (2 ^ s) % p = Nat.rec (x % p) (fun _ r => r*r%p) s := by
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ 2 s,pow_mul,pow_two,Nat.mul_mod,ih]

private theorem seed_dvd {p s : ℕ}
    (h : (1 % p + Nat.rec (3 % p) (fun _ r => r*r%p) s) % p = 0) :
    p ∣ 1+3^(2^s) := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,modpow_squares]
  exact h

theorem prime_3221225473 : Nat.Prime 3221225473 := by
  apply lucas_primality 3221225473 (5 : ZMod 3221225473)
  · reduce_mod_char
  · intro q hq hd
    rw [show (3221225473 : ℕ) - 1 = 2 ^ 30 * (3 ^ 1) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 3221225473) ^ ((3221225473 - 1) / 2) = (3221225472 : ZMod 3221225473) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 3221225473) ^ ((3221225473 - 1) / 3) = (1610563584 : ZMod 3221225473) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1132639 : Nat.Prime 1132639 := by
  apply lucas_primality 1132639 (3 : ZMod 1132639)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1132639 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (13 ^ 2 * (1117 ^ 1))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (3 : ZMod 1132639) ^ ((1132639 - 1) / 2) = (1132638 : ZMod 1132639) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (3 : ZMod 1132639) ^ ((1132639 - 1) / 3) = (13587 : ZMod 1132639) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (3 : ZMod 1132639) ^ ((1132639 - 1) / 13) = (280702 : ZMod 1132639) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · have hr : q = 1117 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1117)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (3 : ZMod 1132639) ^ ((1132639 - 1) / 1117) = (138001 : ZMod 1132639) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_20387503 : Nat.Prime 20387503 := by
  apply lucas_primality 20387503 (3 : ZMod 20387503)
  · reduce_mod_char
  · intro q hq hd
    rw [show (20387503 : ℕ) - 1 = 2 ^ 1 * (3 ^ 2 * (1132639 ^ 1)) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (3 : ZMod 20387503) ^ ((20387503 - 1) / 2) = (20387502 : ZMod 20387503) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (3 : ZMod 20387503) ^ ((20387503 - 1) / 3) = (17541722 : ZMod 20387503) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · have hr : q = 1132639 := (Nat.prime_dvd_prime_iff_eq hq prime_1132639).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (3 : ZMod 20387503) ^ ((20387503 - 1) / 1132639) = (57932 : ZMod 20387503) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_77309411329 : Nat.Prime 77309411329 := by
  apply lucas_primality 77309411329 (7 : ZMod 77309411329)
  · reduce_mod_char
  · intro q hq hd
    rw [show (77309411329 : ℕ) - 1 = 2 ^ 33 * (3 ^ 2) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (7 : ZMod 77309411329) ^ ((77309411329 - 1) / 2) = (77309411328 : ZMod 77309411329) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (7 : ZMod 77309411329) ^ ((77309411329 - 1) / 3) = (67259910245 : ZMod 77309411329) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1540949 : Nat.Prime 1540949 := by
  apply lucas_primality 1540949 (2 : ZMod 1540949)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1540949 : ℕ) - 1 = 2 ^ 2 * (17 ^ 2 * (31 ^ 1 * (43 ^ 1))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (2 : ZMod 1540949) ^ ((1540949 - 1) / 2) = (1540948 : ZMod 1540949) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (2 : ZMod 1540949) ^ ((1540949 - 1) / 17) = (1164206 : ZMod 1540949) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (2 : ZMod 1540949) ^ ((1540949 - 1) / 31) = (156798 : ZMod 1540949) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · have hr : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (2 : ZMod 1540949) ^ ((1540949 - 1) / 43) = (783189 : ZMod 1540949) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_4638564679681 : Nat.Prime 4638564679681 := by
  apply lucas_primality 4638564679681 (17 : ZMod 4638564679681)
  · reduce_mod_char
  · intro q hq hd
    rw [show (4638564679681 : ℕ) - 1 = 2 ^ 35 * (3 ^ 3 * (5 ^ 1)) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (17 : ZMod 4638564679681) ^ ((4638564679681 - 1) / 2) = (4638564679680 : ZMod 4638564679681) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (17 : ZMod 4638564679681) ^ ((4638564679681 - 1) / 3) = (961454612552 : ZMod 4638564679681) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · have hr : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (17 : ZMod 4638564679681) ^ ((4638564679681 - 1) / 5) = (3642462517396 : ZMod 4638564679681) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_250361 : Nat.Prime 250361 := by
  apply lucas_primality 250361 (6 : ZMod 250361)
  · reduce_mod_char
  · intro q hq hd
    rw [show (250361 : ℕ) - 1 = 2 ^ 3 * (5 ^ 1 * (11 ^ 1 * (569 ^ 1))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (6 : ZMod 250361) ^ ((250361 - 1) / 2) = (250360 : ZMod 250361) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (6 : ZMod 250361) ^ ((250361 - 1) / 5) = (108251 : ZMod 250361) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (6 : ZMod 250361) ^ ((250361 - 1) / 11) = (601 : ZMod 250361) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · have hr : q = 569 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 569)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (6 : ZMod 250361) ^ ((250361 - 1) / 569) = (151509 : ZMod 250361) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_500723 : Nat.Prime 500723 := by
  apply lucas_primality 500723 (2 : ZMod 500723)
  · reduce_mod_char
  · intro q hq hd
    rw [show (500723 : ℕ) - 1 = 2 ^ 1 * (250361 ^ 1) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (2 : ZMod 500723) ^ ((500723 - 1) / 2) = (500722 : ZMod 500723) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hr : q = 250361 := (Nat.prime_dvd_prime_iff_eq hq prime_250361).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (2 : ZMod 500723) ^ ((500723 - 1) / 250361) = (4 : ZMod 500723) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_206158430209 : Nat.Prime 206158430209 := by
  apply lucas_primality 206158430209 (22 : ZMod 206158430209)
  · reduce_mod_char
  · intro q hq hd
    rw [show (206158430209 : ℕ) - 1 = 2 ^ 36 * (3 ^ 1) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (22 : ZMod 206158430209) ^ ((206158430209 - 1) / 2) = (206158430208 : ZMod 206158430209) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (22 : ZMod 206158430209) ^ ((206158430209 - 1) / 3) = (103079608320 : ZMod 206158430209) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_25049627 : Nat.Prime 25049627 := by
  apply lucas_primality 25049627 (2 : ZMod 25049627)
  · reduce_mod_char
  · intro q hq hd
    rw [show (25049627 : ℕ) - 1 = 2 ^ 1 * (7 ^ 1 * (379 ^ 1 * (4721 ^ 1))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (2 : ZMod 25049627) ^ ((25049627 - 1) / 2) = (25049626 : ZMod 25049627) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (2 : ZMod 25049627) ^ ((25049627 - 1) / 7) = (15504002 : ZMod 25049627) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 379 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 379)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (2 : ZMod 25049627) ^ ((25049627 - 1) / 379) = (4515421 : ZMod 25049627) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · have hr : q = 4721 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 4721)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (2 : ZMod 25049627) ^ ((25049627 - 1) / 4721) = (25043612 : ZMod 25049627) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_50474455662593 : Nat.Prime 50474455662593 := by
  apply lucas_primality 50474455662593 (5 : ZMod 50474455662593)
  · reduce_mod_char
  · intro q hq hd
    rw [show (50474455662593 : ℕ) - 1 = 2 ^ 35 * (13 ^ 1 * (113 ^ 1)) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 50474455662593) ^ ((50474455662593 - 1) / 2) = (50474455662592 : ZMod 50474455662593) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (5 : ZMod 50474455662593) ^ ((50474455662593 - 1) / 13) = (50322658171359 : ZMod 50474455662593) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · have hr : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 113)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (5 : ZMod 50474455662593) ^ ((50474455662593 - 1) / 113) = (3037189018780 : ZMod 50474455662593) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_128189 : Nat.Prime 128189 := by
  apply lucas_primality 128189 (2 : ZMod 128189)
  · reduce_mod_char
  · intro q hq hd
    rw [show (128189 : ℕ) - 1 = 2 ^ 2 * (73 ^ 1 * (439 ^ 1)) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (2 : ZMod 128189) ^ ((128189 - 1) / 2) = (128188 : ZMod 128189) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 73 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (2 : ZMod 128189) ^ ((128189 - 1) / 73) = (116268 : ZMod 128189) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · have hr : q = 439 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 439)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (2 : ZMod 128189) ^ ((128189 - 1) / 439) = (108755 : ZMod 128189) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1025513 : Nat.Prime 1025513 := by
  apply lucas_primality 1025513 (3 : ZMod 1025513)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1025513 : ℕ) - 1 = 2 ^ 3 * (128189 ^ 1) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (3 : ZMod 1025513) ^ ((1025513 - 1) / 2) = (1025512 : ZMod 1025513) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hr : q = 128189 := (Nat.prime_dvd_prime_iff_eq hq prime_128189).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (3 : ZMod 1025513) ^ ((1025513 - 1) / 128189) = (6561 : ZMod 1025513) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_103837 : Nat.Prime 103837 := by
  apply lucas_primality 103837 (5 : ZMod 103837)
  · reduce_mod_char
  · intro q hq hd
    rw [show (103837 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (17 ^ 1 * (509 ^ 1))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 103837) ^ ((103837 - 1) / 2) = (103836 : ZMod 103837) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (5 : ZMod 103837) ^ ((103837 - 1) / 3) = (37124 : ZMod 103837) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (5 : ZMod 103837) ^ ((103837 - 1) / 17) = (41450 : ZMod 103837) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · have hr : q = 509 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 509)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (5 : ZMod 103837) ^ ((103837 - 1) / 509) = (15126 : ZMod 103837) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_911220261519361 : Nat.Prime 911220261519361 := by
  apply lucas_primality 911220261519361 (22 : ZMod 911220261519361)
  · reduce_mod_char
  · intro q hq hd
    rw [show (911220261519361 : ℕ) - 1 = 2 ^ 38 * (3 ^ 1 * (5 ^ 1 * (13 ^ 1 * (17 ^ 1)))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (22 : ZMod 911220261519361) ^ ((911220261519361 - 1) / 2) = (911220261519360 : ZMod 911220261519361) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (22 : ZMod 911220261519361) ^ ((911220261519361 - 1) / 3) = (457014694190538 : ZMod 911220261519361) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (22 : ZMod 911220261519361) ^ ((911220261519361 - 1) / 5) = (104408787743536 : ZMod 911220261519361) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · 
          rcases hq.dvd_mul.mp hd with hd | hd
          · have hr : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            have hv : (22 : ZMod 911220261519361) ^ ((911220261519361 - 1) / 13) = (200809501113593 : ZMod 911220261519361) := by reduce_mod_char
            rw [hv]
            exact zmod_ne_one (by norm_num) (by norm_num)
          · have hr : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            have hv : (22 : ZMod 911220261519361) ^ ((911220261519361 - 1) / 17) = (501615249024660 : ZMod 911220261519361) := by reduce_mod_char
            rw [hv]
            exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_23486268919 : Nat.Prime 23486268919 := by
  apply lucas_primality 23486268919 (3 : ZMod 23486268919)
  · reduce_mod_char
  · intro q hq hd
    rw [show (23486268919 : ℕ) - 1 = 2 ^ 1 * (3 ^ 1 * (7 ^ 1 * (29 ^ 2 * (31 ^ 1 * (89 ^ 1 * (241 ^ 1)))))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 2) = (23486268918 : ZMod 23486268919) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 3) = (23117431881 : ZMod 23486268919) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 7) = (11381075415 : ZMod 23486268919) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · 
          rcases hq.dvd_mul.mp hd with hd | hd
          · have hr : q = 29 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 29) = (2146310676 : ZMod 23486268919) := by reduce_mod_char
            rw [hv]
            exact zmod_ne_one (by norm_num) (by norm_num)
          · 
            rcases hq.dvd_mul.mp hd with hd | hd
            · have hr : q = 31 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hd)
              subst q
              have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 31) = (1040371910 : ZMod 23486268919) := by reduce_mod_char
              rw [hv]
              exact zmod_ne_one (by norm_num) (by norm_num)
            · 
              rcases hq.dvd_mul.mp hd with hd | hd
              · have hr : q = 89 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)).mp (hq.dvd_of_dvd_pow hd)
                subst q
                have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 89) = (22769396602 : ZMod 23486268919) := by reduce_mod_char
                rw [hv]
                exact zmod_ne_one (by norm_num) (by norm_num)
              · have hr : q = 241 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hd)
                subst q
                have hv : (3 : ZMod 23486268919) ^ ((23486268919 - 1) / 241) = (3164500757 : ZMod 23486268919) := by reduce_mod_char
                rw [hv]
                exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_6597069766657 : Nat.Prime 6597069766657 := by
  apply lucas_primality 6597069766657 (5 : ZMod 6597069766657)
  · reduce_mod_char
  · intro q hq hd
    rw [show (6597069766657 : ℕ) - 1 = 2 ^ 41 * (3 ^ 1) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 6597069766657) ^ ((6597069766657 - 1) / 2) = (6597069766656 : ZMod 6597069766657) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 6597069766657) ^ ((6597069766657 - 1) / 3) = (2000779854491 : ZMod 6597069766657) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_46004029 : Nat.Prime 46004029 := by
  apply lucas_primality 46004029 (2 : ZMod 46004029)
  · reduce_mod_char
  · intro q hq hd
    rw [show (46004029 : ℕ) - 1 = 2 ^ 2 * (3 ^ 1 * (7 ^ 1 * (257 ^ 1 * (2131 ^ 1)))) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (2 : ZMod 46004029) ^ ((46004029 - 1) / 2) = (46004028 : ZMod 46004029) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (2 : ZMod 46004029) ^ ((46004029 - 1) / 3) = (21429150 : ZMod 46004029) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · 
        rcases hq.dvd_mul.mp hd with hd | hd
        · have hr : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
          subst q
          have hv : (2 : ZMod 46004029) ^ ((46004029 - 1) / 7) = (38603669 : ZMod 46004029) := by reduce_mod_char
          rw [hv]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · 
          rcases hq.dvd_mul.mp hd with hd | hd
          · have hr : q = 257 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            have hv : (2 : ZMod 46004029) ^ ((46004029 - 1) / 257) = (41150647 : ZMod 46004029) := by reduce_mod_char
            rw [hv]
            exact zmod_ne_one (by norm_num) (by norm_num)
          · have hr : q = 2131 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hd)
            subst q
            have hv : (2 : ZMod 46004029) ^ ((46004029 - 1) / 2131) = (25114345 : ZMod 46004029) := by reduce_mod_char
            rw [hv]
            exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_46179488366593 : Nat.Prime 46179488366593 := by
  apply lucas_primality 46179488366593 (11 : ZMod 46179488366593)
  · reduce_mod_char
  · intro q hq hd
    rw [show (46179488366593 : ℕ) - 1 = 2 ^ 41 * (3 ^ 1 * (7 ^ 1)) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (11 : ZMod 46179488366593) ^ ((46179488366593 - 1) / 2) = (46179488366592 : ZMod 46179488366593) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (11 : ZMod 46179488366593) ^ ((46179488366593 - 1) / 3) = (14020222384135 : ZMod 46179488366593) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · have hr : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (11 : ZMod 46179488366593) ^ ((46179488366593 - 1) / 7) = (31432408609832 : ZMod 46179488366593) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_1012463 : Nat.Prime 1012463 := by
  apply lucas_primality 1012463 (5 : ZMod 1012463)
  · reduce_mod_char
  · intro q hq hd
    rw [show (1012463 : ℕ) - 1 = 2 ^ 1 * (11 ^ 1 * (46021 ^ 1)) by norm_num] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hr : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hd)
      subst q
      have hv : (5 : ZMod 1012463) ^ ((1012463 - 1) / 2) = (1012462 : ZMod 1012463) := by reduce_mod_char
      rw [hv]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · 
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hr : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (5 : ZMod 1012463) ^ ((1012463 - 1) / 11) = (946783 : ZMod 1012463) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)
      · have hr : q = 46021 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 46021)).mp (hq.dvd_of_dvd_pow hd)
        subst q
        have hv : (5 : ZMod 1012463) ^ ((1012463 - 1) / 46021) = (863812 : ZMod 1012463) := by reduce_mod_char
        rw [hv]
        exact zmod_ne_one (by norm_num) (by norm_num)

/-- The listed dyadic scales cannot satisfy even the relaxed divisibility balance. -/
theorem excluded_scales {s u v : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (E : (1+3^(2^s)) * ∏ q ∈ P,(q+1) ∣ 2^u*3^v*∏ q ∈ P,q) :
    s ∉ ({26,29,31,32,34,36,38,39} : Finset ℕ) := by
  classical
  have root {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : p ∣ 1+3^(2^s)) : p ∈ P :=
    prime_pow_mem hP hp hp3 ((hd.mul_right _).trans E)
  have child {p q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hp : p ∈ P) (hd : q ∣ p+1) : q ∈ P :=
    prime_pow_mem hP hq hq3 (((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hp)).mul_left _).trans E)
  have repeatFactor {x q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hx : x ∈ P) (hd : q*q ∣ x+1) : False :=
    no_square hP hq hq3 (((hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) hx)).mul_left _).trans E)
  have collision {x y q : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hx : x ∈ P) (hy : y ∈ P)
      (hne : x ≠ y) (hdx : q ∣ x+1) (hdy : q ∣ y+1) : False := by
    have hsub : ({x,y} : Finset ℕ) ⊆ P := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) hsub
    rw [Finset.prod_pair hne] at hd
    exact no_square hP hq hq3 ((((mul_dvd_mul hdx hdy).trans hd).mul_left _).trans E)
  intro hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h3221225473 : 3221225473 ∈ P := root prime_3221225473 (by norm_num) (seed_dvd (p := 3221225473) (s := 26) (by decide))
    have h20387503 : 20387503 ∈ P := child prime_20387503 (by norm_num) h3221225473 (by decide)
    have h29633 : 29633 ∈ P := child (by norm_num) (by norm_num) h20387503 (by decide)
    have h449 : 449 ∈ P := child (by norm_num) (by norm_num) h29633 (by decide)
    exact repeatFactor (q := 5) (by norm_num) (by norm_num) h449 (by decide)
  · have h77309411329 : 77309411329 ∈ P := root prime_77309411329 (by norm_num) (seed_dvd (p := 77309411329) (s := 29) (by decide))
    have h1540949 : 1540949 ∈ P := child prime_1540949 (by norm_num) h77309411329 (by decide)
    exact repeatFactor (q := 5) (by norm_num) (by norm_num) h1540949 (by decide)
  · have h4638564679681 : 4638564679681 ∈ P := root prime_4638564679681 (by norm_num) (seed_dvd (p := 4638564679681) (s := 31) (by decide))
    have h500723 : 500723 ∈ P := child prime_500723 (by norm_num) h4638564679681 (by decide)
    have h1987 : 1987 ∈ P := child (by norm_num) (by norm_num) h500723 (by decide)
    exact collision (q := 7) (by norm_num) (by norm_num) h1987 h500723 (by decide) (by decide) (by decide)
  · have h206158430209 : 206158430209 ∈ P := root prime_206158430209 (by norm_num) (seed_dvd (p := 206158430209) (s := 32) (by decide))
    have h25049627 : 25049627 ∈ P := child prime_25049627 (by norm_num) h206158430209 (by decide)
    have h1693 : 1693 ∈ P := child (by norm_num) (by norm_num) h25049627 (by decide)
    exact repeatFactor (q := 11) (by norm_num) (by norm_num) h1693 (by decide)
  · have h50474455662593 : 50474455662593 ∈ P := root prime_50474455662593 (by norm_num) (seed_dvd (p := 50474455662593) (s := 34) (by decide))
    have h1025513 : 1025513 ∈ P := child prime_1025513 (by norm_num) h50474455662593 (by decide)
    have h103837 : 103837 ∈ P := child prime_103837 (by norm_num) h50474455662593 (by decide)
    have h7417 : 7417 ∈ P := child (by norm_num) (by norm_num) h103837 (by decide)
    have h3709 : 3709 ∈ P := child (by norm_num) (by norm_num) h7417 (by decide)
    exact collision (q := 7) (by norm_num) (by norm_num) h1025513 h3709 (by decide) (by decide) (by decide)
  · have h911220261519361 : 911220261519361 ∈ P := root prime_911220261519361 (by norm_num) (seed_dvd (p := 911220261519361) (s := 36) (by decide))
    have h23486268919 : 23486268919 ∈ P := child prime_23486268919 (by norm_num) h911220261519361 (by decide)
    have h7457 : 7457 ∈ P := child (by norm_num) (by norm_num) h23486268919 (by decide)
    have h113 : 113 ∈ P := child (by norm_num) (by norm_num) h7457 (by decide)
    have h1109 : 1109 ∈ P := child (by norm_num) (by norm_num) h23486268919 (by decide)
    have h37 : 37 ∈ P := child (by norm_num) (by norm_num) h1109 (by decide)
    exact collision (q := 19) (by norm_num) (by norm_num) h113 h37 (by decide) (by decide) (by decide)
  · have h6597069766657 : 6597069766657 ∈ P := root prime_6597069766657 (by norm_num) (seed_dvd (p := 6597069766657) (s := 38) (by decide))
    have h46004029 : 46004029 ∈ P := child prime_46004029 (by norm_num) h6597069766657 (by decide)
    have h3719 : 3719 ∈ P := child (by norm_num) (by norm_num) h46004029 (by decide)
    have h1237 : 1237 ∈ P := child (by norm_num) (by norm_num) h46004029 (by decide)
    have h619 : 619 ∈ P := child (by norm_num) (by norm_num) h1237 (by decide)
    exact collision (q := 31) (by norm_num) (by norm_num) h3719 h619 (by decide) (by decide) (by decide)
  · have h46179488366593 : 46179488366593 ∈ P := root prime_46179488366593 (by norm_num) (seed_dvd (p := 46179488366593) (s := 39) (by decide))
    have h1012463 : 1012463 ∈ P := child prime_1012463 (by norm_num) h46179488366593 (by decide)
    have h89 : 89 ∈ P := child (by norm_num) (by norm_num) h1012463 (by decide)
    have h79 : 79 ∈ P := child (by norm_num) (by norm_num) h1012463 (by decide)
    exact collision (q := 5) (by norm_num) (by norm_num) h89 h79 (by decide) (by decide) (by decide)

end LTS1052Dyadic

-- The original reduction supplied the prime-chain method. The eight new scales
-- are excluded here using explicit Lucas primality and modular-squaring certificates.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1

open LTS1052Dyadic
open scoped BigOperators

def H1 : Prop := ∀ s : ℕ, s ∈ ({12,13,14,16,17,18,20,22,23,24,25,27,28,30,33,35,37} : Finset ℕ) →
  ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2^a+1)*(1+3^(2^s))*∏ p ∈ P,(p+1) ∣ 2^(a+1)*3^v*∏ p ∈ P,p → a ≤ A

def H2 : Prop := ∀ s : ℕ, 40 ≤ s →
  ∃ A : ℕ, ∀ (a v : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (2^a+1)*(1+3^(2^s))*∏ p ∈ P,(p+1) ∣ 2^(a+1)*3^v*∏ p ∈ P,p → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro hsmall hlarge s
  by_cases hs : s < 40
  · by_cases hm : s ∈ ({12,13,14,16,17,18,20,22,23,24,25,27,28,30,33,35,37} : Finset ℕ)
    · obtain ⟨A,hA⟩ := hsmall s hm
      exact ⟨A,fun a v P _ _ hP E => hA a v P hP E⟩
    · refine ⟨0,fun a v P hlo hskip hP E => ?_⟩
      have hD : (1+3^(2^s))*∏ p ∈ P,(p+1) ∣ 2^(a+1)*3^v*∏ p ∈ P,p := by
        apply dvd_trans _ E
        rw [mul_assoc]
        exact dvd_mul_left _ _
      have hx := excluded_scales hP hD
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm hskip hx
      omega
  · obtain ⟨A,hA⟩ := hlarge s (by omega)
    exact ⟨A,fun a v P _ _ hP E => hA a v P hP E⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
