import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2

/-!
# Splitting the 5, 17 case by the 2-adic valuation of the exponent of 2

Write `a = padicValNat 2 n`. The balance equation is
`(2^a + 1)(1 + 3^764) ∏ (p + 1) = 2^(a+1) 3^764 ∏ p`, taken over the simple odd primes `p`.
Two prime sources are fixed, independently of `a`.

* `41 ∣ 1 + 3^764`, so `41` is a simple prime and the only source of `41`. Since `7 ∣ 41 + 1`, the
  prime `7` is simple, and `41` is its only source. Hence no simple prime other than `41` is
  `≡ 6 (mod 7)`, and no simple prime is `≡ 40 (mod 41)`.
* In this case `11 ∤ n`, so `11 ∤ 2^a + 1` and no simple prime is `≡ 10 (mod 11)`.

Each odd prime factor of `2^a + 1` is simple. So whenever `a ≡ d (mod 2d)`, i.e. `2^d + 1 ∣ 2^a + 1`,
a single bad prime factor of `2^d + 1` excludes that `d`. This rules out
`d = 5, 6, 7, 16, 17, 41, 107, 113, 129, 137` and `d = 128`. The witnesses are
`11, 13, 43, 65537, 43691, 83, 643, 48817, 1033, 15619`, together with the prime factor
`5704689200685129054721 ≡ 6 (mod 7)` of the Fermat number `2^128 + 1`.

Chains give further exclusions. Odd prime factors other than `3` of `p + 1` are simple whenever `p`
is simple, so a prime factor of `2^d + 1` whose chain reaches a bad prime also excludes `d`:
* `d = 8`: `257 → 43`, and `43 ≡ 10 (mod 11)`;
* `d = 2^8`: `1238926361552897 → 206487726925483 → 11621 → 13`, and `13 ≡ 6 (mod 7)`;
* `d = 2^9`: `2424833 → 1259 ≡ 6 (mod 7)`; `d = 2^10`: `6487031809 ≡ 6 (mod 7)`;
* `d = 2^11`: `319489 → 43`; `d = 2^12`: `26017793 ≡ 10 (mod 11)`;
* `d = 2^13`: `3603109844542291969 → 503 ≡ 6 (mod 7)`.
These are known prime factors of the Fermat numbers `F_8, …, F_13`, certified with Lucas
certificates (`c2prime_*`).

With `d = 32` and `d = 64` from the existing sieve, `v₂(a) ∈ {3, 4, …, 13}` is impossible.
The step therefore splits into:
* `H1`: `v₂(a) ≤ 2`, keeping the existing sieve and adding the nine new exclusions with `v₂(d) ≤ 3`
  (`d = 5, 6, 7, 17, 41, 107, 113, 129, 137`);
* `H2`: `2^14 ∣ a`.

The primality certificates for `5704689200685129054721` and its helpers are copied from
@adammcarter's merged reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1`, renamed with
an `f7` prefix to avoid name clashes.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2
-- Credit: @PearlPeatovsky

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem f7prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]
    reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem f7prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]
    reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq f7prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem f7prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]
    reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq f7prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)


theorem c2prime_3853149761 : Nat.Prime 3853149761 := by
  refine lucas_primality 3853149761 (6 : ZMod 3853149761) ?_ (fun q hq hd => ?_)
  · rw [show 3853149761 - 1 = 3853149760 from by norm_num]
    reduce_mod_char
  · have e : 3853149761 - 1 = [2 ^ 6, 5 ^ 1, 719 ^ 1, 16747 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 2 = 1926574880 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 1926574880 = ((3853149760 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  refine lucas_primality 1238926361552897 (3 : ZMod 1238926361552897) ?_ (fun q hq hd => ?_)
  · rw [show 1238926361552897 - 1 = 1238926361552896 from by norm_num]
    reduce_mod_char
  · have e : 1238926361552897 - 1 = [2 ^ 11, 157 ^ 1, 3853149761 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 2 = 619463180776448 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 619463180776448 = ((1238926361552896 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq c2prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_611065913 : Nat.Prime 611065913 := by
  refine lucas_primality 611065913 (3 : ZMod 611065913) ?_ (fun q hq hd => ?_)
  · rw [show 611065913 - 1 = 611065912 from by norm_num]
    reduce_mod_char
  · have e : 611065913 - 1 = [2 ^ 3, 1013 ^ 1, 75403 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 2 = 305532956 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 305532956 = ((611065912 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 1013 = 603224 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 603224 = ((340408484 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (611065913 - 1) / 75403 = 8104 from by norm_num]
      have h2 : (3 : ZMod 611065913) ^ 8104 = ((306963438 : ℕ) : ZMod 611065913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_206487726925483 : Nat.Prime 206487726925483 := by
  refine lucas_primality 206487726925483 (2 : ZMod 206487726925483) ?_ (fun q hq hd => ?_)
  · rw [show 206487726925483 - 1 = 206487726925482 from by norm_num]
    reduce_mod_char
  · have e : 206487726925483 - 1 = [2 ^ 1, 3 ^ 2, 18773 ^ 1, 611065913 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 2 = 103243863462741 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 103243863462741 = ((206487726925482 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 3 = 68829242308494 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 68829242308494 = ((2152959480421 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 18773 = 10999186434 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 10999186434 = ((204828111120102 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq c2prime_611065913).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (206487726925483 - 1) / 611065913 = 337914 from by norm_num]
      have h2 : (2 : ZMod 206487726925483) ^ 337914 = ((51630314293860 : ℕ) : ZMod 206487726925483) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_2424833 : Nat.Prime 2424833 := by
  refine lucas_primality 2424833 (3 : ZMod 2424833) ?_ (fun q hq hd => ?_)
  · rw [show 2424833 - 1 = 2424832 from by norm_num]
    reduce_mod_char
  · have e : 2424833 - 1 = [2 ^ 16, 37 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2424833 - 1) / 2 = 1212416 from by norm_num]
      have h2 : (3 : ZMod 2424833) ^ 1212416 = ((2424832 : ℕ) : ZMod 2424833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2424833 - 1) / 37 = 65536 from by norm_num]
      have h2 : (3 : ZMod 2424833) ^ 65536 = ((2139377 : ℕ) : ZMod 2424833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_6487031809 : Nat.Prime 6487031809 := by
  refine lucas_primality 6487031809 (7 : ZMod 6487031809) ?_ (fun q hq hd => ?_)
  · rw [show 6487031809 - 1 = 6487031808 from by norm_num]
    reduce_mod_char
  · have e : 6487031809 - 1 = [2 ^ 14, 3 ^ 2, 29 ^ 1, 37 ^ 1, 41 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 2 = 3243515904 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 3243515904 = ((6487031808 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 3 = 2162343936 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 2162343936 = ((370700344 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 29 = 223690752 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 223690752 = ((1706837087 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 37 = 175325184 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 175325184 = ((2803872759 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (6487031809 - 1) / 41 = 158220288 from by norm_num]
      have h2 : (7 : ZMod 6487031809) ^ 158220288 = ((2843121849 : ℕ) : ZMod 6487031809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_26017793 : Nat.Prime 26017793 := by
  refine lucas_primality 26017793 (3 : ZMod 26017793) ?_ (fun q hq hd => ?_)
  · rw [show 26017793 - 1 = 26017792 from by norm_num]
    reduce_mod_char
  · have e : 26017793 - 1 = [2 ^ 16, 397 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26017793 - 1) / 2 = 13008896 from by norm_num]
      have h2 : (3 : ZMod 26017793) ^ 13008896 = ((26017792 : ℕ) : ZMod 26017793) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (26017793 - 1) / 397 = 65536 from by norm_num]
      have h2 : (3 : ZMod 26017793) ^ 65536 = ((6782830 : ℕ) : ZMod 26017793) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_525050549 : Nat.Prime 525050549 := by
  refine lucas_primality 525050549 (3 : ZMod 525050549) ?_ (fun q hq hd => ?_)
  · rw [show 525050549 - 1 = 525050548 from by norm_num]
    reduce_mod_char
  · have e : 525050549 - 1 = [2 ^ 2, 11 ^ 1, 2687 ^ 1, 4441 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (525050549 - 1) / 2 = 262525274 from by norm_num]
      have h2 : (3 : ZMod 525050549) ^ 262525274 = ((525050548 : ℕ) : ZMod 525050549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (525050549 - 1) / 11 = 47731868 from by norm_num]
      have h2 : (3 : ZMod 525050549) ^ 47731868 = ((402173719 : ℕ) : ZMod 525050549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (525050549 - 1) / 2687 = 195404 from by norm_num]
      have h2 : (3 : ZMod 525050549) ^ 195404 = ((497150449 : ℕ) : ZMod 525050549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (525050549 - 1) / 4441 = 118228 from by norm_num]
      have h2 : (3 : ZMod 525050549) ^ 118228 = ((476293558 : ℕ) : ZMod 525050549) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem c2prime_3603109844542291969 : Nat.Prime 3603109844542291969 := by
  refine lucas_primality 3603109844542291969 (11 : ZMod 3603109844542291969) ?_ (fun q hq hd => ?_)
  · rw [show 3603109844542291969 - 1 = 3603109844542291968 from by norm_num]
    reduce_mod_char
  · have e : 3603109844542291969 - 1 = [2 ^ 19, 3 ^ 1, 4363 ^ 1, 525050549 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3603109844542291969 - 1) / 2 = 1801554922271145984 from by norm_num]
      have h2 : (11 : ZMod 3603109844542291969) ^ 1801554922271145984 = ((3603109844542291968 : ℕ) : ZMod 3603109844542291969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3603109844542291969 - 1) / 3 = 1201036614847430656 from by norm_num]
      have h2 : (11 : ZMod 3603109844542291969) ^ 1201036614847430656 = ((2973996722402299057 : ℕ) : ZMod 3603109844542291969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3603109844542291969 - 1) / 4363 = 825833106702336 from by norm_num]
      have h2 : (11 : ZMod 3603109844542291969) ^ 825833106702336 = ((3238387652942283588 : ℕ) : ZMod 3603109844542291969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq c2prime_525050549).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3603109844542291969 - 1) / 525050549 = 6862405632 from by norm_num]
      have h2 : (11 : ZMod 3603109844542291969) ^ 6862405632 = ((3321578643885299803 : ℕ) : ZMod 3603109844542291969) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `b^d + 1 ∣ b^m + 1` when `m` is an odd multiple of `d`. -/
theorem pow_dvd_of_odd_mul' {b d m : ℕ} (h : m % (2 * d) = d) : b ^ d + 1 ∣ b ^ m + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = d * (2 * t + 1) := ⟨m / (2 * d), by
    have := Nat.div_add_mod m (2 * d)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rwa [one_pow, ← pow_mul] at hd

theorem forty_one_dvd : 41 ∣ 1 + 3 ^ 764 := by
  rw [add_comm]
  exact (show 41 ∣ 3 ^ 4 + 1 by norm_num).trans (pow_dvd_of_odd_mul' (by norm_num))

/-- A bad prime factor of `2^m + 1` contradicts the balance equation when `11` is not simple. -/
theorem bad_factor {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p)
    (h11 : 11 ∉ P) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hdvd : q ∣ 2 ^ m + 1)
    (hbad : q = 11 ∨ q % 11 = 10 ∨ (q % 7 = 6 ∧ q ≠ 41) ∨ q % 41 = 40) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 764 → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1, S2, S3, -, -, -, S7, S8⟩ := facts hP hK E
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hqP : q ∈ P := S2 q hq hq2 (hnz hq3) hdvd
  have h41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num))
    forty_one_dvd
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 h41 (by norm_num)
  rcases hbad with rfl | h | ⟨h, hne⟩ | h
  · exact h11 hqP
  · exact h11 (S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP (by omega))
  · exact hne (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 h41 q hqP (by norm_num)
      (by omega)).symm
  · exact S8 41 (by norm_num) (by norm_num) (hnz (by norm_num)) forty_one_dvd q hqP (by omega)

theorem kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p)
    (h11 : 11 ∉ P) {q d : ℕ} (hq : q.Prime) (hqd : q ∣ 2 ^ d + 1)
    (hbad : q ≠ 2 ∧ q ≠ 3 ∧ (q = 11 ∨ q % 11 = 10 ∨ (q % 7 = 6 ∧ q ≠ 41) ∨ q % 41 = 40))
    (hm : m % (2 * d) = d) : False :=
  bad_factor hP E h11 hq hbad.1 hbad.2.1 (hqd.trans (pow_dvd_of_odd_mul' hm)) hbad.2.2

/-- The balance equation of `n` with the set of simple odd primes, and `11` not among them. -/
theorem balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (h11 : ¬ 11 ∣ n) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 11 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 764 * ∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3sq := (hiff 3).mpr rfl
  have he2 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h3sq.2.2
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  refine ⟨_, hP, fun h11P => h11 ?_, E⟩
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h11P).1)

/-- The new exclusions `a ≢ d (mod 2d)`. -/
theorem newSieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (h11n : ¬ 11 ∣ n) :
    ∀ d ∈ ({5, 6, 7, 16, 17, 41, 107, 113, 128, 129, 137} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
  obtain ⟨P, hP, h11, E⟩ := balance h hiff he h11n
  intro d hd hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill hP E h11 (q := 11) (d := 5) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 13) (d := 6) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 43) (d := 7) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 65537) (d := 16) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 43691) (d := 17) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 83) (d := 41) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 643) (d := 107) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 48817) (d := 113) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 5704689200685129054721) (d := 128) f7prime_5704689200685129054721
      (Nat.dvd_of_mod_eq_zero (by norm_num)) (by norm_num) hm
  · exact kill hP E h11 (q := 1033) (d := 129) (by norm_num) (by norm_num) (by norm_num) hm
  · exact kill hP E h11 (q := 15619) (d := 137) (by norm_num) (by norm_num) (by norm_num) hm

/-- Two membership consequences of the balance equation: odd prime factors (other than `3`) of
`p + 1` for a simple `p`, and of `2^d + 1` when `m ≡ d (mod 2d)`, are simple. -/
theorem chain_tools {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p) :
    (∀ r q : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → q ∈ P → r ∣ q + 1 → r ∈ P) ∧
    (∀ q d : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ 2 ^ d + 1 → m % (2 * d) = d → q ∈ P) := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 764 → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1, S2, -, -, -, -, -, -⟩ := facts hP hK E
  exact ⟨fun r q hr hr2 hr3 hq hd => S1 r hr hr2 (fun h => hr3 (Finset.mem_singleton.mp h)) q hq hd,
    fun q d hq hq2 hq3 hd hm => S2 q hq hq2 (fun h => hq3 (Finset.mem_singleton.mp h))
      (hd.trans (pow_dvd_of_odd_mul' hm))⟩

/-- A simple prime satisfying one of the bad congruences contradicts the balance equation. -/
theorem bad_mem {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p)
    (h11 : 11 ∉ P) {q : ℕ} (hqP : q ∈ P)
    (hbad : q = 11 ∨ q % 11 = 10 ∨ (q % 7 = 6 ∧ q ≠ 41) ∨ q % 41 = 40) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 764 → c ∈ ({3} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1, -, S3, -, -, -, S7, S8⟩ := facts hP hK E
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num))
    forty_one_dvd
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 h41 (by norm_num)
  rcases hbad with rfl | h | ⟨h, hne⟩ | h
  · exact h11 hqP
  · exact h11 (S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) q hqP (by omega))
  · exact hne (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 h41 q hqP (by norm_num)
      (by omega)).symm
  · exact S8 41 (by norm_num) (by norm_num) (hnz (by norm_num)) forty_one_dvd q hqP (by omega)

/-- Divisibility of `2^e + 1` read off from a computation in `ZMod q`. -/
theorem dvd_of_zmod {q e : ℕ} (h : (2 : ZMod q) ^ e + 1 = 0) : q ∣ 2 ^ e + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h

/-- Six doublings of the `2`-adic divisibility of `a`. -/
theorem lift14 {a : ℕ} (h : 256 ∣ a) (c1 : a % (2 * 256) ≠ 256) (c2 : a % (2 * 512) ≠ 512)
    (c3 : a % (2 * 1024) ≠ 1024) (c4 : a % (2 * 2048) ≠ 2048) (c5 : a % (2 * 4096) ≠ 4096)
    (c6 : a % (2 * 8192) ≠ 8192) : 16384 ∣ a := by
  have h1 : 512 ∣ a := by omega
  have h2 : 1024 ∣ a := by omega
  have h3 : 2048 ∣ a := by omega
  have h4 : 4096 ∣ a := by omega
  have h5 : 8192 ∣ a := by omega
  omega

/-- Chain exclusions `a ≢ d (mod 2d)` for `d = 8` and `d = 2^8, …, 2^13`: a prime factor of
`2^d + 1` is simple, and following `p ↦` (a prime factor of `p + 1`) reaches a bad prime. -/
theorem chainSieve {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 764)
    (h11n : ¬ 11 ∣ n) :
    ∀ d ∈ ({8, 256, 512, 1024, 2048, 4096, 8192} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
  obtain ⟨P, hP, h11, E⟩ := balance h hiff he h11n
  obtain ⟨T1, T2⟩ := chain_tools hP E
  intro d hd hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 257 ∣ 2^8 + 1, 43 ∣ 258, 43 ≡ 10 (mod 11)
    have a := T2 257 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm
    have b := T1 43 _ (by norm_num) (by norm_num) (by norm_num) a (by norm_num)
    exact bad_mem hP E h11 b (by norm_num)
  · -- 1238926361552897 ∣ F8, then 206487726925483, 11621, 13 ≡ 6 (mod 7)
    have a := T2 1238926361552897 256 c2prime_1238926361552897 (by norm_num) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by norm_num)) hm
    have b := T1 206487726925483 _ c2prime_206487726925483 (by norm_num) (by norm_num) a
      (by norm_num)
    have c := T1 11621 _ (by norm_num) (by norm_num) (by norm_num) b (by norm_num)
    have e := T1 13 _ (by norm_num) (by norm_num) (by norm_num) c (by norm_num)
    exact bad_mem hP E h11 e (by norm_num)
  · -- 2424833 ∣ F9, then 1259 ≡ 6 (mod 7)
    have a := T2 2424833 512 c2prime_2424833 (by norm_num) (by norm_num)
      (dvd_of_zmod (by reduce_mod_char)) hm
    have b := T1 1259 _ (by norm_num) (by norm_num) (by norm_num) a (by norm_num)
    exact bad_mem hP E h11 b (by norm_num)
  · -- 6487031809 ∣ F10 and 6487031809 ≡ 6 (mod 7)
    have a := T2 6487031809 1024 c2prime_6487031809 (by norm_num) (by norm_num)
      (dvd_of_zmod (by reduce_mod_char)) hm
    exact bad_mem hP E h11 a (by norm_num)
  · -- 319489 ∣ F11, then 43 ≡ 10 (mod 11)
    have a := T2 319489 2048 (by norm_num) (by norm_num) (by norm_num)
      (dvd_of_zmod (by reduce_mod_char)) hm
    have b := T1 43 _ (by norm_num) (by norm_num) (by norm_num) a (by norm_num)
    exact bad_mem hP E h11 b (by norm_num)
  · -- 26017793 ∣ F12 and 26017793 ≡ 10 (mod 11)
    have a := T2 26017793 4096 c2prime_26017793 (by norm_num) (by norm_num)
      (dvd_of_zmod (by reduce_mod_char)) hm
    exact bad_mem hP E h11 a (by norm_num)
  · -- 3603109844542291969 ∣ F13, then 503 ≡ 6 (mod 7)
    have a := T2 3603109844542291969 8192 c2prime_3603109844542291969 (by norm_num) (by norm_num)
      (dvd_of_zmod (by reduce_mod_char)) hm
    have b := T1 503 _ (by norm_num) (by norm_num) (by norm_num) a (by norm_num)
    exact bad_mem hP E h11 b (by norm_num)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46,
        48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85,
        86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134,
        141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 6, 7, 17, 41, 107, 113, 129, 137} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → ¬ 11 ∣ n → 17 ∣ n → padicValNat 2 n % 8 ≠ 0 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    5 ∣ n → ¬ 11 ∣ n → 17 ∣ n → 16384 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hs he sieve h5 h11 h17
  have ext := newSieve h hs he h11
  have ch := chainSieve h hs he h11
  by_cases h16 : padicValNat 2 n % 16 = 0
  · have a1 := ext 16 (by simp)
    have a2 := sieve 32 (by simp)
    have a3 := sieve 64 (by simp)
    have a4 := ext 128 (by simp)
    have h256 : 256 ∣ padicValNat 2 n := by omega
    have h2p : 16384 ∣ padicValNat 2 n := lift14 h256 (ch 256 (by simp)) (ch 512 (by simp))
      (ch 1024 (by simp)) (ch 2048 (by simp)) (ch 4096 (by simp)) (ch 8192 (by simp))
    exact (hB n h hs he h5 h11 h17 h2p).trans (le_max_right A B)
  · have c0 := ch 8 (by simp)
    have h8 : padicValNat 2 n % 8 ≠ 0 := by omega
    have new : ∀ d ∈ ({5, 6, 7, 17, 41, 107, 113, 129, 137} : Finset ℕ),
        padicValNat 2 n % (2 * d) ≠ d := fun d hd => ext d (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      omega)
    exact (hA n h hs he sieve new h5 h11 h17 h8).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1
