import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1

Step H3 of the parent reduction is the thick 607 branch with `128 ∣ a`, `a = padicValNat 2 n`. It is split by
`a % 1024` into four strictly stronger cases, each with new forced facts about a prime factor of the Fermat
number `F_s` (`s` the 2-adic valuation of `a`), which divides `2 ^ a + 1` and hence `n`.

Write `e z = n.factorization z`. For a prime `z ∣ n` the unitary factor `z ^ e z + 1` divides `2 * n`, and if
`e z % (2 * d) = d` then `z ^ d + 1 ∣ z ^ e z + 1`, so an odd prime `c ∣ z ^ d + 1` divides `n`. In this branch the
primes of `n` below 2100 are 2, 3, 5, 7, 19, 31, 223, 607; moreover 3, 5, 7 already have the sources 5, 19, 223
(6 = 2 * 3, 20 = 4 * 5, 224 = 32 * 7), so a second source would put 3, 5 or 7 in the kernel.

Proved here, with no extra hypothesis:
* every repeated odd prime of `n` is at least 2626;
* `H1`, `a % 256 = 128`, `F_7 = q1 * q2` with `q1 = 59649589127497217`, `q2 = 5704689200685129054721`:
  `16 ∣ e q1`, `q1 ^ 16 ∣ n`, `e q1 % 128 ≠ 64`, `e q1 % 256 ≠ 128`
  (733 ∣ q1 + 1, 17 ∣ q1 ^ 2 + 1, 97 ∣ q1 ^ 4 + 1, 113 ∣ q1 ^ 8 + 1, 1409 ∣ q1 ^ 64 + 1, 257 ∣ q1 ^ 128 + 1);
  `8 ∣ e q2`, `q2 ^ 8 ∣ n`, `e q2 % 128 ≠ 64`, `e q2 % 256 ≠ 128`
  (7 ∣ q2 + 1, 277 ∣ q2 ^ 2 + 1, 17 ∣ q2 ^ 4 + 1, 769 ∣ q2 ^ 64 + 1, 257 ∣ q2 ^ 128 + 1);
* `H2`, `a % 512 = 256`, `g = 1238926361552897 ∣ F_8`: `8 ∣ e g`, `g ^ 8 ∣ n`, `e g % 32 ≠ 16`, `e g % 64 ≠ 32`
  (3 ∣ g + 1, 5 ∣ g ^ 2 + 1, 17 ∣ g ^ 4 + 1, 929 ∣ g ^ 16 + 1, 257 ∣ g ^ 32 + 1);
* `H3`, `a % 1024 = 512`, `u = 2424833` and `w = 7455602825647884208337395736200454918783366342657` dividing `F_9`:
  `4 ∣ e u`, `u ^ 4 ∣ n`, `e u % 16 ≠ 8`, `e u % 256 ≠ 128`
  (107 ∣ u + 1, 13 ∣ u ^ 2 + 1, 97 ∣ u ^ 8 + 1, 257 ∣ u ^ 128 + 1);
  `64 ∣ e w`, `w ^ 64 ∣ n`
  (3 ∣ w + 1, 5 ∣ w ^ 2 + 1, 41 ∣ w ^ 4 + 1, 17 ∣ w ^ 8 + 1, 257 ∣ w ^ 16 + 1, 193 ∣ w ^ 32 + 1);
* `H4`, `1024 ∣ a`: with `a = 2 ^ s * m`, `m` odd, `10 ≤ s`, a prime `r % 3 = 2` of `F_s` is a repeated prime of
  `n` with even exponent and `r = b * 2 ^ (s + 2) + 1`.

The same split, with weaker conclusions for `q1`, `q2`, `u` and without `w`, was made for another step of this
tree in reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1; the new facts here are
`e q1 % 256 ≠ 128`, `e q2 % 256 ≠ 128`, `e u % 256 ≠ 128` and `w ^ 64 ∣ n`.
The Lucas certificate pattern follows the earlier files of this tree (@jaredsaintaubin, @adammcarter).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1

theorem zmod_cast_ne_one {p c : ℕ} (h1 : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h
  apply h1
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_18533742247 : Nat.Prime 18533742247 := by
  refine lucas_primality 18533742247 (6 : ZMod 18533742247) ?_ (fun q hq hd => ?_)
  · rw [show 18533742247 - 1 = 18533742246 from by norm_num]
    reduce_mod_char
  · have e : 18533742247 - 1 = [2 ^ 1, 3 ^ 3, 181 ^ 1, 1896229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 2 = 9266871123 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9266871123 = ((18533742246 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 3 = 6177914082 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 6177914082 = ((17436423204 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 181 = 102396366 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 102396366 = ((4318986892 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18533742247 - 1) / 1896229 = 9774 from by norm_num]
      have h2 : (6 : ZMod 18533742247) ^ 9774 = ((16378712013 : ℕ) : ZMod 18533742247) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  refine lucas_primality 116503103764643 (2 : ZMod 116503103764643) ?_ (fun q hq hd => ?_)
  · rw [show 116503103764643 - 1 = 116503103764642 from by norm_num]
    reduce_mod_char
  · have e : 116503103764643 - 1 = [2 ^ 1, 7 ^ 1, 449 ^ 1, 18533742247 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 2 = 58251551882321 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 58251551882321 = ((116503103764642 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 7 = 16643300537806 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 16643300537806 = ((10593569056013 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 449 = 259472391458 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 259472391458 = ((12829831376547 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_18533742247).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (116503103764643 - 1) / 18533742247 = 6286 from by norm_num]
      have h2 : (2 : ZMod 116503103764643) ^ 6286 = ((65489195555553 : ℕ) : ZMod 116503103764643) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  refine lucas_primality 59649589127497217 (3 : ZMod 59649589127497217) ?_ (fun q hq hd => ?_)
  · rw [show 59649589127497217 - 1 = 59649589127497216 from by norm_num]
    reduce_mod_char
  · have e : 59649589127497217 - 1 = [2 ^ 9, 116503103764643 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 2 = 29824794563748608 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 29824794563748608 = ((59649589127497216 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_116503103764643).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59649589127497217 - 1) / 116503103764643 = 512 from by norm_num]
      have h2 : (3 : ZMod 59649589127497217) ^ 512 = ((20416608684428934 : ℕ) : ZMod 59649589127497217) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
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
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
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
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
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
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_3853149761 : Nat.Prime 3853149761 := by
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
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 5 = 770629952 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 770629952 = ((2694843562 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 719 = 5359040 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 5359040 = ((803003822 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3853149761 - 1) / 16747 = 230080 from by norm_num]
      have h2 : (6 : ZMod 3853149761) ^ 230080 = ((3140195378 : ℕ) : ZMod 3853149761) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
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
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 157 = 7891250710528 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 7891250710528 = ((196133765836405 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_3853149761).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1238926361552897 - 1) / 3853149761 = 321536 from by norm_num]
      have h2 : (3 : ZMod 1238926361552897) ^ 321536 = ((437771075092802 : ℕ) : ZMod 1238926361552897) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_82488781 : Nat.Prime 82488781 := by
  refine lucas_primality 82488781 (2 : ZMod 82488781) ?_ (fun q hq hd => ?_)
  · rw [show 82488781 - 1 = 82488780 from by norm_num]
    reduce_mod_char
  · have e : 82488781 - 1 = [2 ^ 2, 3 ^ 5, 5 ^ 1, 11 ^ 1, 1543 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82488781 - 1) / 2 = 41244390 from by norm_num]
      have h2 : (2 : ZMod 82488781) ^ 41244390 = ((82488780 : ℕ) : ZMod 82488781) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82488781 - 1) / 3 = 27496260 from by norm_num]
      have h2 : (2 : ZMod 82488781) ^ 27496260 = ((57396374 : ℕ) : ZMod 82488781) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82488781 - 1) / 5 = 16497756 from by norm_num]
      have h2 : (2 : ZMod 82488781) ^ 16497756 = ((56830974 : ℕ) : ZMod 82488781) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82488781 - 1) / 11 = 7498980 from by norm_num]
      have h2 : (2 : ZMod 82488781) ^ 7498980 = ((51329461 : ℕ) : ZMod 82488781) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (82488781 - 1) / 1543 = 53460 from by norm_num]
      have h2 : (2 : ZMod 82488781) ^ 53460 = ((55349264 : ℕ) : ZMod 82488781) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_45177623 : Nat.Prime 45177623 := by
  refine lucas_primality 45177623 (5 : ZMod 45177623) ?_ (fun q hq hd => ?_)
  · rw [show 45177623 - 1 = 45177622 from by norm_num]
    reduce_mod_char
  · have e : 45177623 - 1 = [2 ^ 1, 7 ^ 1, 47 ^ 1, 68659 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45177623 - 1) / 2 = 22588811 from by norm_num]
      have h2 : (5 : ZMod 45177623) ^ 22588811 = ((45177622 : ℕ) : ZMod 45177623) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45177623 - 1) / 7 = 6453946 from by norm_num]
      have h2 : (5 : ZMod 45177623) ^ 6453946 = ((14785330 : ℕ) : ZMod 45177623) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45177623 - 1) / 47 = 961226 from by norm_num]
      have h2 : (5 : ZMod 45177623) ^ 961226 = ((30471126 : ℕ) : ZMod 45177623) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (45177623 - 1) / 68659 = 658 from by norm_num]
      have h2 : (5 : ZMod 45177623) ^ 658 = ((31952649 : ℕ) : ZMod 45177623) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_1084262953 : Nat.Prime 1084262953 := by
  refine lucas_primality 1084262953 (5 : ZMod 1084262953) ?_ (fun q hq hd => ?_)
  · rw [show 1084262953 - 1 = 1084262952 from by norm_num]
    reduce_mod_char
  · have e : 1084262953 - 1 = [2 ^ 3, 3 ^ 1, 45177623 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1084262953 - 1) / 2 = 542131476 from by norm_num]
      have h2 : (5 : ZMod 1084262953) ^ 542131476 = ((1084262952 : ℕ) : ZMod 1084262953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1084262953 - 1) / 3 = 361420984 from by norm_num]
      have h2 : (5 : ZMod 1084262953) ^ 361420984 = ((436787980 : ℕ) : ZMod 1084262953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_45177623).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1084262953 - 1) / 45177623 = 24 from by norm_num]
      have h2 : (5 : ZMod 1084262953) ^ 24 = ((675861078 : ℕ) : ZMod 1084262953) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  refine lucas_primality 1143290228161321 (26 : ZMod 1143290228161321) ?_ (fun q hq hd => ?_)
  · rw [show 1143290228161321 - 1 = 1143290228161320 from by norm_num]
    reduce_mod_char
  · have e : 1143290228161321 - 1 = [2 ^ 3, 3 ^ 2, 5 ^ 1, 29 ^ 1, 101 ^ 1, 1084262953 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1143290228161321 - 1) / 2 = 571645114080660 from by norm_num]
      have h2 : (26 : ZMod 1143290228161321) ^ 571645114080660 = ((1143290228161320 : ℕ) : ZMod 1143290228161321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1143290228161321 - 1) / 3 = 381096742720440 from by norm_num]
      have h2 : (26 : ZMod 1143290228161321) ^ 381096742720440 = ((260577257675551 : ℕ) : ZMod 1143290228161321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1143290228161321 - 1) / 5 = 228658045632264 from by norm_num]
      have h2 : (26 : ZMod 1143290228161321) ^ 228658045632264 = ((370779449339579 : ℕ) : ZMod 1143290228161321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1143290228161321 - 1) / 29 = 39423800971080 from by norm_num]
      have h2 : (26 : ZMod 1143290228161321) ^ 39423800971080 = ((2679938418296 : ℕ) : ZMod 1143290228161321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1143290228161321 - 1) / 101 = 11319705229320 from by norm_num]
      have h2 : (26 : ZMod 1143290228161321) ^ 11319705229320 = ((819007317473738 : ℕ) : ZMod 1143290228161321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1084262953).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1143290228161321 - 1) / 1084262953 = 1054440 from by norm_num]
      have h2 : (26 : ZMod 1143290228161321) ^ 1054440 = ((373054224392078 : ℕ) : ZMod 1143290228161321) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_72174509311 : Nat.Prime 72174509311 := by
  refine lucas_primality 72174509311 (3 : ZMod 72174509311) ?_ (fun q hq hd => ?_)
  · rw [show 72174509311 - 1 = 72174509310 from by norm_num]
    reduce_mod_char
  · have e : 72174509311 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 11299 ^ 1, 212923 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72174509311 - 1) / 2 = 36087254655 from by norm_num]
      have h2 : (3 : ZMod 72174509311) ^ 36087254655 = ((72174509310 : ℕ) : ZMod 72174509311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72174509311 - 1) / 3 = 24058169770 from by norm_num]
      have h2 : (3 : ZMod 72174509311) ^ 24058169770 = ((71987122831 : ℕ) : ZMod 72174509311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72174509311 - 1) / 5 = 14434901862 from by norm_num]
      have h2 : (3 : ZMod 72174509311) ^ 14434901862 = ((6274455588 : ℕ) : ZMod 72174509311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72174509311 - 1) / 11299 = 6387690 from by norm_num]
      have h2 : (3 : ZMod 72174509311) ^ 6387690 = ((69675192832 : ℕ) : ZMod 72174509311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (72174509311 - 1) / 212923 = 338970 from by norm_num]
      have h2 : (3 : ZMod 72174509311) ^ 338970 = ((58831265374 : ℕ) : ZMod 72174509311) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_514601075709020317 : Nat.Prime 514601075709020317 := by
  refine lucas_primality 514601075709020317 (5 : ZMod 514601075709020317) ?_ (fun q hq hd => ?_)
  · rw [show 514601075709020317 - 1 = 514601075709020316 from by norm_num]
    reduce_mod_char
  · have e : 514601075709020317 - 1 = [2 ^ 2, 3 ^ 1, 594163 ^ 1, 72174509311 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (514601075709020317 - 1) / 2 = 257300537854510158 from by norm_num]
      have h2 : (5 : ZMod 514601075709020317) ^ 257300537854510158 = ((514601075709020316 : ℕ) : ZMod 514601075709020317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (514601075709020317 - 1) / 3 = 171533691903006772 from by norm_num]
      have h2 : (5 : ZMod 514601075709020317) ^ 171533691903006772 = ((438749284914366265 : ℕ) : ZMod 514601075709020317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (514601075709020317 - 1) / 594163 = 866094111732 from by norm_num]
      have h2 : (5 : ZMod 514601075709020317) ^ 866094111732 = ((197425446633603873 : ℕ) : ZMod 514601075709020317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_72174509311).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (514601075709020317 - 1) / 72174509311 = 7129956 from by norm_num]
      have h2 : (5 : ZMod 514601075709020317) ^ 7129956 = ((55924812741494580 : ℕ) : ZMod 514601075709020317) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_43226490359557706629 : Nat.Prime 43226490359557706629 := by
  refine lucas_primality 43226490359557706629 (6 : ZMod 43226490359557706629) ?_ (fun q hq hd => ?_)
  · rw [show 43226490359557706629 - 1 = 43226490359557706628 from by norm_num]
    reduce_mod_char
  · have e : 43226490359557706629 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 514601075709020317 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43226490359557706629 - 1) / 2 = 21613245179778853314 from by norm_num]
      have h2 : (6 : ZMod 43226490359557706629) ^ 21613245179778853314 = ((43226490359557706628 : ℕ) : ZMod 43226490359557706629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43226490359557706629 - 1) / 3 = 14408830119852568876 from by norm_num]
      have h2 : (6 : ZMod 43226490359557706629) ^ 14408830119852568876 = ((23321521480458498031 : ℕ) : ZMod 43226490359557706629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43226490359557706629 - 1) / 7 = 6175212908508243804 from by norm_num]
      have h2 : (6 : ZMod 43226490359557706629) ^ 6175212908508243804 = ((17041345775394143267 : ℕ) : ZMod 43226490359557706629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_514601075709020317).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (43226490359557706629 - 1) / 514601075709020317 = 84 from by norm_num]
      have h2 : (6 : ZMod 43226490359557706629) ^ 84 = ((39319430621849626919 : ℕ) : ZMod 43226490359557706629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  refine lucas_primality 7455602825647884208337395736200454918783366342657 (3 : ZMod 7455602825647884208337395736200454918783366342657) ?_ (fun q hq hd => ?_)
  · rw [show 7455602825647884208337395736200454918783366342657 - 1 = 7455602825647884208337395736200454918783366342656 from by norm_num]
    reduce_mod_char
  · have e : 7455602825647884208337395736200454918783366342657 - 1 = [2 ^ 11, 19 ^ 1, 47 ^ 1, 82488781 ^ 1, 1143290228161321 ^ 1, 43226490359557706629 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7455602825647884208337395736200454918783366342657 - 1) / 2 = 3727801412823942104168697868100227459391683171328 from by norm_num]
      have h2 : (3 : ZMod 7455602825647884208337395736200454918783366342657) ^ 3727801412823942104168697868100227459391683171328 = ((7455602825647884208337395736200454918783366342656 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7455602825647884208337395736200454918783366342657 - 1) / 19 = 392400148718309695175652407168444995725440333824 from by norm_num]
      have h2 : (3 : ZMod 7455602825647884208337395736200454918783366342657) ^ 392400148718309695175652407168444995725440333824 = ((2639299873746421553157559926558218531054539232441 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7455602825647884208337395736200454918783366342657 - 1) / 47 = 158629847354210302305050973110647976995390773248 from by norm_num]
      have h2 : (3 : ZMod 7455602825647884208337395736200454918783366342657) ^ 158629847354210302305050973110647976995390773248 = ((3529220583469065669953047982269703888410914379642 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_82488781).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7455602825647884208337395736200454918783366342657 - 1) / 82488781 = 90383234365505828099670859922156625381376 from by norm_num]
      have h2 : (3 : ZMod 7455602825647884208337395736200454918783366342657) ^ 90383234365505828099670859922156625381376 = ((3142289230055789257295498867157963154829087109647 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1143290228161321).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7455602825647884208337395736200454918783366342657 - 1) / 1143290228161321 = 6521181273138530424116784167643136 from by norm_num]
      have h2 : (3 : ZMod 7455602825647884208337395736200454918783366342657) ^ 6521181273138530424116784167643136 = ((6546000188509825874669636031994195250534297142415 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_43226490359557706629).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7455602825647884208337395736200454918783366342657 - 1) / 43226490359557706629 = 172477634978741538593286129664 from by norm_num]
      have h2 : (3 : ZMod 7455602825647884208337395736200454918783366342657) ^ 172477634978741538593286129664 = ((7144772527399820084901356947992160934279684350065 : ℕ) : ZMod 7455602825647884208337395736200454918783366342657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_cast_ne_one (by norm_num)

-- The unitary factor of a prime of n divides 2 * n.
theorem ufactor_dvd {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e : z ^ n.factorization z + 1 = 1 + z ^ n.factorization z := add_comm _ _
  rw [e]
  exact hd

theorem odd_prime_dvd {n c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ 2 * n) : c ∣ n := by
  rcases (Nat.Prime.dvd_mul hc).mp hd with h2 | hn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h2) hc2
  · exact hn

theorem pow_layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

theorem layer_dvd {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ z ^ d + 1) (hl : n.factorization z % (2 * d) = d) : c ∣ n :=
  odd_prime_dvd hc hc2 ((hcd.trans (pow_layer hl)).trans (ufactor_dvd h hz hzn))

-- Two different primes of n whose unitary factors share a divisor c give c * c ∣ 2 * n.
theorem two_sources {n p q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) (hcp : c ∣ p ^ n.factorization p + 1)
    (hcq : c ∣ q ^ n.factorization q + 1) : c * c ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
  rw [Finset.prod_pair hpq, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e1 : 1 + p ^ n.factorization p = p ^ n.factorization p + 1 := add_comm _ _
  have e2 : 1 + q ^ n.factorization q = q ^ n.factorization q + 1 := add_comm _ _
  rw [e1, e2] at hd
  exact (mul_dvd_mul hcp hcq).trans hd

theorem simple_fact {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hsq : ¬ p ^ 2 ∣ n) :
    n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn hpn
  have small : ¬ 2 ≤ n.factorization p := fun big => hsq ((hp.pow_dvd_iff_le_factorization hn).mpr big)
  omega

-- A prime below 2100 outside the list cannot divide a layer of a prime of n.
theorem wl_layer {n z c d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : z.Prime) (hzn : z ∣ n) (hc : c.Prime) (hlt : c < 2100)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607)
    (hcd : c ∣ z ^ d + 1) : n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hcn := layer_dvd h hz hzn hc hne.1 hcd hl
  rcases hw c hc hcn hlt with e | e | e | e | e | e | e | e <;> omega

-- A prime c below 128 with a simple source p has no second source.
theorem dup_layer {n z d c p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hc : c.Prime) (hc2 : c ≠ 2) (hclt : c < 128) (hp : p.Prime) (hpn : p ∣ n) (hpsq : ¬ p ^ 2 ∣ n)
    (hcp : c ∣ p + 1) (hz : z.Prime) (hzp : z ≠ p) (hzn : z ∣ n) (hcd : c ∣ z ^ d + 1) :
    n.factorization z % (2 * d) ≠ d := by
  intro hl
  have hn : n ≠ 0 := h.2.ne'
  have fp : n.factorization p = 1 := simple_fact hn hp hpn hpsq
  have hts := two_sources h (p := p) (q := z) (c := c) hp hz (Ne.symm hzp) hpn hzn
    (by rw [fp, pow_one]; exact hcp) (hcd.trans (pow_layer hl))
  have hc1 : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  have hcop : Nat.Coprime (c * c) 2 := Nat.Coprime.mul_left hc1 hc1
  have hcc : c * c ∣ n := hcop.dvd_of_dvd_mul_left hts
  have h128 := (hadm1 c ((hS c).mpr ⟨hc, hc2, by rw [pow_two]; exact hcc⟩)).1
  omega

theorem small_not_sq {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 128) : ¬ p ^ 2 ∣ n := fun hd => by
  have h128 := (hadm1 p ((hS p).mpr ⟨hp, hp2, hd⟩)).1
  omega

-- Every repeated odd prime is at least 2626.
theorem kernel_floor {S : Finset ℕ} (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hc2 : 2 ≤ S.card) : ∀ z ∈ S, 2626 ≤ z := by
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

-- A divisor of 2 ^ c + 1 coprime to 2 divides n when a is an odd multiple of c.
theorem fermat_layer_dvd {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hl : padicValNat 2 n % (2 * c) = c) (hcop : Nat.Coprime d 2) (hd : d ∣ 2 ^ c + 1) : d ∣ n :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2.odd_dvd_of_dvd_two_pow_add_one h h2 hcop (hd.trans (pow_layer hl))

theorem pow_of_dvd {n z k : ℕ} (hn : n ≠ 0) (hz : z.Prime) (hzn : z ∣ n)
    (hd : k ∣ n.factorization z) : z ^ k ∣ n := by
  have pos := hz.factorization_pos_of_dvd hn hzn
  exact (hz.pow_dvd_iff_le_factorization hn).mpr (Nat.le_of_dvd pos hd)

theorem dvd4 {e : ℕ} (k0 : e % 2 ≠ 1) (k1 : e % 4 ≠ 2) : 4 ∣ e := by omega

theorem dvd8 {e : ℕ} (k0 : e % 2 ≠ 1) (k1 : e % 4 ≠ 2) (k2 : e % 8 ≠ 4) : 8 ∣ e := by omega

theorem dvd16 {e : ℕ} (k0 : e % 2 ≠ 1) (k1 : e % 4 ≠ 2) (k2 : e % 8 ≠ 4) (k3 : e % 16 ≠ 8) :
    16 ∣ e := by omega

theorem dvd64 {e : ℕ} (k0 : e % 2 ≠ 1) (k1 : e % 4 ≠ 2) (k2 : e % 8 ≠ 4) (k3 : e % 16 ≠ 8)
    (k4 : e % 32 ≠ 16) (k5 : e % 64 ≠ 32) : 64 ∣ e := by omega

theorem q1_facts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : 59649589127497217 ∣ n) :
    16 ∣ n.factorization 59649589127497217 ∧ 59649589127497217 ^ 16 ∣ n ∧
    n.factorization 59649589127497217 % 128 ≠ 64 ∧ n.factorization 59649589127497217 % 256 ≠ 128 := by
  have k0 : n.factorization 59649589127497217 % 2 ≠ 1 := wl_layer h hw prime_59649589127497217 hz (c := 733) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k1 : n.factorization 59649589127497217 % 4 ≠ 2 := wl_layer h hw prime_59649589127497217 hz (c := 17) (d := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k2 : n.factorization 59649589127497217 % 8 ≠ 4 := wl_layer h hw prime_59649589127497217 hz (c := 97) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k3 : n.factorization 59649589127497217 % 16 ≠ 8 := wl_layer h hw prime_59649589127497217 hz (c := 113) (d := 8) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k6 : n.factorization 59649589127497217 % 128 ≠ 64 := wl_layer h hw prime_59649589127497217 hz (c := 1409) (d := 64) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k7 : n.factorization 59649589127497217 % 256 ≠ 128 := wl_layer h hw prime_59649589127497217 hz (c := 257) (d := 128) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hd : 16 ∣ n.factorization 59649589127497217 := dvd16 k0 k1 k2 k3
  exact ⟨hd, pow_of_dvd h.2.ne' prime_59649589127497217 hz hd, k6, k7⟩

theorem q2_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h223 : 223 ∣ n) (h223sq : ¬ 223 ^ 2 ∣ n) (hz : 5704689200685129054721 ∣ n) :
    8 ∣ n.factorization 5704689200685129054721 ∧ 5704689200685129054721 ^ 8 ∣ n ∧
    n.factorization 5704689200685129054721 % 128 ≠ 64 ∧ n.factorization 5704689200685129054721 % 256 ≠ 128 := by
  have k0 : n.factorization 5704689200685129054721 % 2 ≠ 1 :=
    dup_layer h hS hadm1 (c := 7) (p := 223) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h223 h223sq (by norm_num) prime_5704689200685129054721 (by norm_num) hz (d := 1) (by decide)
  have k1 : n.factorization 5704689200685129054721 % 4 ≠ 2 := wl_layer h hw prime_5704689200685129054721 hz (c := 277) (d := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k2 : n.factorization 5704689200685129054721 % 8 ≠ 4 := wl_layer h hw prime_5704689200685129054721 hz (c := 17) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k6 : n.factorization 5704689200685129054721 % 128 ≠ 64 := wl_layer h hw prime_5704689200685129054721 hz (c := 769) (d := 64) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k7 : n.factorization 5704689200685129054721 % 256 ≠ 128 := wl_layer h hw prime_5704689200685129054721 hz (c := 257) (d := 128) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hd : 8 ∣ n.factorization 5704689200685129054721 := dvd8 k0 k1 k2
  exact ⟨hd, pow_of_dvd h.2.ne' prime_5704689200685129054721 hz hd, k6, k7⟩

theorem g8_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hz : 1238926361552897 ∣ n) :
    8 ∣ n.factorization 1238926361552897 ∧ 1238926361552897 ^ 8 ∣ n ∧
    n.factorization 1238926361552897 % 32 ≠ 16 ∧ n.factorization 1238926361552897 % 64 ≠ 32 := by
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have s19 : ¬ 19 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have k0 : n.factorization 1238926361552897 % 2 ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) prime_1238926361552897 (by norm_num) hz (d := 1) (by decide)
  have k1 : n.factorization 1238926361552897 % 4 ≠ 2 :=
    dup_layer h hS hadm1 (c := 5) (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h19 s19 (by norm_num) prime_1238926361552897 (by norm_num) hz (d := 2) (by decide)
  have k2 : n.factorization 1238926361552897 % 8 ≠ 4 := wl_layer h hw prime_1238926361552897 hz (c := 17) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k4 : n.factorization 1238926361552897 % 32 ≠ 16 := wl_layer h hw prime_1238926361552897 hz (c := 929) (d := 16) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k5 : n.factorization 1238926361552897 % 64 ≠ 32 := wl_layer h hw prime_1238926361552897 hz (c := 257) (d := 32) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hd : 8 ∣ n.factorization 1238926361552897 := dvd8 k0 k1 k2
  exact ⟨hd, pow_of_dvd h.2.ne' prime_1238926361552897 hz hd, k4, k5⟩

theorem g9_facts {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hz : 2424833 ∣ n) :
    4 ∣ n.factorization 2424833 ∧ 2424833 ^ 4 ∣ n ∧
    n.factorization 2424833 % 16 ≠ 8 ∧ n.factorization 2424833 % 256 ≠ 128 := by
  have pz : Nat.Prime 2424833 := by norm_num
  have k0 : n.factorization 2424833 % 2 ≠ 1 := wl_layer h hw pz hz (c := 107) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k1 : n.factorization 2424833 % 4 ≠ 2 := wl_layer h hw pz hz (c := 13) (d := 2) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k3 : n.factorization 2424833 % 16 ≠ 8 := wl_layer h hw pz hz (c := 97) (d := 8) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k7 : n.factorization 2424833 % 256 ≠ 128 := wl_layer h hw pz hz (c := 257) (d := 128) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hd : 4 ∣ n.factorization 2424833 := dvd4 k0 k1
  exact ⟨hd, pow_of_dvd h.2.ne' pz hz hd, k3, k7⟩

set_option maxHeartbeats 1600000 in
theorem g9b_facts {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hw : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (hz : 7455602825647884208337395736200454918783366342657 ∣ n) :
    64 ∣ n.factorization 7455602825647884208337395736200454918783366342657 ∧
    7455602825647884208337395736200454918783366342657 ^ 64 ∣ n := by
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have s19 : ¬ 19 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have k0 : n.factorization 7455602825647884208337395736200454918783366342657 % 2 ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) prime_7455602825647884208337395736200454918783366342657 (by norm_num) hz (d := 1) (by decide)
  have k1 : n.factorization 7455602825647884208337395736200454918783366342657 % 4 ≠ 2 :=
    dup_layer h hS hadm1 (c := 5) (p := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h19 s19 (by norm_num) prime_7455602825647884208337395736200454918783366342657 (by norm_num) hz (d := 2) (by decide)
  have k2 : n.factorization 7455602825647884208337395736200454918783366342657 % 8 ≠ 4 := wl_layer h hw prime_7455602825647884208337395736200454918783366342657 hz (c := 41) (d := 4) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k3 : n.factorization 7455602825647884208337395736200454918783366342657 % 16 ≠ 8 := wl_layer h hw prime_7455602825647884208337395736200454918783366342657 hz (c := 17) (d := 8) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k4 : n.factorization 7455602825647884208337395736200454918783366342657 % 32 ≠ 16 := wl_layer h hw prime_7455602825647884208337395736200454918783366342657 hz (c := 257) (d := 16) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have k5 : n.factorization 7455602825647884208337395736200454918783366342657 % 64 ≠ 32 := wl_layer h hw prime_7455602825647884208337395736200454918783366342657 hz (c := 193) (d := 32) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hd : 64 ∣ n.factorization 7455602825647884208337395736200454918783366342657 := dvd64 k0 k1 k2 k3 k4 k5
  exact ⟨hd, pow_of_dvd h.2.ne' prime_7455602825647884208337395736200454918783366342657 hz hd⟩

-- A prime r = 2 mod 3 dividing 2 ^ a + 1 is repeated, with even exponent.
theorem seed_facts {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hm : r % 3 = 2)
    (hd : r ∣ 2 ^ padicValNat 2 n + 1) : r ∈ S ∧ Even (n.factorization r) := by
  have hn : n ≠ 0 := h.2.ne'
  have s5 : ¬ 5 ^ 2 ∣ n := small_not_sq hS hadm1 (by norm_num) (by norm_num) (by norm_num)
  have hrn : r ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2.odd_dvd_of_dvd_two_pow_add_one h h2
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2) hd
  have k0 : n.factorization r % (2 * 1) ≠ 1 :=
    dup_layer h hS hadm1 (c := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h5 s5 (by norm_num) hr hr5 hrn (d := 1) (by rw [pow_one]; omega)
  refine ⟨?_, Nat.even_iff.mpr (by omega)⟩
  by_contra hns
  have hsq : ¬ r ^ 2 ∣ n := fun hd2 => hns ((hS r).mpr ⟨hr, hr2, hd2⟩)
  have f1 : n.factorization r = 1 := simple_fact hn hr hrn hsq
  omega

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
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 256 = 128 →
    16 ∣ n.factorization 59649589127497217 → 59649589127497217 ^ 16 ∣ n →
    n.factorization 59649589127497217 % 128 ≠ 64 → n.factorization 59649589127497217 % 256 ≠ 128 →
    8 ∣ n.factorization 5704689200685129054721 → 5704689200685129054721 ^ 8 ∣ n →
    n.factorization 5704689200685129054721 % 128 ≠ 64 → n.factorization 5704689200685129054721 % 256 ≠ 128 →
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 512 = 256 →
    8 ∣ n.factorization 1238926361552897 → 1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 → n.factorization 1238926361552897 % 64 ≠ 32 →
    padicValNat 2 n ≤ A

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
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    padicValNat 2 n % 1024 = 512 →
    4 ∣ n.factorization 2424833 → 2424833 ^ 4 ∣ n →
    n.factorization 2424833 % 16 ≠ 8 → n.factorization 2424833 % 256 ≠ 128 →
    64 ∣ n.factorization 7455602825647884208337395736200454918783366342657 →
    7455602825647884208337395736200454918783366342657 ^ 64 ∣ n →
    padicValNat 2 n ≤ A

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
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → 128 ∣ padicValNat 2 n →
    (∀ z ∈ S, 2626 ≤ z) →
    1024 ∣ padicValNat 2 n →
    ∀ s m : ℕ, 10 ≤ s → Odd m → padicValNat 2 n = 2 ^ s * m →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ Nat.fermatNumber s ∧ (∃ b, r = b * 2 ^ (s + 2) + 1) ∧
      Even (n.factorization r)) →
    padicValNat 2 n ≤ A

theorem dvd512 {d : ℕ} (h : d ∣ (2 ^ 256) ^ 2 + 1) : d ∣ 2 ^ 512 + 1 := by
  rw [← pow_mul] at h
  exact h

theorem split1024 {a : ℕ} (h : 128 ∣ a) :
    a % 256 = 128 ∨ a % 512 = 256 ∨ a % 1024 = 512 ∨ 1024 ∣ a := by omega

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
    hc2 hc44 h128
  have hfloor := kernel_floor hadm1 hadm2 hc2
  have hn : n ≠ 0 := h.2.ne'
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((show 1 ≤ 48 by norm_num).trans h48)
  have cases4 := split1024 h128
  rcases cases4 with c7 | c8 | c9 | c10
  · have d1 : 59649589127497217 ∣ n := fermat_layer_dvd h h2 (c := 128) c7 (by norm_num) (by decide)
    have d2 : 5704689200685129054721 ∣ n := fermat_layer_dvd h h2 (c := 128) c7 (by norm_num) (by decide)
    have s223 : ¬ 223 ^ 2 ∣ n := fun hd => by
      have hge := hfloor 223 ((hS 223).mpr ⟨by norm_num, by norm_num, hd⟩)
      exact absurd hge (by norm_num)
    obtain ⟨a1, a2, a3, a4⟩ := q1_facts h hw d1
    obtain ⟨b1, b2, b3, b4⟩ := q2_facts h hS hadm1 hw h223 s223 d2
    exact (hA n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
      hc2 hc44 h128 hfloor c7 a1 a2 a3 a4 b1 b2 b3 b4).trans
      ((le_max_left A B).trans (le_max_left _ _))
  · have d1 : 1238926361552897 ∣ n := fermat_layer_dvd h h2 (c := 256) c8 (by norm_num) (by decide)
    obtain ⟨a1, a2, a3, a4⟩ := g8_facts h hS hadm1 hw h5 h19 d1
    exact (hB n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
      hc2 hc44 h128 hfloor c8 a1 a2 a3 a4).trans
      ((le_max_right A B).trans (le_max_left _ _))
  · have d1 : 2424833 ∣ n := fermat_layer_dvd h h2 (c := 512) c9 (by norm_num) (dvd512 (by decide))
    have d2 : 7455602825647884208337395736200454918783366342657 ∣ n :=
      fermat_layer_dvd h h2 (c := 512) c9 (by norm_num) (dvd512 (by decide))
    obtain ⟨a1, a2, a3, a4⟩ := g9_facts h hw d1
    obtain ⟨b1, b2⟩ := g9b_facts h hS hadm1 hw h5 h19 d2
    exact (hC n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
      hc2 hc44 h128 hfloor c9 a1 a2 a3 a4 b1 b2).trans
      ((le_max_left C D).trans (le_max_right _ _))
  · obtain ⟨s, m, hmOdd, eq⟩ := Nat.exists_eq_two_pow_mul_odd (show padicValNat 2 n ≠ 0 by clear * - h48; omega)
    have hs : 10 ≤ s := by
      clear * - c10 hmOdd eq
      by_contra! hlt
      obtain ⟨j, hj⟩ := hmOdd
      rw [eq, hj] at c10
      interval_cases s <;> omega
    have powerEven : Even (2 ^ s : ℕ) := even_two.pow_of_ne_zero (by clear * - hs; omega)
    have mod3 : Nat.fermatNumber s % 3 = 2 := by
      clear * - powerEven
      obtain ⟨k, hk⟩ := powerEven
      change (2 ^ (2 ^ s) + 1) % 3 = 2
      rw [show 2 ^ s = 2 * k by omega, pow_mul]
      have val : (2 ^ 2) ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    obtain ⟨r, hr, hd, rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
    have r2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.odd_fermatNumber s).not_two_dvd_nat hd
    obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt s r (by clear * - hs; omega) hr hd
    have r5 : r ≠ 5 := by
      clear * - hs hr hb
      have p8 : 8 ≤ 2 ^ (s + 2) := by
        calc 8 = 2 ^ 3 := by decide
             _ ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have rp := hr.two_le
      intro eq5
      by_cases b0 : b = 0
      · simp [b0] at hb; omega
      · have := Nat.le_mul_of_pos_left (2 ^ (s + 2)) (Nat.pos_of_ne_zero b0)
        omega
    have hdFull : r ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [eq, pow_mul]
      exact hd.trans (by simpa [Nat.fermatNumber] using hmOdd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1)
    obtain ⟨rS, rE⟩ := seed_facts h hS hadm1 h2 h5 hr r2 r5 rm hdFull
    exact (hD n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hw h607 h223 n3967 h48 hthick
      hc2 hc44 h128 hfloor c10 s m hs hmOdd eq ⟨r, rS, rm, hd, ⟨b, hb⟩, rE⟩).trans
      ((le_max_right C D).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1
