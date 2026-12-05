import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3

/-!
Exclude five exact two-adic levels and sixteen odd-multiplier classes of the
exponent of the unique repeated odd prime 41. The factor witnesses and successor chains are from
@thematthewdunlop-cpu, task-board DONE #241815. Their primality, modular
root conditions, and consequences for the unitary balance are checked here.
The remaining hypotheses retain nine levels below 30 and all levels at least 30.
Credit: @7fff-zip for this packaging and independent certificate verification.
-/

-- uses note #241815

namespace OMA.FortyOneLevels

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one zmod_ne_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

theorem prime_7340033 : Nat.Prime 7340033 := by
  refine lucas_primality 7340033 (3 : ZMod 7340033) ?_ (fun q hq hd => ?_)
  · rw [show 7340033 - 1 = 7340032 from by norm_num]
    reduce_mod_char
  · have e : 7340033 - 1 = [2 ^ 20, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7340033 - 1) / 2 = 3670016 from by norm_num]
      have h2 : (3 : ZMod 7340033) ^ 3670016 = ((7340032 : ℕ) : ZMod 7340033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (7340033 - 1) / 7 = 1048576 from by norm_num]
      have h2 : (3 : ZMod 7340033) ^ 1048576 = ((2405770 : ℕ) : ZMod 7340033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1085276161 : Nat.Prime 1085276161 := by
  refine lucas_primality 1085276161 (11 : ZMod 1085276161) ?_ (fun q hq hd => ?_)
  · rw [show 1085276161 - 1 = 1085276160 from by norm_num]
    reduce_mod_char
  · have e : 1085276161 - 1 = [2 ^ 20, 3 ^ 2, 5 ^ 1, 23 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1085276161 - 1) / 2 = 542638080 from by norm_num]
      have h2 : (11 : ZMod 1085276161) ^ 542638080 = ((1085276160 : ℕ) : ZMod 1085276161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1085276161 - 1) / 3 = 361758720 from by norm_num]
      have h2 : (11 : ZMod 1085276161) ^ 361758720 = ((81246806 : ℕ) : ZMod 1085276161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1085276161 - 1) / 5 = 217055232 from by norm_num]
      have h2 : (11 : ZMod 1085276161) ^ 217055232 = ((873267059 : ℕ) : ZMod 1085276161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1085276161 - 1) / 23 = 47185920 from by norm_num]
      have h2 : (11 : ZMod 1085276161) ^ 47185920 = ((793273923 : ℕ) : ZMod 1085276161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_347892350977 : Nat.Prime 347892350977 := by
  refine lucas_primality 347892350977 (10 : ZMod 347892350977) ?_ (fun q hq hd => ?_)
  · rw [show 347892350977 - 1 = 347892350976 from by norm_num]
    reduce_mod_char
  · have e : 347892350977 - 1 = [2 ^ 32, 3 ^ 4].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (347892350977 - 1) / 2 = 173946175488 from by norm_num]
      have h2 : (10 : ZMod 347892350977) ^ 173946175488 = ((347892350976 : ℕ) : ZMod 347892350977) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (347892350977 - 1) / 3 = 115964116992 from by norm_num]
      have h2 : (10 : ZMod 347892350977) ^ 115964116992 = ((66923330523 : ℕ) : ZMod 347892350977) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_34896609281 : Nat.Prime 34896609281 := by
  refine lucas_primality 34896609281 (3 : ZMod 34896609281) ?_ (fun q hq hd => ?_)
  · rw [show 34896609281 - 1 = 34896609280 from by norm_num]
    reduce_mod_char
  · have e : 34896609281 - 1 = [2 ^ 29, 5 ^ 1, 13 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34896609281 - 1) / 2 = 17448304640 from by norm_num]
      have h2 : (3 : ZMod 34896609281) ^ 17448304640 = ((34896609280 : ℕ) : ZMod 34896609281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34896609281 - 1) / 5 = 6979321856 from by norm_num]
      have h2 : (3 : ZMod 34896609281) ^ 6979321856 = ((17389131442 : ℕ) : ZMod 34896609281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (34896609281 - 1) / 13 = 2684354560 from by norm_num]
      have h2 : (3 : ZMod 34896609281) ^ 2684354560 = ((1509858035 : ℕ) : ZMod 34896609281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_170724950017 : Nat.Prime 170724950017 := by
  refine lucas_primality 170724950017 (7 : ZMod 170724950017) ?_ (fun q hq hd => ?_)
  · rw [show 170724950017 - 1 = 170724950016 from by norm_num]
    reduce_mod_char
  · have e : 170724950017 - 1 = [2 ^ 30, 3 ^ 1, 53 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (170724950017 - 1) / 2 = 85362475008 from by norm_num]
      have h2 : (7 : ZMod 170724950017) ^ 85362475008 = ((170724950016 : ℕ) : ZMod 170724950017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (170724950017 - 1) / 3 = 56908316672 from by norm_num]
      have h2 : (7 : ZMod 170724950017) ^ 56908316672 = ((14946478699 : ℕ) : ZMod 170724950017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (170724950017 - 1) / 53 = 3221225472 from by norm_num]
      have h2 : (7 : ZMod 170724950017) ^ 3221225472 = ((35381270109 : ℕ) : ZMod 170724950017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_101891 : Nat.Prime 101891 := by
  refine lucas_primality 101891 (2 : ZMod 101891) ?_ (fun q hq hd => ?_)
  · rw [show 101891 - 1 = 101890 from by norm_num]
    reduce_mod_char
  · have e : 101891 - 1 = [2 ^ 1, 5 ^ 1, 23 ^ 1, 443 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (101891 - 1) / 2 = 50945 from by norm_num]
      have h2 : (2 : ZMod 101891) ^ 50945 = ((101890 : ℕ) : ZMod 101891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (101891 - 1) / 5 = 20378 from by norm_num]
      have h2 : (2 : ZMod 101891) ^ 20378 = ((51988 : ℕ) : ZMod 101891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (101891 - 1) / 23 = 4430 from by norm_num]
      have h2 : (2 : ZMod 101891) ^ 4430 = ((8291 : ℕ) : ZMod 101891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (101891 - 1) / 443 = 230 from by norm_num]
      have h2 : (2 : ZMod 101891) ^ 230 = ((56435 : ℕ) : ZMod 101891) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1179649 : Nat.Prime 1179649 := by
  refine lucas_primality 1179649 (19 : ZMod 1179649) ?_ (fun q hq hd => ?_)
  · rw [show 1179649 - 1 = 1179648 from by norm_num]
    reduce_mod_char
  · have e : 1179649 - 1 = [2 ^ 17, 3 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1179649 - 1) / 2 = 589824 from by norm_num]
      have h2 : (19 : ZMod 1179649) ^ 589824 = ((1179648 : ℕ) : ZMod 1179649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1179649 - 1) / 3 = 393216 from by norm_num]
      have h2 : (19 : ZMod 1179649) ^ 393216 = ((881334 : ℕ) : ZMod 1179649) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8650753 : Nat.Prime 8650753 := by
  refine lucas_primality 8650753 (10 : ZMod 8650753) ?_ (fun q hq hd => ?_)
  · rw [show 8650753 - 1 = 8650752 from by norm_num]
    reduce_mod_char
  · have e : 8650753 - 1 = [2 ^ 18, 3 ^ 1, 11 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8650753 - 1) / 2 = 4325376 from by norm_num]
      have h2 : (10 : ZMod 8650753) ^ 4325376 = ((8650752 : ℕ) : ZMod 8650753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8650753 - 1) / 3 = 2883584 from by norm_num]
      have h2 : (10 : ZMod 8650753) ^ 2883584 = ((6934435 : ℕ) : ZMod 8650753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8650753 - 1) / 11 = 786432 from by norm_num]
      have h2 : (10 : ZMod 8650753) ^ 786432 = ((6731603 : ℕ) : ZMod 8650753) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_224133121 : Nat.Prime 224133121 := by
  refine lucas_primality 224133121 (23 : ZMod 224133121) ?_ (fun q hq hd => ?_)
  · rw [show 224133121 - 1 = 224133120 from by norm_num]
    reduce_mod_char
  · have e : 224133121 - 1 = [2 ^ 18, 3 ^ 2, 5 ^ 1, 19 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (224133121 - 1) / 2 = 112066560 from by norm_num]
      have h2 : (23 : ZMod 224133121) ^ 112066560 = ((224133120 : ℕ) : ZMod 224133121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (224133121 - 1) / 3 = 74711040 from by norm_num]
      have h2 : (23 : ZMod 224133121) ^ 74711040 = ((83156250 : ℕ) : ZMod 224133121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (224133121 - 1) / 5 = 44826624 from by norm_num]
      have h2 : (23 : ZMod 224133121) ^ 44826624 = ((27808345 : ℕ) : ZMod 224133121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (224133121 - 1) / 19 = 11796480 from by norm_num]
      have h2 : (23 : ZMod 224133121) ^ 11796480 = ((38283568 : ℕ) : ZMod 224133121) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_999424001 : Nat.Prime 999424001 := by
  refine lucas_primality 999424001 (6 : ZMod 999424001) ?_ (fun q hq hd => ?_)
  · rw [show 999424001 - 1 = 999424000 from by norm_num]
    reduce_mod_char
  · have e : 999424001 - 1 = [2 ^ 17, 5 ^ 3, 61 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (999424001 - 1) / 2 = 499712000 from by norm_num]
      have h2 : (6 : ZMod 999424001) ^ 499712000 = ((999424000 : ℕ) : ZMod 999424001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (999424001 - 1) / 5 = 199884800 from by norm_num]
      have h2 : (6 : ZMod 999424001) ^ 199884800 = ((280572213 : ℕ) : ZMod 999424001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (999424001 - 1) / 61 = 16384000 from by norm_num]
      have h2 : (6 : ZMod 999424001) ^ 16384000 = ((509085064 : ℕ) : ZMod 999424001) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_786433 : Nat.Prime 786433 := by
  refine lucas_primality 786433 (10 : ZMod 786433) ?_ (fun q hq hd => ?_)
  · rw [show 786433 - 1 = 786432 from by norm_num]
    reduce_mod_char
  · have e : 786433 - 1 = [2 ^ 18, 3 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (786433 - 1) / 2 = 393216 from by norm_num]
      have h2 : (10 : ZMod 786433) ^ 393216 = ((786432 : ℕ) : ZMod 786433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (786433 - 1) / 3 = 262144 from by norm_num]
      have h2 : (10 : ZMod 786433) ^ 262144 = ((392448 : ℕ) : ZMod 786433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_23068673 : Nat.Prime 23068673 := by
  refine lucas_primality 23068673 (3 : ZMod 23068673) ?_ (fun q hq hd => ?_)
  · rw [show 23068673 - 1 = 23068672 from by norm_num]
    reduce_mod_char
  · have e : 23068673 - 1 = [2 ^ 21, 11 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23068673 - 1) / 2 = 11534336 from by norm_num]
      have h2 : (3 : ZMod 23068673) ^ 11534336 = ((23068672 : ℕ) : ZMod 23068673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (23068673 - 1) / 11 = 2097152 from by norm_num]
      have h2 : (3 : ZMod 23068673) ^ 2097152 = ((2113855 : ℕ) : ZMod 23068673) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_11272193 : Nat.Prime 11272193 := by
  refine lucas_primality 11272193 (3 : ZMod 11272193) ?_ (fun q hq hd => ?_)
  · rw [show 11272193 - 1 = 11272192 from by norm_num]
    reduce_mod_char
  · have e : 11272193 - 1 = [2 ^ 18, 43 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11272193 - 1) / 2 = 5636096 from by norm_num]
      have h2 : (3 : ZMod 11272193) ^ 5636096 = ((11272192 : ℕ) : ZMod 11272193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (11272193 - 1) / 43 = 262144 from by norm_num]
      have h2 : (3 : ZMod 11272193) ^ 262144 = ((4413854 : ℕ) : ZMod 11272193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_37224449 : Nat.Prime 37224449 := by
  refine lucas_primality 37224449 (3 : ZMod 37224449) ?_ (fun q hq hd => ?_)
  · rw [show 37224449 - 1 = 37224448 from by norm_num]
    reduce_mod_char
  · have e : 37224449 - 1 = [2 ^ 19, 71 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37224449 - 1) / 2 = 18612224 from by norm_num]
      have h2 : (3 : ZMod 37224449) ^ 18612224 = ((37224448 : ℕ) : ZMod 37224449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (37224449 - 1) / 71 = 524288 from by norm_num]
      have h2 : (3 : ZMod 37224449) ^ 524288 = ((36218352 : ℕ) : ZMod 37224449) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_69206017 : Nat.Prime 69206017 := by
  refine lucas_primality 69206017 (5 : ZMod 69206017) ?_ (fun q hq hd => ?_)
  · rw [show 69206017 - 1 = 69206016 from by norm_num]
    reduce_mod_char
  · have e : 69206017 - 1 = [2 ^ 21, 3 ^ 1, 11 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69206017 - 1) / 2 = 34603008 from by norm_num]
      have h2 : (5 : ZMod 69206017) ^ 34603008 = ((69206016 : ℕ) : ZMod 69206017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69206017 - 1) / 3 = 23068672 from by norm_num]
      have h2 : (5 : ZMod 69206017) ^ 23068672 = ((62565269 : ℕ) : ZMod 69206017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69206017 - 1) / 11 = 6291456 from by norm_num]
      have h2 : (5 : ZMod 69206017) ^ 6291456 = ((50277537 : ℕ) : ZMod 69206017) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1281359873 : Nat.Prime 1281359873 := by
  refine lucas_primality 1281359873 (3 : ZMod 1281359873) ?_ (fun q hq hd => ?_)
  · rw [show 1281359873 - 1 = 1281359872 from by norm_num]
    reduce_mod_char
  · have e : 1281359873 - 1 = [2 ^ 21, 13 ^ 1, 47 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1281359873 - 1) / 2 = 640679936 from by norm_num]
      have h2 : (3 : ZMod 1281359873) ^ 640679936 = ((1281359872 : ℕ) : ZMod 1281359873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1281359873 - 1) / 13 = 98566144 from by norm_num]
      have h2 : (3 : ZMod 1281359873) ^ 98566144 = ((1041581618 : ℕ) : ZMod 1281359873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1281359873 - 1) / 47 = 27262976 from by norm_num]
      have h2 : (3 : ZMod 1281359873) ^ 27262976 = ((518377721 : ℕ) : ZMod 1281359873) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_924844033 : Nat.Prime 924844033 := by
  refine lucas_primality 924844033 (5 : ZMod 924844033) ?_ (fun q hq hd => ?_)
  · rw [show 924844033 - 1 = 924844032 from by norm_num]
    reduce_mod_char
  · have e : 924844033 - 1 = [2 ^ 21, 3 ^ 2, 7 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (924844033 - 1) / 2 = 462422016 from by norm_num]
      have h2 : (5 : ZMod 924844033) ^ 462422016 = ((924844032 : ℕ) : ZMod 924844033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (924844033 - 1) / 3 = 308281344 from by norm_num]
      have h2 : (5 : ZMod 924844033) ^ 308281344 = ((667811836 : ℕ) : ZMod 924844033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (924844033 - 1) / 7 = 132120576 from by norm_num]
      have h2 : (5 : ZMod 924844033) ^ 132120576 = ((910532586 : ℕ) : ZMod 924844033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_113246209 : Nat.Prime 113246209 := by
  refine lucas_primality 113246209 (7 : ZMod 113246209) ?_ (fun q hq hd => ?_)
  · rw [show 113246209 - 1 = 113246208 from by norm_num]
    reduce_mod_char
  · have e : 113246209 - 1 = [2 ^ 22, 3 ^ 3].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (113246209 - 1) / 2 = 56623104 from by norm_num]
      have h2 : (7 : ZMod 113246209) ^ 56623104 = ((113246208 : ℕ) : ZMod 113246209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (113246209 - 1) / 3 = 37748736 from by norm_num]
      have h2 : (7 : ZMod 113246209) ^ 37748736 = ((56632320 : ℕ) : ZMod 113246209) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_104857601 : Nat.Prime 104857601 := by
  refine lucas_primality 104857601 (3 : ZMod 104857601) ?_ (fun q hq hd => ?_)
  · rw [show 104857601 - 1 = 104857600 from by norm_num]
    reduce_mod_char
  · have e : 104857601 - 1 = [2 ^ 22, 5 ^ 2].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (104857601 - 1) / 2 = 52428800 from by norm_num]
      have h2 : (3 : ZMod 104857601) ^ 52428800 = ((104857600 : ℕ) : ZMod 104857601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (104857601 - 1) / 5 = 20971520 from by norm_num]
      have h2 : (3 : ZMod 104857601) ^ 20971520 = ((96875806 : ℕ) : ZMod 104857601) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1224736769 : Nat.Prime 1224736769 := by
  refine lucas_primality 1224736769 (3 : ZMod 1224736769) ?_ (fun q hq hd => ?_)
  · rw [show 1224736769 - 1 = 1224736768 from by norm_num]
    reduce_mod_char
  · have e : 1224736769 - 1 = [2 ^ 24, 73 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1224736769 - 1) / 2 = 612368384 from by norm_num]
      have h2 : (3 : ZMod 1224736769) ^ 612368384 = ((1224736768 : ℕ) : ZMod 1224736769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1224736769 - 1) / 73 = 16777216 from by norm_num]
      have h2 : (3 : ZMod 1224736769) ^ 16777216 = ((541690310 : ℕ) : ZMod 1224736769) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_469762049 : Nat.Prime 469762049 := by
  refine lucas_primality 469762049 (3 : ZMod 469762049) ?_ (fun q hq hd => ?_)
  · rw [show 469762049 - 1 = 469762048 from by norm_num]
    reduce_mod_char
  · have e : 469762049 - 1 = [2 ^ 26, 7 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (469762049 - 1) / 2 = 234881024 from by norm_num]
      have h2 : (3 : ZMod 469762049) ^ 234881024 = ((469762048 : ℕ) : ZMod 469762049) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (469762049 - 1) / 7 = 67108864 from by norm_num]
      have h2 : (3 : ZMod 469762049) ^ 67108864 = ((132422475 : ℕ) : ZMod 469762049) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_167772161 : Nat.Prime 167772161 := by
  refine lucas_primality 167772161 (3 : ZMod 167772161) ?_ (fun q hq hd => ?_)
  · rw [show 167772161 - 1 = 167772160 from by norm_num]
    reduce_mod_char
  · have e : 167772161 - 1 = [2 ^ 25, 5 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (167772161 - 1) / 2 = 83886080 from by norm_num]
      have h2 : (3 : ZMod 167772161) ^ 83886080 = ((167772160 : ℕ) : ZMod 167772161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (167772161 - 1) / 5 = 33554432 from by norm_num]
      have h2 : (3 : ZMod 167772161) ^ 33554432 = ((124765 : ℕ) : ZMod 167772161) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2153 : Nat.Prime 2153 := by
  refine lucas_primality 2153 (3 : ZMod 2153) ?_ (fun q hq hd => ?_)
  · rw [show 2153 - 1 = 2152 from by norm_num]
    reduce_mod_char
  · have e : 2153 - 1 = [2 ^ 3, 269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2153 - 1) / 2 = 1076 from by norm_num]
      have h2 : (3 : ZMod 2153) ^ 1076 = ((2152 : ℕ) : ZMod 2153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2153 - 1) / 269 = 8 from by norm_num]
      have h2 : (3 : ZMod 2153) ^ 8 = ((102 : ℕ) : ZMod 2153) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_112066561 : Nat.Prime 112066561 := by
  refine lucas_primality 112066561 (21 : ZMod 112066561) ?_ (fun q hq hd => ?_)
  · rw [show 112066561 - 1 = 112066560 from by norm_num]
    reduce_mod_char
  · have e : 112066561 - 1 = [2 ^ 17, 3 ^ 2, 5 ^ 1, 19 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112066561 - 1) / 2 = 56033280 from by norm_num]
      have h2 : (21 : ZMod 112066561) ^ 56033280 = ((112066560 : ℕ) : ZMod 112066561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112066561 - 1) / 3 = 37355520 from by norm_num]
      have h2 : (21 : ZMod 112066561) ^ 37355520 = ((87845041 : ℕ) : ZMod 112066561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112066561 - 1) / 5 = 22413312 from by norm_num]
      have h2 : (21 : ZMod 112066561) ^ 22413312 = ((99341137 : ℕ) : ZMod 112066561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (112066561 - 1) / 19 = 5898240 from by norm_num]
      have h2 : (21 : ZMod 112066561) ^ 5898240 = ((50501333 : ℕ) : ZMod 112066561) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem five_seed {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  simpa [add_comm] using one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) ha

theorem root_to_core {e k r : ℕ} (he : e % (2 ^ (k + 1)) = 2 ^ k)
    (hr : (41 : ZMod r) ^ (2 ^ k) + 1 = 0) : r ∣ 1 + 41 ^ e := by
  have hroot : r ∣ 1 + 41 ^ (2 ^ k) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa [add_comm] using hr
  apply hroot.trans
  apply one_add_pow_dvd_of_odd_mul
  simpa [pow_succ', Nat.mul_comm] using he

theorem root_to_core_general {e d r : ℕ} (he : e % (2 * d) = d)
    (hr : (41 : ZMod r) ^ d + 1 = 0) : r ∣ 1 + 41 ^ e := by
  have hroot : r ∣ 1 + 41 ^ d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa [add_comm] using hr
  exact hroot.trans (one_add_pow_dvd_of_odd_mul he)

theorem no_three_supplier {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) (hr : r ∈ P) (hr5 : r ≠ 5) (hd : 3 ∣ r + 1) : False := by
  obtain ⟨_, source, unique, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have h5 : 5 ∈ P := source 5 (by norm_num) (by norm_num) (by simp) (five_seed ha)
  exact hr5 (unique 3 (by norm_num) (by norm_num) (by simp) r hr 5 h5 hd (by norm_num))

theorem no_five_supplier {a e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) (hr : r ∈ P) (hd : 5 ∣ r + 1) : False := by
  obtain ⟨_, _, _, exclusive, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  exact exclusive 5 (by norm_num) (by norm_num) (by simp) (five_seed ha) r hr hd

theorem excludes_18 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 524288 ≠ 262144 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 7340033 ∣ 1 + 41 ^ e :=
    root_to_core (k := 18) (by simpa using he) (by reduce_mod_char)
  have hr : 7340033 ∈ P := seed 7340033 prime_7340033 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha hr (by norm_num) (by norm_num)

theorem excludes_19 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 1048576 ≠ 524288 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 1085276161 ∣ 1 + 41 ^ e :=
    root_to_core (k := 19) (by simpa using he) (by reduce_mod_char)
  have hr : 1085276161 ∈ P := seed 1085276161 prime_1085276161 (by norm_num) (by simp) hroot
  have hc : 19 ∈ P := child 19 (by norm_num) (by norm_num) (by simp) 1085276161 hr (by norm_num)
  exact no_five_supplier hP E ha hc (by norm_num)

theorem excludes_26 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 134217728 ≠ 67108864 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 347892350977 ∣ 1 + 41 ^ e :=
    root_to_core (k := 26) (by simpa using he) (by reduce_mod_char)
  have hr : 347892350977 ∈ P := seed 347892350977 prime_347892350977 (by norm_num) (by simp) hroot
  have hc : 101891 ∈ P := child 101891 prime_101891 (by norm_num) (by simp) 347892350977 hr (by norm_num)
  exact no_three_supplier hP E ha hc (by norm_num) (by norm_num)

theorem excludes_28 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 536870912 ≠ 268435456 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 34896609281 ∣ 1 + 41 ^ e :=
    root_to_core (k := 28) (by simpa using he) (by reduce_mod_char)
  have hr : 34896609281 ∈ P := seed 34896609281 prime_34896609281 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha hr (by norm_num) (by norm_num)

theorem excludes_29 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 1073741824 ≠ 536870912 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 170724950017 ∣ 1 + 41 ^ e :=
    root_to_core (k := 29) (by simpa using he) (by reduce_mod_char)
  have hr : 170724950017 ∈ P := seed 170724950017 prime_170724950017 (by norm_num) (by simp) hroot
  have hc : 29 ∈ P := child 29 (by norm_num) (by norm_num) (by simp) 170724950017 hr (by norm_num)
  exact no_three_supplier hP E ha hc (by norm_num) (by norm_num)

theorem excludes_16_3 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 393216 ≠ 196608 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 1179649 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 196608) (by simpa using he) (by reduce_mod_char)
  have h0 : 1179649 ∈ P := seed 1179649 prime_1179649 (by norm_num) (by simp) hroot
  exact no_five_supplier hP E ha h0 (by norm_num)

theorem excludes_16_11 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 1441792 ≠ 720896 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 8650753 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 720896) (by simpa using he) (by reduce_mod_char)
  have h0 : 8650753 ∈ P := seed 8650753 prime_8650753 (by norm_num) (by simp) hroot
  have h1 : 2153 ∈ P := child 2153 prime_2153 (by norm_num) (by simp) 8650753 h0 (by norm_num)
  exact no_three_supplier hP E ha h1 (by norm_num) (by norm_num)

theorem excludes_16_19 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 2490368 ≠ 1245184 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 224133121 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 1245184) (by simpa using he) (by reduce_mod_char)
  have h0 : 224133121 ∈ P := seed 224133121 prime_224133121 (by norm_num) (by simp) hroot
  have h1 : 112066561 ∈ P := child 112066561 prime_112066561 (by norm_num) (by simp) 224133121 h0 (by norm_num)
  have h2 : 37 ∈ P := child 37 (by norm_num) (by norm_num) (by simp) 112066561 h1 (by norm_num)
  have h3 : 19 ∈ P := child 19 (by norm_num) (by norm_num) (by simp) 37 h2 (by norm_num)
  exact no_five_supplier hP E ha h3 (by norm_num)

theorem excludes_16_25 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 3276800 ≠ 1638400 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 999424001 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 1638400) (by simpa using he) (by reduce_mod_char)
  have h0 : 999424001 ∈ P := seed 999424001 prime_999424001 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_17_3 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 786432 ≠ 393216 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 786433 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 393216) (by simpa using he) (by reduce_mod_char)
  have h0 : 786433 ∈ P := seed 786433 prime_786433 (by norm_num) (by simp) hroot
  have h1 : 11 ∈ P := child 11 (by norm_num) (by norm_num) (by simp) 786433 h0 (by norm_num)
  exact no_three_supplier hP E ha h1 (by norm_num) (by norm_num)

theorem excludes_17_11 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 2883584 ≠ 1441792 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 23068673 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 1441792) (by simpa using he) (by reduce_mod_char)
  have h0 : 23068673 ∈ P := seed 23068673 prime_23068673 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_17_43 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 11272192 ≠ 5636096 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 11272193 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 5636096) (by simpa using he) (by reduce_mod_char)
  have h0 : 11272193 ∈ P := seed 11272193 prime_11272193 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_17_71 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 18612224 ≠ 9306112 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 37224449 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 9306112) (by simpa using he) (by reduce_mod_char)
  have h0 : 37224449 ∈ P := seed 37224449 prime_37224449 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_20_3 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 6291456 ≠ 3145728 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 69206017 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 3145728) (by simpa using he) (by reduce_mod_char)
  have h0 : 69206017 ∈ P := seed 69206017 prime_69206017 (by norm_num) (by simp) hroot
  have h1 : 19 ∈ P := child 19 (by norm_num) (by norm_num) (by simp) 69206017 h0 (by norm_num)
  exact no_five_supplier hP E ha h1 (by norm_num)

theorem excludes_20_47 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 98566144 ≠ 49283072 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 1281359873 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 49283072) (by simpa using he) (by reduce_mod_char)
  have h0 : 1281359873 ∈ P := seed 1281359873 prime_1281359873 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_20_49 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 102760448 ≠ 51380224 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 924844033 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 51380224) (by simpa using he) (by reduce_mod_char)
  have h0 : 924844033 ∈ P := seed 924844033 prime_924844033 (by norm_num) (by simp) hroot
  have h1 : 89 ∈ P := child 89 (by norm_num) (by norm_num) (by simp) 924844033 h0 (by norm_num)
  exact no_three_supplier hP E ha h1 (by norm_num) (by norm_num)

theorem excludes_21_3 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 12582912 ≠ 6291456 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 113246209 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 6291456) (by simpa using he) (by reduce_mod_char)
  have h0 : 113246209 ∈ P := seed 113246209 prime_113246209 (by norm_num) (by simp) hroot
  exact no_five_supplier hP E ha h0 (by norm_num)

theorem excludes_21_25 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 104857600 ≠ 52428800 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 104857601 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 52428800) (by simpa using he) (by reduce_mod_char)
  have h0 : 104857601 ∈ P := seed 104857601 prime_104857601 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_22_73 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 612368384 ≠ 306184192 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 1224736769 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 306184192) (by simpa using he) (by reduce_mod_char)
  have h0 : 1224736769 ∈ P := seed 1224736769 prime_1224736769 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_23_7 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 117440512 ≠ 58720256 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 469762049 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 58720256) (by simpa using he) (by reduce_mod_char)
  have h0 : 469762049 ∈ P := seed 469762049 prime_469762049 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem excludes_24_5 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) : e % 167772160 ≠ 83886080 := by
  intro he
  obtain ⟨child, _, _, _, _, _, seed, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 41)) E
  have hroot : 167772161 ∣ 1 + 41 ^ e :=
    root_to_core_general (d := 83886080) (by simpa using he) (by reduce_mod_char)
  have h0 : 167772161 ∈ P := seed 167772161 prime_167772161 (by norm_num) (by simp) hroot
  exact no_three_supplier hP E ha h0 (by norm_num) (by norm_num)

theorem odd_multiplier_exclusions {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 41 ^ e * ∏ p ∈ P, p)
    (ha : a % 4 = 2) :
    ∀ kd ∈ ({(16, 3), (16, 11), (16, 19), (16, 25), (17, 3), (17, 11), (17, 43), (17, 71), (20, 3), (20, 47), (20, 49), (21, 3), (21, 25), (22, 73), (23, 7), (24, 5)} : Finset (ℕ × ℕ)),
      e % (2 ^ (kd.1 + 1) * kd.2) ≠ 2 ^ kd.1 * kd.2 := by
  intro kd hkd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkd
  rcases hkd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using excludes_16_3 hP E ha
  · simpa using excludes_16_11 hP E ha
  · simpa using excludes_16_19 hP E ha
  · simpa using excludes_16_25 hP E ha
  · simpa using excludes_17_3 hP E ha
  · simpa using excludes_17_11 hP E ha
  · simpa using excludes_17_43 hP E ha
  · simpa using excludes_17_71 hP E ha
  · simpa using excludes_20_3 hP E ha
  · simpa using excludes_20_47 hP E ha
  · simpa using excludes_20_49 hP E ha
  · simpa using excludes_21_3 hP E ha
  · simpa using excludes_21_25 hP E ha
  · simpa using excludes_22_73 hP E ha
  · simpa using excludes_23_7 hP E ha
  · simpa using excludes_24_5 hP E ha

theorem dyadic_step {e d : ℕ} (hd : 0 < d) (hz : e % d = 0)
    (hne : e % (2 * d) ≠ d) : e % (2 * d) = 0 := by
  have hm : (e % (2 * d)) % d = 0 := by
    rw [Nat.mod_mod_of_dvd e (dvd_mul_left d 2), hz]
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hm
  have hb : e % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
  have hjlt : j < 2 := by nlinarith
  interval_cases j <;> simp_all

theorem remaining_levels {e : ℕ} (hd : 65536 ∣ e)
    (hhigh : ¬ 1073741824 ∣ e)
    (h18 : e % 524288 ≠ 262144) (h19 : e % 1048576 ≠ 524288)
    (h26 : e % 134217728 ≠ 67108864) (h28 : e % 536870912 ≠ 268435456)
    (h29 : e % 1073741824 ≠ 536870912) :
    ∃ k ∈ ({16, 17, 20, 21, 22, 23, 24, 25, 27} : Finset ℕ),
      e % (2 ^ (k + 1)) = 2 ^ k := by
  by_contra hnot
  have H (k : ℕ) (hk : k ∈ ({16, 17, 20, 21, 22, 23, 24, 25, 27} : Finset ℕ)) :
      e % (2 ^ (k + 1)) ≠ 2 ^ k := fun h => hnot ⟨k, hk, h⟩
  have h16 : e % 131072 ≠ 65536 := by simpa using H 16 (by decide)
  have h17 : e % 262144 ≠ 131072 := by simpa using H 17 (by decide)
  have h20 : e % 2097152 ≠ 1048576 := by simpa using H 20 (by decide)
  have h21 : e % 4194304 ≠ 2097152 := by simpa using H 21 (by decide)
  have h22 : e % 8388608 ≠ 4194304 := by simpa using H 22 (by decide)
  have h23 : e % 16777216 ≠ 8388608 := by simpa using H 23 (by decide)
  have h24 : e % 33554432 ≠ 16777216 := by simpa using H 24 (by decide)
  have h25 : e % 67108864 ≠ 33554432 := by simpa using H 25 (by decide)
  have h27 : e % 268435456 ≠ 134217728 := by simpa using H 27 (by decide)
  have z16 : e % 65536 = 0 := Nat.mod_eq_zero_of_dvd hd
  have z17 : e % 131072 = 0 := dyadic_step (by decide) z16 h16
  have z18 : e % 262144 = 0 := dyadic_step (by decide) z17 h17
  have z19 : e % 524288 = 0 := dyadic_step (by decide) z18 h18
  have z20 : e % 1048576 = 0 := dyadic_step (by decide) z19 h19
  have z21 : e % 2097152 = 0 := dyadic_step (by decide) z20 h20
  have z22 : e % 4194304 = 0 := dyadic_step (by decide) z21 h21
  have z23 : e % 8388608 = 0 := dyadic_step (by decide) z22 h22
  have z24 : e % 16777216 = 0 := dyadic_step (by decide) z23 h23
  have z25 : e % 33554432 = 0 := dyadic_step (by decide) z24 h24
  have z26 : e % 67108864 = 0 := dyadic_step (by decide) z25 h25
  have z27 : e % 134217728 = 0 := dyadic_step (by decide) z26 h26
  have z28 : e % 268435456 = 0 := dyadic_step (by decide) z27 h27
  have z29 : e % 536870912 = 0 := dyadic_step (by decide) z28 h28
  have z30 : e % 1073741824 = 0 := dyadic_step (by decide) z29 h29
  exact hhigh (Nat.dvd_of_mod_eq_zero z30)

end OMA.FortyOneLevels

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2

/-- The nine surviving exact dyadic levels below 30. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    (∃ k ∈ ({16, 17, 20, 21, 22, 23, 24, 25, 27} : Finset ℕ),
      n.factorization 41 % (2 ^ (k + 1)) = 2 ^ k) →
    (∀ kd ∈ ({(16, 3), (16, 11), (16, 19), (16, 25), (17, 3), (17, 11), (17, 43), (17, 71), (20, 3), (20, 47), (20, 49), (21, 3), (21, 25), (22, 73), (23, 7), (24, 5)} : Finset (ℕ × ℕ)),
      n.factorization 41 % (2 ^ (kd.1 + 1) * kd.2) ≠ 2 ^ kd.1 * kd.2) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- The remaining exponents divisible by 2^30. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    1073741824 ∣ n.factorization 41 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs he h20 h28 ha
  by_cases hhigh : 1073741824 ∣ n.factorization 41
  · exact (hB n hn hs hhigh h20 h28 ha).trans (le_max_right A B)
  obtain ⟨hzn, hsimple⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs
  have hzpf : 41 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn hzpf (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hlevels := OMA.FortyOneLevels.remaining_levels he hhigh
    (OMA.FortyOneLevels.excludes_18 hP E ha)
    (OMA.FortyOneLevels.excludes_19 hP E ha)
    (OMA.FortyOneLevels.excludes_26 hP E ha)
    (OMA.FortyOneLevels.excludes_28 hP E ha)
    (OMA.FortyOneLevels.excludes_29 hP E ha)
  exact (hA n hn hs hlevels (OMA.FortyOneLevels.odd_multiplier_exclusions hP E ha)
    h20 h28 ha).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H3_R2
