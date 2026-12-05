import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2008, so 2^2008 + 1 divides 2^a + 1.
-- Forced simple primes of n: 577 <- 1153 <- 6917 <- 373517 <- 1494067 <- 143430431 <- 162572854498429799226432792434768268308737 (prime factor of 2^2008 + 1).
-- Contradiction: 17 ^ 2 divides 577 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem prime_819892943 : Nat.Prime 819892943 := by
  refine lucas_primality 819892943 (5 : ZMod 819892943) ?_ (fun q hq hd => ?_)
  · rw [show 819892943 - 1 = 819892942 from by norm_num]
    reduce_mod_char
  · have e : 819892943 - 1 = [2 ^ 1, 11 ^ 1, 3121 ^ 1, 11941 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (819892943 - 1) / 2 = 409946471 from by norm_num]
      have h2 : (5 : ZMod 819892943) ^ 409946471 = ((819892942 : ℕ) : ZMod 819892943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (819892943 - 1) / 11 = 74535722 from by norm_num]
      have h2 : (5 : ZMod 819892943) ^ 74535722 = ((590988599 : ℕ) : ZMod 819892943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (819892943 - 1) / 3121 = 262702 from by norm_num]
      have h2 : (5 : ZMod 819892943) ^ 262702 = ((685464945 : ℕ) : ZMod 819892943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (819892943 - 1) / 11941 = 68662 from by norm_num]
      have h2 : (5 : ZMod 819892943) ^ 68662 = ((505970603 : ℕ) : ZMod 819892943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1126551269 : Nat.Prime 1126551269 := by
  refine lucas_primality 1126551269 (2 : ZMod 1126551269) ?_ (fun q hq hd => ?_)
  · rw [show 1126551269 - 1 = 1126551268 from by norm_num]
    reduce_mod_char
  · have e : 1126551269 - 1 = [2 ^ 2, 19 ^ 1, 131 ^ 1, 113153 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1126551269 - 1) / 2 = 563275634 from by norm_num]
      have h2 : (2 : ZMod 1126551269) ^ 563275634 = ((1126551268 : ℕ) : ZMod 1126551269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1126551269 - 1) / 19 = 59292172 from by norm_num]
      have h2 : (2 : ZMod 1126551269) ^ 59292172 = ((37137888 : ℕ) : ZMod 1126551269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1126551269 - 1) / 131 = 8599628 from by norm_num]
      have h2 : (2 : ZMod 1126551269) ^ 8599628 = ((650526369 : ℕ) : ZMod 1126551269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1126551269 - 1) / 113153 = 9956 from by norm_num]
      have h2 : (2 : ZMod 1126551269) ^ 9956 = ((282495829 : ℕ) : ZMod 1126551269) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_162572854498429799226432792434768268308737 : Nat.Prime 162572854498429799226432792434768268308737 := by
  refine lucas_primality 162572854498429799226432792434768268308737 (7 : ZMod 162572854498429799226432792434768268308737) ?_ (fun q hq hd => ?_)
  · rw [show 162572854498429799226432792434768268308737 - 1 = 162572854498429799226432792434768268308736 from by norm_num]
    reduce_mod_char
  · have e : 162572854498429799226432792434768268308737 - 1 = [2 ^ 8, 3 ^ 1, 23 ^ 1, 67 ^ 1, 251 ^ 1, 2797 ^ 1, 23417 ^ 1, 9046459 ^ 1, 819892943 ^ 1, 1126551269 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 2 = 81286427249214899613216396217384134154368 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 81286427249214899613216396217384134154368 = ((162572854498429799226432792434768268308736 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 3 = 54190951499476599742144264144922756102912 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 54190951499476599742144264144922756102912 = ((118798675030318458243224705543335424572809 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 23 = 7068384978192599966366643149337750796032 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 7068384978192599966366643149337750796032 = ((14861488982001208657957105693772690842755 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 67 = 2426460514901937301887056603504004004608 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 2426460514901937301887056603504004004608 = ((57064039085337185951971889480950486304773 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 251 = 647700615531592825603317898146487124736 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 647700615531592825603317898146487124736 = ((36372149125120067625020842374846765829952 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 2797 = 58124009473875509197866568621654725888 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 58124009473875509197866568621654725888 = ((2012900920213468630469295973395459941365 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 23417 = 6942514177667070898340214051106814208 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 6942514177667070898340214051106814208 = ((51094493117208368808239853067452201909835 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 9046459 = 17970882806016121802622749125903104 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 17970882806016121802622749125903104 = ((116823910581698898445416781574289404249274 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_819892943).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 819892943 = 198285466275113187828026948189952 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 198285466275113187828026948189952 = ((34375662109856429010880219807902281689555 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1126551269).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (162572854498429799226432792434768268308737 - 1) / 1126551269 = 144310213810987948233745935654144 from by norm_num]
      have h2 : (7 : ZMod 162572854498429799226432792434768268308737) ^ 144310213810987948233745935654144 = ((11839742867540543414815092017981106071735 : ℕ) : ZMod 162572854498429799226432792434768268308737) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_143430431 : Nat.Prime 143430431 := by
  refine lucas_primality 143430431 (19 : ZMod 143430431) ?_ (fun q hq hd => ?_)
  · rw [show 143430431 - 1 = 143430430 from by norm_num]
    reduce_mod_char
  · have e : 143430431 - 1 = [2 ^ 1, 5 ^ 1, 11 ^ 1, 13 ^ 1, 19 ^ 1, 5279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143430431 - 1) / 2 = 71715215 from by norm_num]
      have h2 : (19 : ZMod 143430431) ^ 71715215 = ((143430430 : ℕ) : ZMod 143430431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143430431 - 1) / 5 = 28686086 from by norm_num]
      have h2 : (19 : ZMod 143430431) ^ 28686086 = ((117736882 : ℕ) : ZMod 143430431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143430431 - 1) / 11 = 13039130 from by norm_num]
      have h2 : (19 : ZMod 143430431) ^ 13039130 = ((44057816 : ℕ) : ZMod 143430431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143430431 - 1) / 13 = 11033110 from by norm_num]
      have h2 : (19 : ZMod 143430431) ^ 11033110 = ((140888053 : ℕ) : ZMod 143430431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143430431 - 1) / 19 = 7548970 from by norm_num]
      have h2 : (19 : ZMod 143430431) ^ 7548970 = ((142424094 : ℕ) : ZMod 143430431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (143430431 - 1) / 5279 = 27170 from by norm_num]
      have h2 : (19 : ZMod 143430431) ^ 27170 = ((72010446 : ℕ) : ZMod 143430431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

/-- `a` is not an odd multiple of `2008` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2008 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2008 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2008 = (2 ^ 200) ^ 10 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g162572854498429799226432792434768268308737 : 162572854498429799226432792434768268308737 ∈ P :=
    S2 162572854498429799226432792434768268308737 prime_162572854498429799226432792434768268308737 (by norm_num) (hnz (by norm_num)) (R 162572854498429799226432792434768268308737 (by norm_num))
  have g143430431 : 143430431 ∈ P :=
    S1 143430431 prime_143430431 (by norm_num) (hnz (by norm_num)) 162572854498429799226432792434768268308737 g162572854498429799226432792434768268308737 (by norm_num)
  have g1494067 : 1494067 ∈ P :=
    S1 1494067 (by norm_num) (by norm_num) (hnz (by norm_num)) 143430431 g143430431 (by norm_num)
  have g373517 : 373517 ∈ P :=
    S1 373517 (by norm_num) (by norm_num) (hnz (by norm_num)) 1494067 g1494067 (by norm_num)
  have g6917 : 6917 ∈ P :=
    S1 6917 (by norm_num) (by norm_num) (hnz (by norm_num)) 373517 g373517 (by norm_num)
  have g1153 : 1153 ∈ P :=
    S1 1153 (by norm_num) (by norm_num) (hnz (by norm_num)) 6917 g6917 (by norm_num)
  have g577 : 577 ∈ P :=
    S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153 g1153 (by norm_num)
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2008) = 2008 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2008 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2008) hD)
