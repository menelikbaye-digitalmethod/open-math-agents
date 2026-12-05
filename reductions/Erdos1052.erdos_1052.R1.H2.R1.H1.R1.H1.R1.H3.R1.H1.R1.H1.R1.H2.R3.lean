import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-! Reduction of the case where 3 is the only repeated odd prime, e > 800 and
e % 4 ≠ 2. The old project sieves and 31 divisor-chain certificates leave just
five exponents through 1000. The new divisibility restrictions hold above
1000 as well. Each remaining step asks for a uniform bound on v₂(n).
Credit: @epowell40. Earlier balance and sieve lemmas are due to the upstream contributors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let e := n.factorization 3; let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    e ∈ ([811, 827, 877, 953, 983] : List ℕ) →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ),
      a % (2 * d) ≠ d) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let e := n.factorization 3; let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    1000 < e →
    e % 4 ≠ 2 →
    (∀ d ∈ ([809, 821, 823, 829, 839, 844, 853, 857, 859, 863, 881, 883, 887, 892, 907, 908, 911, 916, 919, 929, 932, 937, 941, 947, 956, 964, 967, 971, 977, 991, 997] : List ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ),
      a % (2 * d) ≠ d) →
    a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one facts prime_dvd_prime_pow kernel_balance_one)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (three_exponent_residues_200)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1 (core3_residues_new odd_mul_three_new)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_2484731 : Nat.Prime 2484731 := by
  refine lucas_primality 2484731 (6 : ZMod 2484731) ?_ (fun q hq hd => ?_)
  · rw [show 2484731-1=2484730 by norm_num]
    reduce_mod_char
  · have e : 2484731-1 = [2^1, 5^1, 248473^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2484731-1)/2=1242365 by norm_num]
      have value : (6:ZMod 2484731)^1242365=((2484730:ℕ):ZMod 2484731) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2484731-1)/5=496946 by norm_num]
      have value : (6:ZMod 2484731)^496946=((1478931:ℕ):ZMod 2484731) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2484731-1)/248473=10 by norm_num]
      have value : (6:ZMod 2484731)^10=((832632:ℕ):ZMod 2484731) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_2701847 : Nat.Prime 2701847 := by
  refine lucas_primality 2701847 (7 : ZMod 2701847) ?_ (fun q hq hd => ?_)
  · rw [show 2701847-1=2701846 by norm_num]
    reduce_mod_char
  · have e : 2701847-1 = [2^1, 7^1, 59^1, 3271^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/2=1350923 by norm_num]
      have value : (7:ZMod 2701847)^1350923=((2701846:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/7=385978 by norm_num]
      have value : (7:ZMod 2701847)^385978=((2313397:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/59=45794 by norm_num]
      have value : (7:ZMod 2701847)^45794=((1118838:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2701847-1)/3271=826 by norm_num]
      have value : (7:ZMod 2701847)^826=((593533:ℕ):ZMod 2701847) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_2916611 : Nat.Prime 2916611 := by
  refine lucas_primality 2916611 (2 : ZMod 2916611) ?_ (fun q hq hd => ?_)
  · rw [show 2916611-1=2916610 by norm_num]
    reduce_mod_char
  · have e : 2916611-1 = [2^1, 5^1, 291661^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2916611-1)/2=1458305 by norm_num]
      have value : (2:ZMod 2916611)^1458305=((2916610:ℕ):ZMod 2916611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2916611-1)/5=583322 by norm_num]
      have value : (2:ZMod 2916611)^583322=((356823:ℕ):ZMod 2916611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2916611-1)/291661=10 by norm_num]
      have value : (2:ZMod 2916611)^10=((1024:ℕ):ZMod 2916611) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_4969463 : Nat.Prime 4969463 := by
  refine lucas_primality 4969463 (5 : ZMod 4969463) ?_ (fun q hq hd => ?_)
  · rw [show 4969463-1=4969462 by norm_num]
    reduce_mod_char
  · have e : 4969463-1 = [2^1, 2484731^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4969463-1)/2=2484731 by norm_num]
      have value : (5:ZMod 4969463)^2484731=((4969462:ℕ):ZMod 4969463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2484731).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4969463-1)/2484731=2 by norm_num]
      have value : (5:ZMod 4969463)^2=((25:ℕ):ZMod 4969463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_6256741 : Nat.Prime 6256741 := by
  refine lucas_primality 6256741 (2 : ZMod 6256741) ?_ (fun q hq hd => ?_)
  · rw [show 6256741-1=6256740 by norm_num]
    reduce_mod_char
  · have e : 6256741-1 = [2^2, 3^1, 5^1, 7^1, 14897^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/2=3128370 by norm_num]
      have value : (2:ZMod 6256741)^3128370=((6256740:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/3=2085580 by norm_num]
      have value : (2:ZMod 6256741)^2085580=((3100209:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/5=1251348 by norm_num]
      have value : (2:ZMod 6256741)^1251348=((4391733:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/7=893820 by norm_num]
      have value : (2:ZMod 6256741)^893820=((3908256:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6256741-1)/14897=420 by norm_num]
      have value : (2:ZMod 6256741)^420=((883705:ℕ):ZMod 6256741) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_8110103 : Nat.Prime 8110103 := by
  refine lucas_primality 8110103 (5 : ZMod 8110103) ?_ (fun q hq hd => ?_)
  · rw [show 8110103-1=8110102 by norm_num]
    reduce_mod_char
  · have e : 8110103-1 = [2^1, 7^1, 11^1, 13^1, 4051^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/2=4055051 by norm_num]
      have value : (5:ZMod 8110103)^4055051=((8110102:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/7=1158586 by norm_num]
      have value : (5:ZMod 8110103)^1158586=((3616610:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/11=737282 by norm_num]
      have value : (5:ZMod 8110103)^737282=((5242689:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/13=623854 by norm_num]
      have value : (5:ZMod 8110103)^623854=((3323432:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8110103-1)/4051=2002 by norm_num]
      have value : (5:ZMod 8110103)^2002=((91406:ℕ):ZMod 8110103) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_9938927 : Nat.Prime 9938927 := by
  refine lucas_primality 9938927 (5 : ZMod 9938927) ?_ (fun q hq hd => ?_)
  · rw [show 9938927-1=9938926 by norm_num]
    reduce_mod_char
  · have e : 9938927-1 = [2^1, 4969463^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9938927-1)/2=4969463 by norm_num]
      have value : (5:ZMod 9938927)^4969463=((9938926:ℕ):ZMod 9938927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4969463).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (9938927-1)/4969463=2 by norm_num]
      have value : (5:ZMod 9938927)^2=((25:ℕ):ZMod 9938927) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_13902169 : Nat.Prime 13902169 := by
  refine lucas_primality 13902169 (11 : ZMod 13902169) ?_ (fun q hq hd => ?_)
  · rw [show 13902169-1=13902168 by norm_num]
    reduce_mod_char
  · have e : 13902169-1 = [2^3, 3^1, 7^1, 83^1, 997^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/2=6951084 by norm_num]
      have value : (11:ZMod 13902169)^6951084=((13902168:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/3=4634056 by norm_num]
      have value : (11:ZMod 13902169)^4634056=((1119481:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/7=1986024 by norm_num]
      have value : (11:ZMod 13902169)^1986024=((3939975:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/83=167496 by norm_num]
      have value : (11:ZMod 13902169)^167496=((13156003:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13902169-1)/997=13944 by norm_num]
      have value : (11:ZMod 13902169)^13944=((12061926:ℕ):ZMod 13902169) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_14258753 : Nat.Prime 14258753 := by
  refine lucas_primality 14258753 (3 : ZMod 14258753) ?_ (fun q hq hd => ?_)
  · rw [show 14258753-1=14258752 by norm_num]
    reduce_mod_char
  · have e : 14258753-1 = [2^6, 222793^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14258753-1)/2=7129376 by norm_num]
      have value : (3:ZMod 14258753)^7129376=((14258752:ℕ):ZMod 14258753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14258753-1)/222793=64 by norm_num]
      have value : (3:ZMod 14258753)^64=((1131789:ℕ):ZMod 14258753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_14497913 : Nat.Prime 14497913 := by
  refine lucas_primality 14497913 (3 : ZMod 14497913) ?_ (fun q hq hd => ?_)
  · rw [show 14497913-1=14497912 by norm_num]
    reduce_mod_char
  · have e : 14497913-1 = [2^3, 11^1, 13^1, 19^1, 23^1, 29^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/2=7248956 by norm_num]
      have value : (3:ZMod 14497913)^7248956=((14497912:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/11=1317992 by norm_num]
      have value : (3:ZMod 14497913)^1317992=((11276782:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/13=1115224 by norm_num]
      have value : (3:ZMod 14497913)^1115224=((4465577:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/19=763048 by norm_num]
      have value : (3:ZMod 14497913)^763048=((7237639:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/23=630344 by norm_num]
      have value : (3:ZMod 14497913)^630344=((6391307:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14497913-1)/29=499928 by norm_num]
      have value : (3:ZMod 14497913)^499928=((13918889:ℕ):ZMod 14497913) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_18595979 : Nat.Prime 18595979 := by
  refine lucas_primality 18595979 (2 : ZMod 18595979) ?_ (fun q hq hd => ?_)
  · rw [show 18595979-1=18595978 by norm_num]
    reduce_mod_char
  · have e : 18595979-1 = [2^1, 37^1, 251297^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18595979-1)/2=9297989 by norm_num]
      have value : (2:ZMod 18595979)^9297989=((18595978:ℕ):ZMod 18595979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18595979-1)/37=502594 by norm_num]
      have value : (2:ZMod 18595979)^502594=((17887723:ℕ):ZMod 18595979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18595979-1)/251297=74 by norm_num]
      have value : (2:ZMod 18595979)^74=((16300225:ℕ):ZMod 18595979) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_20323049 : Nat.Prime 20323049 := by
  refine lucas_primality 20323049 (6 : ZMod 20323049) ?_ (fun q hq hd => ?_)
  · rw [show 20323049-1=20323048 by norm_num]
    reduce_mod_char
  · have e : 20323049-1 = [2^3, 83^1, 127^1, 241^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/2=10161524 by norm_num]
      have value : (6:ZMod 20323049)^10161524=((20323048:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/83=244856 by norm_num]
      have value : (6:ZMod 20323049)^244856=((779779:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/127=160024 by norm_num]
      have value : (6:ZMod 20323049)^160024=((11464136:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (20323049-1)/241=84328 by norm_num]
      have value : (6:ZMod 20323049)^84328=((296014:ℕ):ZMod 20323049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_23038079 : Nat.Prime 23038079 := by
  refine lucas_primality 23038079 (7 : ZMod 23038079) ?_ (fun q hq hd => ?_)
  · rw [show 23038079-1=23038078 by norm_num]
    reduce_mod_char
  · have e : 23038079-1 = [2^1, 7^1, 607^1, 2711^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/2=11519039 by norm_num]
      have value : (7:ZMod 23038079)^11519039=((23038078:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/7=3291154 by norm_num]
      have value : (7:ZMod 23038079)^3291154=((3716994:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/607=37954 by norm_num]
      have value : (7:ZMod 23038079)^37954=((15740770:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (23038079-1)/2711=8498 by norm_num]
      have value : (7:ZMod 23038079)^8498=((17576812:ℕ):ZMod 23038079) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_24300113 : Nat.Prime 24300113 := by
  refine lucas_primality 24300113 (3 : ZMod 24300113) ?_ (fun q hq hd => ?_)
  · rw [show 24300113-1=24300112 by norm_num]
    reduce_mod_char
  · have e : 24300113-1 = [2^4, 149^1, 10193^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24300113-1)/2=12150056 by norm_num]
      have value : (3:ZMod 24300113)^12150056=((24300112:ℕ):ZMod 24300113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24300113-1)/149=163088 by norm_num]
      have value : (3:ZMod 24300113)^163088=((7388494:ℕ):ZMod 24300113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (24300113-1)/10193=2384 by norm_num]
      have value : (3:ZMod 24300113)^2384=((7167160:ℕ):ZMod 24300113) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_25094423 : Nat.Prime 25094423 := by
  refine lucas_primality 25094423 (5 : ZMod 25094423) ?_ (fun q hq hd => ?_)
  · rw [show 25094423-1=25094422 by norm_num]
    reduce_mod_char
  · have e : 25094423-1 = [2^1, 167^1, 75133^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (25094423-1)/2=12547211 by norm_num]
      have value : (5:ZMod 25094423)^12547211=((25094422:ℕ):ZMod 25094423) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (25094423-1)/167=150266 by norm_num]
      have value : (5:ZMod 25094423)^150266=((3860697:ℕ):ZMod 25094423) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (25094423-1)/75133=334 by norm_num]
      have value : (5:ZMod 25094423)^334=((672909:ℕ):ZMod 25094423) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_68757487 : Nat.Prime 68757487 := by
  refine lucas_primality 68757487 (5 : ZMod 68757487) ?_ (fun q hq hd => ?_)
  · rw [show 68757487-1=68757486 by norm_num]
    reduce_mod_char
  · have e : 68757487-1 = [2^1, 3^1, 7^2, 17^1, 13757^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/2=34378743 by norm_num]
      have value : (5:ZMod 68757487)^34378743=((68757486:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/3=22919162 by norm_num]
      have value : (5:ZMod 68757487)^22919162=((19938992:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/7=9822498 by norm_num]
      have value : (5:ZMod 68757487)^9822498=((45543273:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/17=4044558 by norm_num]
      have value : (5:ZMod 68757487)^4044558=((9500550:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (68757487-1)/13757=4998 by norm_num]
      have value : (5:ZMod 68757487)^4998=((52082184:ℕ):ZMod 68757487) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_70248023 : Nat.Prime 70248023 := by
  refine lucas_primality 70248023 (10 : ZMod 70248023) ?_ (fun q hq hd => ?_)
  · rw [show 70248023-1=70248022 by norm_num]
    reduce_mod_char
  · have e : 70248023-1 = [2^1, 13^1, 2701847^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70248023-1)/2=35124011 by norm_num]
      have value : (10:ZMod 70248023)^35124011=((70248022:ℕ):ZMod 70248023) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70248023-1)/13=5403694 by norm_num]
      have value : (10:ZMod 70248023)^5403694=((54272349:ℕ):ZMod 70248023) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2701847).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (70248023-1)/2701847=26 by norm_num]
      have value : (10:ZMod 70248023)^26=((28210156:ℕ):ZMod 70248023) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_72729463 : Nat.Prime 72729463 := by
  refine lucas_primality 72729463 (5 : ZMod 72729463) ?_ (fun q hq hd => ?_)
  · rw [show 72729463-1=72729462 by norm_num]
    reduce_mod_char
  · have e : 72729463-1 = [2^1, 3^1, 13^1, 53^1, 73^1, 241^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/2=36364731 by norm_num]
      have value : (5:ZMod 72729463)^36364731=((72729462:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/3=24243154 by norm_num]
      have value : (5:ZMod 72729463)^24243154=((7859986:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/13=5594574 by norm_num]
      have value : (5:ZMod 72729463)^5594574=((21731216:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/53=1372254 by norm_num]
      have value : (5:ZMod 72729463)^1372254=((57514033:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/73=996294 by norm_num]
      have value : (5:ZMod 72729463)^996294=((39009131:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (72729463-1)/241=301782 by norm_num]
      have value : (5:ZMod 72729463)^301782=((34830550:ℕ):ZMod 72729463) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_75006769 : Nat.Prime 75006769 := by
  refine lucas_primality 75006769 (7 : ZMod 75006769) ?_ (fun q hq hd => ?_)
  · rw [show 75006769-1=75006768 by norm_num]
    reduce_mod_char
  · have e : 75006769-1 = [2^4, 3^1, 67^1, 83^1, 281^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/2=37503384 by norm_num]
      have value : (7:ZMod 75006769)^37503384=((75006768:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/3=25002256 by norm_num]
      have value : (7:ZMod 75006769)^25002256=((69790191:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/67=1119504 by norm_num]
      have value : (7:ZMod 75006769)^1119504=((20177642:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/83=903696 by norm_num]
      have value : (7:ZMod 75006769)^903696=((66754640:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (75006769-1)/281=266928 by norm_num]
      have value : (7:ZMod 75006769)^266928=((3765866:ℕ):ZMod 75006769) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_100377691 : Nat.Prime 100377691 := by
  refine lucas_primality 100377691 (13 : ZMod 100377691) ?_ (fun q hq hd => ?_)
  · rw [show 100377691-1=100377690 by norm_num]
    reduce_mod_char
  · have e : 100377691-1 = [2^1, 3^1, 5^1, 7^1, 17^1, 31^1, 907^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/2=50188845 by norm_num]
      have value : (13:ZMod 100377691)^50188845=((100377690:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/3=33459230 by norm_num]
      have value : (13:ZMod 100377691)^33459230=((4620544:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/5=20075538 by norm_num]
      have value : (13:ZMod 100377691)^20075538=((78450084:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/7=14339670 by norm_num]
      have value : (13:ZMod 100377691)^14339670=((44032920:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/17=5904570 by norm_num]
      have value : (13:ZMod 100377691)^5904570=((14893370:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/31=3237990 by norm_num]
      have value : (13:ZMod 100377691)^3237990=((59453606:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (100377691-1)/907=110670 by norm_num]
      have value : (13:ZMod 100377691)^110670=((71317838:ℕ):ZMod 100377691) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_140496047 : Nat.Prime 140496047 := by
  refine lucas_primality 140496047 (5 : ZMod 140496047) ?_ (fun q hq hd => ?_)
  · rw [show 140496047-1=140496046 by norm_num]
    reduce_mod_char
  · have e : 140496047-1 = [2^1, 70248023^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (140496047-1)/2=70248023 by norm_num]
      have value : (5:ZMod 140496047)^70248023=((140496046:ℕ):ZMod 140496047) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_70248023).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (140496047-1)/70248023=2 by norm_num]
      have value : (5:ZMod 140496047)^2=((25:ℕ):ZMod 140496047) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_254267437 : Nat.Prime 254267437 := by
  refine lucas_primality 254267437 (2 : ZMod 254267437) ?_ (fun q hq hd => ?_)
  · rw [show 254267437-1=254267436 by norm_num]
    reduce_mod_char
  · have e : 254267437-1 = [2^2, 3^1, 17^1, 859^1, 1451^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/2=127133718 by norm_num]
      have value : (2:ZMod 254267437)^127133718=((254267436:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/3=84755812 by norm_num]
      have value : (2:ZMod 254267437)^84755812=((211222053:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/17=14956908 by norm_num]
      have value : (2:ZMod 254267437)^14956908=((168221308:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/859=296004 by norm_num]
      have value : (2:ZMod 254267437)^296004=((120439187:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (254267437-1)/1451=175236 by norm_num]
      have value : (2:ZMod 254267437)^175236=((103614918:ℕ):ZMod 254267437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_359718251 : Nat.Prime 359718251 := by
  refine lucas_primality 359718251 (2 : ZMod 359718251) ?_ (fun q hq hd => ?_)
  · rw [show 359718251-1=359718250 by norm_num]
    reduce_mod_char
  · have e : 359718251-1 = [2^1, 5^3, 263^1, 5471^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/2=179859125 by norm_num]
      have value : (2:ZMod 359718251)^179859125=((359718250:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/5=71943650 by norm_num]
      have value : (2:ZMod 359718251)^71943650=((137803037:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/263=1367750 by norm_num]
      have value : (2:ZMod 359718251)^1367750=((116972522:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (359718251-1)/5471=65750 by norm_num]
      have value : (2:ZMod 359718251)^65750=((359704808:ℕ):ZMod 359718251) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_512582017 : Nat.Prime 512582017 := by
  refine lucas_primality 512582017 (5 : ZMod 512582017) ?_ (fun q hq hd => ?_)
  · rw [show 512582017-1=512582016 by norm_num]
    reduce_mod_char
  · have e : 512582017-1 = [2^7, 3^1, 37^1, 43^1, 839^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/2=256291008 by norm_num]
      have value : (5:ZMod 512582017)^256291008=((512582016:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/3=170860672 by norm_num]
      have value : (5:ZMod 512582017)^170860672=((437402522:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/37=13853568 by norm_num]
      have value : (5:ZMod 512582017)^13853568=((479277399:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/43=11920512 by norm_num]
      have value : (5:ZMod 512582017)^11920512=((125810628:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (512582017-1)/839=610944 by norm_num]
      have value : (5:ZMod 512582017)^610944=((113556572:ℕ):ZMod 512582017) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_1787694661 : Nat.Prime 1787694661 := by
  refine lucas_primality 1787694661 (2 : ZMod 1787694661) ?_ (fun q hq hd => ?_)
  · rw [show 1787694661-1=1787694660 by norm_num]
    reduce_mod_char
  · have e : 1787694661-1 = [2^2, 3^2, 5^1, 821^1, 12097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/2=893847330 by norm_num]
      have value : (2:ZMod 1787694661)^893847330=((1787694660:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/3=595898220 by norm_num]
      have value : (2:ZMod 1787694661)^595898220=((235030009:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/5=357538932 by norm_num]
      have value : (2:ZMod 1787694661)^357538932=((589279442:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/821=2177460 by norm_num]
      have value : (2:ZMod 1787694661)^2177460=((707938839:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1787694661-1)/12097=147780 by norm_num]
      have value : (2:ZMod 1787694661)^147780=((1015194004:ℕ):ZMod 1787694661) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_2029707821 : Nat.Prime 2029707821 := by
  refine lucas_primality 2029707821 (2 : ZMod 2029707821) ?_ (fun q hq hd => ?_)
  · rw [show 2029707821-1=2029707820 by norm_num]
    reduce_mod_char
  · have e : 2029707821-1 = [2^2, 5^1, 7^1, 14497913^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/2=1014853910 by norm_num]
      have value : (2:ZMod 2029707821)^1014853910=((2029707820:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/5=405941564 by norm_num]
      have value : (2:ZMod 2029707821)^405941564=((975232997:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/7=289958260 by norm_num]
      have value : (2:ZMod 2029707821)^289958260=((1950990034:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_14497913).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2029707821-1)/14497913=140 by norm_num]
      have value : (2:ZMod 2029707821)^140=((803881339:ℕ):ZMod 2029707821) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_4455371213 : Nat.Prime 4455371213 := by
  refine lucas_primality 4455371213 (2 : ZMod 4455371213) ?_ (fun q hq hd => ?_)
  · rw [show 4455371213-1=4455371212 by norm_num]
    reduce_mod_char
  · have e : 4455371213-1 = [2^2, 31^1, 43^1, 835591^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/2=2227685606 by norm_num]
      have value : (2:ZMod 4455371213)^2227685606=((4455371212:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/31=143721652 by norm_num]
      have value : (2:ZMod 4455371213)^143721652=((219435022:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/43=103613284 by norm_num]
      have value : (2:ZMod 4455371213)^103613284=((545498021:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4455371213-1)/835591=5332 by norm_num]
      have value : (2:ZMod 4455371213)^5332=((273367685:ℕ):ZMod 4455371213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_5990268049 : Nat.Prime 5990268049 := by
  refine lucas_primality 5990268049 (7 : ZMod 5990268049) ?_ (fun q hq hd => ?_)
  · rw [show 5990268049-1=5990268048 by norm_num]
    reduce_mod_char
  · have e : 5990268049-1 = [2^4, 3^1, 823^1, 151637^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/2=2995134024 by norm_num]
      have value : (7:ZMod 5990268049)^2995134024=((5990268048:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/3=1996756016 by norm_num]
      have value : (7:ZMod 5990268049)^1996756016=((786091013:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/823=7278576 by norm_num]
      have value : (7:ZMod 5990268049)^7278576=((4127813601:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (5990268049-1)/151637=39504 by norm_num]
      have value : (7:ZMod 5990268049)^39504=((5513629847:ℕ):ZMod 5990268049) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_8910742427 : Nat.Prime 8910742427 := by
  refine lucas_primality 8910742427 (2 : ZMod 8910742427) ?_ (fun q hq hd => ?_)
  · rw [show 8910742427-1=8910742426 by norm_num]
    reduce_mod_char
  · have e : 8910742427-1 = [2^1, 4455371213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8910742427-1)/2=4455371213 by norm_num]
      have value : (2:ZMod 8910742427)^4455371213=((8910742426:ℕ):ZMod 8910742427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4455371213).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (8910742427-1)/4455371213=2 by norm_num]
      have value : (2:ZMod 8910742427)^2=((4:ℕ):ZMod 8910742427) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_11334734869 : Nat.Prime 11334734869 := by
  refine lucas_primality 11334734869 (6 : ZMod 11334734869) ?_ (fun q hq hd => ?_)
  · rw [show 11334734869-1=11334734868 by norm_num]
    reduce_mod_char
  · have e : 11334734869-1 = [2^2, 3^1, 41^1, 23038079^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/2=5667367434 by norm_num]
      have value : (6:ZMod 11334734869)^5667367434=((11334734868:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/3=3778244956 by norm_num]
      have value : (6:ZMod 11334734869)^3778244956=((920704667:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/41=276456948 by norm_num]
      have value : (6:ZMod 11334734869)^276456948=((4411710662:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_23038079).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11334734869-1)/23038079=492 by norm_num]
      have value : (6:ZMod 11334734869)^492=((1297916240:ℕ):ZMod 11334734869) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_15860855377 : Nat.Prime 15860855377 := by
  refine lucas_primality 15860855377 (5 : ZMod 15860855377) ?_ (fun q hq hd => ?_)
  · rw [show 15860855377-1=15860855376 by norm_num]
    reduce_mod_char
  · have e : 15860855377-1 = [2^4, 3^3, 31^1, 47^1, 113^1, 223^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/2=7930427688 by norm_num]
      have value : (5:ZMod 15860855377)^7930427688=((15860855376:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/3=5286951792 by norm_num]
      have value : (5:ZMod 15860855377)^5286951792=((2117428624:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/31=511640496 by norm_num]
      have value : (5:ZMod 15860855377)^511640496=((3971044906:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/47=337465008 by norm_num]
      have value : (5:ZMod 15860855377)^337465008=((8173191953:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/113=140361552 by norm_num]
      have value : (5:ZMod 15860855377)^140361552=((7581321688:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (15860855377-1)/223=71124912 by norm_num]
      have value : (5:ZMod 15860855377)^71124912=((14371368230:ℕ):ZMod 15860855377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_17486154857 : Nat.Prime 17486154857 := by
  refine lucas_primality 17486154857 (3 : ZMod 17486154857) ?_ (fun q hq hd => ?_)
  · rw [show 17486154857-1=17486154856 by norm_num]
    reduce_mod_char
  · have e : 17486154857-1 = [2^3, 47^1, 107^1, 149^1, 2917^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/2=8743077428 by norm_num]
      have value : (3:ZMod 17486154857)^8743077428=((17486154856:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/47=372045848 by norm_num]
      have value : (3:ZMod 17486154857)^372045848=((6416204430:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/107=163422008 by norm_num]
      have value : (3:ZMod 17486154857)^163422008=((6791717397:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/149=117356744 by norm_num]
      have value : (3:ZMod 17486154857)^117356744=((4451138984:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (17486154857-1)/2917=5994568 by norm_num]
      have value : (3:ZMod 17486154857)^5994568=((3321656614:ℕ):ZMod 17486154857) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_18665304907 : Nat.Prime 18665304907 := by
  refine lucas_primality 18665304907 (7 : ZMod 18665304907) ?_ (fun q hq hd => ?_)
  · rw [show 18665304907-1=18665304906 by norm_num]
    reduce_mod_char
  · have e : 18665304907-1 = [2^1, 3^1, 313^1, 9938927^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/2=9332652453 by norm_num]
      have value : (7:ZMod 18665304907)^9332652453=((18665304906:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/3=6221768302 by norm_num]
      have value : (7:ZMod 18665304907)^6221768302=((6543925514:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/313=59633562 by norm_num]
      have value : (7:ZMod 18665304907)^59633562=((5119078097:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_9938927).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (18665304907-1)/9938927=1878 by norm_num]
      have value : (7:ZMod 18665304907)^1878=((14205126448:ℕ):ZMod 18665304907) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_31721710753 : Nat.Prime 31721710753 := by
  refine lucas_primality 31721710753 (5 : ZMod 31721710753) ?_ (fun q hq hd => ?_)
  · rw [show 31721710753-1=31721710752 by norm_num]
    reduce_mod_char
  · have e : 31721710753-1 = [2^5, 3^3, 31^1, 47^1, 113^1, 223^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/2=15860855376 by norm_num]
      have value : (5:ZMod 31721710753)^15860855376=((31721710752:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/3=10573903584 by norm_num]
      have value : (5:ZMod 31721710753)^10573903584=((8778378275:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/31=1023280992 by norm_num]
      have value : (5:ZMod 31721710753)^1023280992=((24733124263:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/47=674930016 by norm_num]
      have value : (5:ZMod 31721710753)^674930016=((30704902850:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/113=280723104 by norm_num]
      have value : (5:ZMod 31721710753)^280723104=((30972486433:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (31721710753-1)/223=142249824 by norm_num]
      have value : (5:ZMod 31721710753)^142249824=((25449439885:ℕ):ZMod 31721710753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_125789584859 : Nat.Prime 125789584859 := by
  refine lucas_primality 125789584859 (2 : ZMod 125789584859) ?_ (fun q hq hd => ?_)
  · rw [show 125789584859-1=125789584858 by norm_num]
    reduce_mod_char
  · have e : 125789584859-1 = [2^1, 7^1, 59^1, 89^1, 1711097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/2=62894792429 by norm_num]
      have value : (2:ZMod 125789584859)^62894792429=((125789584858:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/7=17969940694 by norm_num]
      have value : (2:ZMod 125789584859)^17969940694=((100522761488:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/59=2132026862 by norm_num]
      have value : (2:ZMod 125789584859)^2132026862=((112558085153:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/89=1413366122 by norm_num]
      have value : (2:ZMod 125789584859)^1413366122=((13262115331:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (125789584859-1)/1711097=73514 by norm_num]
      have value : (2:ZMod 125789584859)^73514=((5544433284:ℕ):ZMod 125789584859) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_225491573521 : Nat.Prime 225491573521 := by
  refine lucas_primality 225491573521 (13 : ZMod 225491573521) ?_ (fun q hq hd => ?_)
  · rw [show 225491573521-1=225491573520 by norm_num]
    reduce_mod_char
  · have e : 225491573521-1 = [2^4, 3^3, 5^1, 2441^1, 42767^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/2=112745786760 by norm_num]
      have value : (13:ZMod 225491573521)^112745786760=((225491573520:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/3=75163857840 by norm_num]
      have value : (13:ZMod 225491573521)^75163857840=((36269478009:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/5=45098314704 by norm_num]
      have value : (13:ZMod 225491573521)^45098314704=((153025726398:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/2441=92376720 by norm_num]
      have value : (13:ZMod 225491573521)^92376720=((61076763625:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (225491573521-1)/42767=5272560 by norm_num]
      have value : (13:ZMod 225491573521)^5272560=((139337709991:ℕ):ZMod 225491573521) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_251579169719 : Nat.Prime 251579169719 := by
  refine lucas_primality 251579169719 (11 : ZMod 251579169719) ?_ (fun q hq hd => ?_)
  · rw [show 251579169719-1=251579169718 by norm_num]
    reduce_mod_char
  · have e : 251579169719-1 = [2^1, 125789584859^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (251579169719-1)/2=125789584859 by norm_num]
      have value : (11:ZMod 251579169719)^125789584859=((251579169718:ℕ):ZMod 251579169719) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_125789584859).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (251579169719-1)/125789584859=2 by norm_num]
      have value : (11:ZMod 251579169719)^2=((121:ℕ):ZMod 251579169719) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_988430505497 : Nat.Prime 988430505497 := by
  refine lucas_primality 988430505497 (5 : ZMod 988430505497) ?_ (fun q hq hd => ?_)
  · rw [show 988430505497-1=988430505496 by norm_num]
    reduce_mod_char
  · have e : 988430505497-1 = [2^3, 7^1, 19^1, 31^1, 137^1, 218737^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/2=494215252748 by norm_num]
      have value : (5:ZMod 988430505497)^494215252748=((988430505496:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/7=141204357928 by norm_num]
      have value : (5:ZMod 988430505497)^141204357928=((607050816939:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/19=52022658184 by norm_num]
      have value : (5:ZMod 988430505497)^52022658184=((701556133552:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/31=31884855016 by norm_num]
      have value : (5:ZMod 988430505497)^31884855016=((949880990925:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/137=7214821208 by norm_num]
      have value : (5:ZMod 988430505497)^7214821208=((168404418794:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (988430505497-1)/218737=4518808 by norm_num]
      have value : (5:ZMod 988430505497)^4518808=((5803697866:ℕ):ZMod 988430505497) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_2502717238097 : Nat.Prime 2502717238097 := by
  refine lucas_primality 2502717238097 (3 : ZMod 2502717238097) ?_ (fun q hq hd => ?_)
  · rw [show 2502717238097-1=2502717238096 by norm_num]
    reduce_mod_char
  · have e : 2502717238097-1 = [2^4, 41^1, 157^1, 24300113^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/2=1251358619048 by norm_num]
      have value : (3:ZMod 2502717238097)^1251358619048=((2502717238096:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/41=61041883856 by norm_num]
      have value : (3:ZMod 2502717238097)^61041883856=((80522713214:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/157=15940874128 by norm_num]
      have value : (3:ZMod 2502717238097)^15940874128=((1294690095836:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_24300113).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2502717238097-1)/24300113=102992 by norm_num]
      have value : (3:ZMod 2502717238097)^102992=((2054253513511:ℕ):ZMod 2502717238097) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_7518505459159 : Nat.Prime 7518505459159 := by
  refine lucas_primality 7518505459159 (6 : ZMod 7518505459159) ?_ (fun q hq hd => ?_)
  · rw [show 7518505459159-1=7518505459158 by norm_num]
    reduce_mod_char
  · have e : 7518505459159-1 = [2^1, 3^3, 991^1, 140496047^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/2=3759252729579 by norm_num]
      have value : (6:ZMod 7518505459159)^3759252729579=((7518505459158:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/3=2506168486386 by norm_num]
      have value : (6:ZMod 7518505459159)^2506168486386=((5862764589637:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/991=7586786538 by norm_num]
      have value : (6:ZMod 7518505459159)^7586786538=((6102395780132:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_140496047).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7518505459159-1)/140496047=53514 by norm_num]
      have value : (6:ZMod 7518505459159)^53514=((5169363441868:ℕ):ZMod 7518505459159) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_10867807799213 : Nat.Prime 10867807799213 := by
  refine lucas_primality 10867807799213 (2 : ZMod 10867807799213) ?_ (fun q hq hd => ?_)
  · rw [show 10867807799213-1=10867807799212 by norm_num]
    reduce_mod_char
  · have e : 10867807799213-1 = [2^2, 7^1, 13^1, 83^1, 359718251^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/2=5433903899606 by norm_num]
      have value : (2:ZMod 10867807799213)^5433903899606=((10867807799212:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/7=1552543971316 by norm_num]
      have value : (2:ZMod 10867807799213)^1552543971316=((1923865733676:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/13=835985215324 by norm_num]
      have value : (2:ZMod 10867807799213)^835985215324=((205934722877:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/83=130937443364 by norm_num]
      have value : (2:ZMod 10867807799213)^130937443364=((3074037913363:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_359718251).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (10867807799213-1)/359718251=30212 by norm_num]
      have value : (2:ZMod 10867807799213)^30212=((1012557671239:ℕ):ZMod 10867807799213) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_11833795394797 : Nat.Prime 11833795394797 := by
  refine lucas_primality 11833795394797 (2 : ZMod 11833795394797) ?_ (fun q hq hd => ?_)
  · rw [show 11833795394797-1=11833795394796 by norm_num]
    reduce_mod_char
  · have e : 11833795394797-1 = [2^2, 3^1, 23^1, 31^1, 97^1, 14258753^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/2=5916897697398 by norm_num]
      have value : (2:ZMod 11833795394797)^5916897697398=((11833795394796:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/3=3944598464932 by norm_num]
      have value : (2:ZMod 11833795394797)^3944598464932=((10682752129026:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/23=514512843252 by norm_num]
      have value : (2:ZMod 11833795394797)^514512843252=((8562951035788:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/31=381735335316 by norm_num]
      have value : (2:ZMod 11833795394797)^381735335316=((11321895605408:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/97=121997890668 by norm_num]
      have value : (2:ZMod 11833795394797)^121997890668=((8973366816926:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_14258753).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11833795394797-1)/14258753=829932 by norm_num]
      have value : (2:ZMod 11833795394797)^829932=((6456088428052:ℕ):ZMod 11833795394797) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_71002772368783 : Nat.Prime 71002772368783 := by
  refine lucas_primality 71002772368783 (3 : ZMod 71002772368783) ?_ (fun q hq hd => ?_)
  · rw [show 71002772368783-1=71002772368782 by norm_num]
    reduce_mod_char
  · have e : 71002772368783-1 = [2^1, 3^1, 11833795394797^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71002772368783-1)/2=35501386184391 by norm_num]
      have value : (3:ZMod 71002772368783)^35501386184391=((71002772368782:ℕ):ZMod 71002772368783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71002772368783-1)/3=23667590789594 by norm_num]
      have value : (3:ZMod 71002772368783)^23667590789594=((38069556520403:ℕ):ZMod 71002772368783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11833795394797).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (71002772368783-1)/11833795394797=6 by norm_num]
      have value : (3:ZMod 71002772368783)^6=((729:ℕ):ZMod 71002772368783) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_101261676940429 : Nat.Prime 101261676940429 := by
  refine lucas_primality 101261676940429 (7 : ZMod 101261676940429) ?_ (fun q hq hd => ?_)
  · rw [show 101261676940429-1=101261676940428 by norm_num]
    reduce_mod_char
  · have e : 101261676940429-1 = [2^2, 3^1, 947^1, 8910742427^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/2=50630838470214 by norm_num]
      have value : (7:ZMod 101261676940429)^50630838470214=((101261676940428:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/3=33753892313476 by norm_num]
      have value : (7:ZMod 101261676940429)^33753892313476=((53781058953362:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/947=106928909124 by norm_num]
      have value : (7:ZMod 101261676940429)^106928909124=((11923305193456:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8910742427).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (101261676940429-1)/8910742427=11364 by norm_num]
      have value : (7:ZMod 101261676940429)^11364=((90613725557919:ℕ):ZMod 101261676940429) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_282563002779539 : Nat.Prime 282563002779539 := by
  refine lucas_primality 282563002779539 (2 : ZMod 282563002779539) ?_ (fun q hq hd => ?_)
  · rw [show 282563002779539-1=282563002779538 by norm_num]
    reduce_mod_char
  · have e : 282563002779539-1 = [2^1, 13^1, 10867807799213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (282563002779539-1)/2=141281501389769 by norm_num]
      have value : (2:ZMod 282563002779539)^141281501389769=((282563002779538:ℕ):ZMod 282563002779539) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (282563002779539-1)/13=21735615598426 by norm_num]
      have value : (2:ZMod 282563002779539)^21735615598426=((260593270709779:ℕ):ZMod 282563002779539) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_10867807799213).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (282563002779539-1)/10867807799213=26 by norm_num]
      have value : (2:ZMod 282563002779539)^26=((67108864:ℕ):ZMod 282563002779539) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_710027723687831 : Nat.Prime 710027723687831 := by
  refine lucas_primality 710027723687831 (19 : ZMod 710027723687831) ?_ (fun q hq hd => ?_)
  · rw [show 710027723687831-1=710027723687830 by norm_num]
    reduce_mod_char
  · have e : 710027723687831-1 = [2^1, 5^1, 71002772368783^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710027723687831-1)/2=355013861843915 by norm_num]
      have value : (19:ZMod 710027723687831)^355013861843915=((710027723687830:ℕ):ZMod 710027723687831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710027723687831-1)/5=142005544737566 by norm_num]
      have value : (19:ZMod 710027723687831)^142005544737566=((112595482395476:ℕ):ZMod 710027723687831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_71002772368783).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710027723687831-1)/71002772368783=10 by norm_num]
      have value : (19:ZMod 710027723687831)^10=((6131066257801:ℕ):ZMod 710027723687831) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_1885986534852911 : Nat.Prime 1885986534852911 := by
  refine lucas_primality 1885986534852911 (17 : ZMod 1885986534852911) ?_ (fun q hq hd => ?_)
  · rw [show 1885986534852911-1=1885986534852910 by norm_num]
    reduce_mod_char
  · have e : 1885986534852911-1 = [2^1, 5^1, 7^1, 2377^1, 11334734869^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/2=942993267426455 by norm_num]
      have value : (17:ZMod 1885986534852911)^942993267426455=((1885986534852910:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/5=377197306970582 by norm_num]
      have value : (17:ZMod 1885986534852911)^377197306970582=((837593386184058:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/7=269426647836130 by norm_num]
      have value : (17:ZMod 1885986534852911)^269426647836130=((857592160233207:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/2377=793431440830 by norm_num]
      have value : (17:ZMod 1885986534852911)^793431440830=((842333690571662:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_11334734869).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (1885986534852911-1)/11334734869=166390 by norm_num]
      have value : (17:ZMod 1885986534852911)^166390=((909402582766190:ℕ):ZMod 1885986534852911) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_3153423720002221 : Nat.Prime 3153423720002221 := by
  refine lucas_primality 3153423720002221 (6 : ZMod 3153423720002221) ?_ (fun q hq hd => ?_)
  · rw [show 3153423720002221-1=3153423720002220 by norm_num]
    reduce_mod_char
  · have e : 3153423720002221-1 = [2^2, 3^2, 5^1, 7^1, 2502717238097^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/2=1576711860001110 by norm_num]
      have value : (6:ZMod 3153423720002221)^1576711860001110=((3153423720002220:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/3=1051141240000740 by norm_num]
      have value : (6:ZMod 3153423720002221)^1051141240000740=((1325441081555847:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/5=630684744000444 by norm_num]
      have value : (6:ZMod 3153423720002221)^630684744000444=((1073715408987095:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/7=450489102857460 by norm_num]
      have value : (6:ZMod 3153423720002221)^450489102857460=((2473996788778043:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2502717238097).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3153423720002221-1)/2502717238097=1260 by norm_num]
      have value : (6:ZMod 3153423720002221)^1260=((215108999460189:ℕ):ZMod 3153423720002221) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_6922967260500989 : Nat.Prime 6922967260500989 := by
  refine lucas_primality 6922967260500989 (2 : ZMod 6922967260500989) ?_ (fun q hq hd => ?_)
  · rw [show 6922967260500989-1=6922967260500988 by norm_num]
    reduce_mod_char
  · have e : 6922967260500989-1 = [2^2, 17^1, 103^1, 988430505497^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/2=3461483630250494 by norm_num]
      have value : (2:ZMod 6922967260500989)^3461483630250494=((6922967260500988:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/17=407233368264764 by norm_num]
      have value : (2:ZMod 6922967260500989)^407233368264764=((4660507149117380:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/103=67213274373796 by norm_num]
      have value : (2:ZMod 6922967260500989)^67213274373796=((6549880617294348:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_988430505497).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (6922967260500989-1)/988430505497=7004 by norm_num]
      have value : (2:ZMod 6922967260500989)^7004=((6824435197586322:ℕ):ZMod 6922967260500989) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_13265451714546481 : Nat.Prime 13265451714546481 := by
  refine lucas_primality 13265451714546481 (11 : ZMod 13265451714546481) ?_ (fun q hq hd => ?_)
  · rw [show 13265451714546481-1=13265451714546480 by norm_num]
    reduce_mod_char
  · have e : 13265451714546481-1 = [2^4, 3^1, 5^1, 29^1, 673^1, 971^1, 2916611^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/2=6632725857273240 by norm_num]
      have value : (11:ZMod 13265451714546481)^6632725857273240=((13265451714546480:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/3=4421817238182160 by norm_num]
      have value : (11:ZMod 13265451714546481)^4421817238182160=((4575877242515310:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/5=2653090342909296 by norm_num]
      have value : (11:ZMod 13265451714546481)^2653090342909296=((1074909687008723:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/29=457429369467120 by norm_num]
      have value : (11:ZMod 13265451714546481)^457429369467120=((671476915401165:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/673=19710923795760 by norm_num]
      have value : (11:ZMod 13265451714546481)^19710923795760=((8917453569349750:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/971=13661639252880 by norm_num]
      have value : (11:ZMod 13265451714546481)^13661639252880=((12320343175013818:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2916611).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (13265451714546481-1)/2916611=4548241680 by norm_num]
      have value : (11:ZMod 13265451714546481)^4548241680=((111697407125944:ℕ):ZMod 13265451714546481) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_152623520554541809 : Nat.Prime 152623520554541809 := by
  refine lucas_primality 152623520554541809 (14 : ZMod 152623520554541809) ?_ (fun q hq hd => ?_)
  · rw [show 152623520554541809-1=152623520554541808 by norm_num]
    reduce_mod_char
  · have e : 152623520554541809-1 = [2^4, 3^1, 59^1, 239^1, 225491573521^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/2=76311760277270904 by norm_num]
      have value : (14:ZMod 152623520554541809)^76311760277270904=((152623520554541808:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/3=50874506851513936 by norm_num]
      have value : (14:ZMod 152623520554541809)^50874506851513936=((96225575029225174:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/59=2586839331432912 by norm_num]
      have value : (14:ZMod 152623520554541809)^2586839331432912=((46189486992703355:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/239=638592136211472 by norm_num]
      have value : (14:ZMod 152623520554541809)^638592136211472=((92507599636366726:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_225491573521).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (152623520554541809-1)/225491573521=676848 by norm_num]
      have value : (14:ZMod 152623520554541809)^676848=((144618011145632265:ℕ):ZMod 152623520554541809) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_206733369457461525175307 : Nat.Prime 206733369457461525175307 := by
  refine lucas_primality 206733369457461525175307 (2 : ZMod 206733369457461525175307) ?_ (fun q hq hd => ?_)
  · rw [show 206733369457461525175307-1=206733369457461525175306 by norm_num]
    reduce_mod_char
  · have e : 206733369457461525175307-1 = [2^1, 29^1, 1130317^1, 3153423720002221^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/2=103366684728730762587653 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^103366684728730762587653=((206733369457461525175306:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/29=7128736877843500868114 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^7128736877843500868114=((13350612645916037715185:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/1130317=182898575760128818 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^182898575760128818=((174729992805192543460792:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3153423720002221).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (206733369457461525175307-1)/3153423720002221=65558386 by norm_num]
      have value : (2:ZMod 206733369457461525175307)^65558386=((168885580668345049359279:ℕ):ZMod 206733369457461525175307) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_336875865289745114351203 : Nat.Prime 336875865289745114351203 := by
  refine lucas_primality 336875865289745114351203 (2 : ZMod 336875865289745114351203) ?_ (fun q hq hd => ?_)
  · rw [show 336875865289745114351203-1=336875865289745114351202 by norm_num]
    reduce_mod_char
  · have e : 336875865289745114351203-1 = [2^1, 3^1, 8110103^1, 6922967260500989^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/2=168437932644872557175601 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^168437932644872557175601=((336875865289745114351202:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/3=112291955096581704783734 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^112291955096581704783734=((124050017090147731245679:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_8110103).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/8110103=41537803563005934 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^41537803563005934=((223559944699325037354633:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6922967260500989).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (336875865289745114351203-1)/6922967260500989=48660618 by norm_num]
      have value : (2:ZMod 336875865289745114351203)^48660618=((243850013614055342409762:ℕ):ZMod 336875865289745114351203) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_4042510383476941372214437 : Nat.Prime 4042510383476941372214437 := by
  refine lucas_primality 4042510383476941372214437 (2 : ZMod 4042510383476941372214437) ?_ (fun q hq hd => ?_)
  · rw [show 4042510383476941372214437-1=4042510383476941372214436 by norm_num]
    reduce_mod_char
  · have e : 4042510383476941372214437-1 = [2^2, 3^1, 336875865289745114351203^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4042510383476941372214437-1)/2=2021255191738470686107218 by norm_num]
      have value : (2:ZMod 4042510383476941372214437)^2021255191738470686107218=((4042510383476941372214436:ℕ):ZMod 4042510383476941372214437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4042510383476941372214437-1)/3=1347503461158980457404812 by norm_num]
      have value : (2:ZMod 4042510383476941372214437)^1347503461158980457404812=((161657069419683251093169:ℕ):ZMod 4042510383476941372214437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_336875865289745114351203).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4042510383476941372214437-1)/336875865289745114351203=12 by norm_num]
      have value : (2:ZMod 4042510383476941372214437)^12=((4096:ℕ):ZMod 4042510383476941372214437) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_457175426804029621848027407 : Nat.Prime 457175426804029621848027407 := by
  refine lucas_primality 457175426804029621848027407 (5 : ZMod 457175426804029621848027407) ?_ (fun q hq hd => ?_)
  · rw [show 457175426804029621848027407-1=457175426804029621848027406 by norm_num]
    reduce_mod_char
  · have e : 457175426804029621848027407-1 = [2^1, 7^2, 11^2, 253243^1, 75006769^1, 2029707821^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/2=228587713402014810924013703 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^228587713402014810924013703=((457175426804029621848027406:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/7=65310775257718517406861058 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^65310775257718517406861058=((363700737122978555431805653:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/11=41561402436729965622547946 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^41561402436729965622547946=((377279129512084438179886262:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/253243=1805283568762136058442 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^1805283568762136058442=((393338311512991354158094064:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_75006769).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/75006769=6095122252286718574 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^6095122252286718574=((406112213960302704045531984:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_2029707821).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (457175426804029621848027407-1)/2029707821=225241989055738886 by norm_num]
      have value : (5:ZMod 457175426804029621848027407)^225241989055738886=((143327113832850753657754946:ℕ):ZMod 457175426804029621848027407) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_710869656325839108215795411 : Nat.Prime 710869656325839108215795411 := by
  refine lucas_primality 710869656325839108215795411 (2 : ZMod 710869656325839108215795411) ?_ (fun q hq hd => ?_)
  · rw [show 710869656325839108215795411-1=710869656325839108215795410 by norm_num]
    reduce_mod_char
  · have e : 710869656325839108215795411-1 = [2^1, 5^1, 251579169719^1, 282563002779539^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/2=355434828162919554107897705 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^355434828162919554107897705=((710869656325839108215795410:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/5=142173931265167821643159082 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^142173931265167821643159082=((178961051441835757229872402:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_251579169719).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/251579169719=2825630027795390 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^2825630027795390=((528320970316282994373552606:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_282563002779539).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (710869656325839108215795411-1)/282563002779539=2515791697190 by norm_num]
      have value : (2:ZMod 710869656325839108215795411)^2515791697190=((618528684897409241328485550:ℕ):ZMod 710869656325839108215795411) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_3724547819498004810820371983 : Nat.Prime 3724547819498004810820371983 := by
  refine lucas_primality 3724547819498004810820371983 (5 : ZMod 3724547819498004810820371983) ?_ (fun q hq hd => ?_)
  · rw [show 3724547819498004810820371983-1=3724547819498004810820371982 by norm_num]
    reduce_mod_char
  · have e : 3724547819498004810820371983-1 = [2^1, 7^2, 107077^1, 188197^1, 1885986534852911^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/2=1862273909749002405410185991 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^1862273909749002405410185991=((3724547819498004810820371982:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/7=532078259928286401545767426 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^532078259928286401545767426=((3313360362954011907244615754:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/107077=34783826774171902563766 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^34783826774171902563766=((1364848441314307017925450030:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/188197=19790686458859624812406 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^19790686458859624812406=((3379684074660070703483992108:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_1885986534852911).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (3724547819498004810820371983-1)/1885986534852911=1974853876562 by norm_num]
      have value : (5:ZMod 3724547819498004810820371983)^1974853876562=((3199612736320507742047880933:ℕ):ZMod 3724547819498004810820371983) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_46057758335912327490604719941779 : Nat.Prime 46057758335912327490604719941779 := by
  refine lucas_primality 46057758335912327490604719941779 (3 : ZMod 46057758335912327490604719941779) ?_ (fun q hq hd => ?_)
  · rw [show 46057758335912327490604719941779-1=46057758335912327490604719941778 by norm_num]
    reduce_mod_char
  · have e : 46057758335912327490604719941779-1 = [2^1, 3^3, 229^1, 3724547819498004810820371983^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/2=23028879167956163745302359970889 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^23028879167956163745302359970889=((46057758335912327490604719941778:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/3=15352586111970775830201573313926 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^15352586111970775830201573313926=((4320425685036115624921016336145:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/229=201125582252892259784300087082 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^201125582252892259784300087082=((14525769344447398208132941968318:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_3724547819498004810820371983).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (46057758335912327490604719941779-1)/3724547819498004810820371983=12366 by norm_num]
      have value : (3:ZMod 46057758335912327490604719941779)^12366=((41566848374408139241766418501803:ℕ):ZMod 46057758335912327490604719941779) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_7465501948118706854066491869052409 : Nat.Prime 7465501948118706854066491869052409 := by
  refine lucas_primality 7465501948118706854066491869052409 (6 : ZMod 7465501948118706854066491869052409) ?_ (fun q hq hd => ?_)
  · rw [show 7465501948118706854066491869052409-1=7465501948118706854066491869052408 by norm_num]
    reduce_mod_char
  · have e : 7465501948118706854066491869052409-1 = [2^3, 227^1, 5783^1, 710869656325839108215795411^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/2=3732750974059353427033245934526204 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^3732750974059353427033245934526204=((7465501948118706854066491869052408:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/227=32887673780258620502495558894504 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^32887673780258620502495558894504=((356150298698545228672887053042738:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/5783=1290939295887723820519884466376 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^1290939295887723820519884466376=((5466041416490651183340624717972845:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_710869656325839108215795411).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (7465501948118706854066491869052409-1)/710869656325839108215795411=10501928 by norm_num]
      have value : (6:ZMod 7465501948118706854066491869052409)^10501928=((2599103023470383342417736305729481:ℕ):ZMod 7465501948118706854066491869052409) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_2137413706128446325775080043858046917 : Nat.Prime 2137413706128446325775080043858046917 := by
  refine lucas_primality 2137413706128446325775080043858046917 (2 : ZMod 2137413706128446325775080043858046917) ?_ (fun q hq hd => ?_)
  · rw [show 2137413706128446325775080043858046917-1=2137413706128446325775080043858046916 by norm_num]
    reduce_mod_char
  · have e : 2137413706128446325775080043858046917-1 = [2^2, 3^1, 47^1, 929^1, 8923^1, 457175426804029621848027407^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/2=1068706853064223162887540021929023458 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^1068706853064223162887540021929023458=((2137413706128446325775080043858046916:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/3=712471235376148775258360014619348972 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^712471235376148775258360014619348972=((1367909082827794555231355706466643988:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/47=45476887364435028207980426465064828 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^45476887364435028207980426465064828=((1115964714352740438894554494530375700:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/929=2300768252022008962082970983700804 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^2300768252022008962082970983700804=((1564322634426538729333597289835811776:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/8923=239539807926532144545005048062092 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^239539807926532144545005048062092=((513763373770218527282341377561303725:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_457175426804029621848027407).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (2137413706128446325775080043858046917-1)/457175426804029621848027407=4675259388 by norm_num]
      have value : (2:ZMod 2137413706128446325775080043858046917)^4675259388=((750504109521660964793888346860088749:ℕ):ZMod 2137413706128446325775080043858046917) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_4900604634342047267464308107215863823 : Nat.Prime 4900604634342047267464308107215863823 := by
  refine lucas_primality 4900604634342047267464308107215863823 (3 : ZMod 4900604634342047267464308107215863823) ?_ (fun q hq hd => ?_)
  · rw [show 4900604634342047267464308107215863823-1=4900604634342047267464308107215863822 by norm_num]
    reduce_mod_char
  · have e : 4900604634342047267464308107215863823-1 = [2^1, 3^1, 653^1, 967^1, 6256741^1, 206733369457461525175307^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/2=2450302317171023633732154053607931911 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^2450302317171023633732154053607931911=((4900604634342047267464308107215863822:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/3=1633534878114015755821436035738621274 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^1633534878114015755821436035738621274=((4310813022047157877252379718741483098:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/653=7504754417062859521384851619013574 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^7504754417062859521384851619013574=((297310177897265128478072639248226594:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/967=5067843468812872044947578187400066 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^5067843468812872044947578187400066=((2034123712278514036580494702210487707:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_6256741).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/6256741=783251957263701225200836682742 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^783251957263701225200836682742=((2599464575626974632965351401039702573:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_206733369457461525175307).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (4900604634342047267464308107215863823-1)/206733369457461525175307=23704952167146 by norm_num]
      have value : (3:ZMod 4900604634342047267464308107215863823)^23704952167146=((2675621732362337921298385002575504578:ℕ):ZMod 4900604634342047267464308107215863823) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_11910917294481528189013988185708193473 : Nat.Prime 11910917294481528189013988185708193473 := by
  refine lucas_primality 11910917294481528189013988185708193473 (5 : ZMod 11910917294481528189013988185708193473) ?_ (fun q hq hd => ?_)
  · rw [show 11910917294481528189013988185708193473-1=11910917294481528189013988185708193472 by norm_num]
    reduce_mod_char
  · have e : 11910917294481528189013988185708193473-1 = [2^6, 3^1, 211^1, 72729463^1, 4042510383476941372214437^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/2=5955458647240764094506994092854096736 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^5955458647240764094506994092854096736=((11910917294481528189013988185708193472:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/3=3970305764827176063004662728569397824 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^3970305764827176063004662728569397824=((578856783609304613415478176831703251:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/211=56449844997542787625658711780607552 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^56449844997542787625658711780607552=((22528399544939174411840147874772641:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_72729463).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/72729463=163770180655417848871151271744 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^163770180655417848871151271744=((5449872460441825604480034157804838713:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4042510383476941372214437).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (11910917294481528189013988185708193473-1)/4042510383476941372214437=2946416005056 by norm_num]
      have value : (5:ZMod 11910917294481528189013988185708193473)^2946416005056=((3968999287801382616903833020174744913:ℕ):ZMod 11910917294481528189013988185708193473) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_49969234936079246177255016618516623377 : Nat.Prime 49969234936079246177255016618516623377 := by
  refine lucas_primality 49969234936079246177255016618516623377 (5 : ZMod 49969234936079246177255016618516623377) ?_ (fun q hq hd => ?_)
  · rw [show 49969234936079246177255016618516623377-1=49969234936079246177255016618516623376 by norm_num]
    reduce_mod_char
  · have e : 49969234936079246177255016618516623377-1 = [2^4, 3^2, 11^1, 241^1, 853^1, 11579^1, 18665304907^1, 710027723687831^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/2=24984617468039623088627508309258311688 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^24984617468039623088627508309258311688=((49969234936079246177255016618516623376:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/3=16656411645359748725751672206172207792 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^16656411645359748725751672206172207792=((23316267552897982390909124361930257615:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/11=4542657721461749652477728783501511216 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^4542657721461749652477728783501511216=((376575587104228429054734709278925781:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/241=207341223801158697830933678915006736 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^207341223801158697830933678915006736=((36226777605928897675994866050699894407:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/853=58580580229870159645082082788413392 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^58580580229870159645082082788413392=((15980212288586132115229844831426270101:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/11579=4315505219455846461460835704164144 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^4315505219455846461460835704164144=((34970971668453259434645313955051820307:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18665304907).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/18665304907=2677118599725601909625157168 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^2677118599725601909625157168=((33756491451518291071830132848873512932:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_710027723687831).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (49969234936079246177255016618516623377-1)/710027723687831=70376456114337014403696 by norm_num]
      have value : (5:ZMod 49969234936079246177255016618516623377)^70376456114337014403696=((20007473657407968694036611938605959884:ℕ):ZMod 49969234936079246177255016618516623377) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_99938469872158492354510033237033246753 : Nat.Prime 99938469872158492354510033237033246753 := by
  refine lucas_primality 99938469872158492354510033237033246753 (5 : ZMod 99938469872158492354510033237033246753) ?_ (fun q hq hd => ?_)
  · rw [show 99938469872158492354510033237033246753-1=99938469872158492354510033237033246752 by norm_num]
    reduce_mod_char
  · have e : 99938469872158492354510033237033246753-1 = [2^5, 3^2, 11^1, 241^1, 853^1, 11579^1, 18665304907^1, 710027723687831^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/2=49969234936079246177255016618516623376 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^49969234936079246177255016618516623376=((99938469872158492354510033237033246752:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/3=33312823290719497451503344412344415584 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^33312823290719497451503344412344415584=((20337159277082239858507588771198217526:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/11=9085315442923499304955457567003022432 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^9085315442923499304955457567003022432=((90938140610432195616650133696760053538:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/241=414682447602317395661867357830013472 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^414682447602317395661867357830013472=((12062353422797558920484197667772390557:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/853=117161160459740319290164165576826784 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^117161160459740319290164165576826784=((10795150963044653592892444703676043046:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/11579=8631010438911692922921671408328288 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^8631010438911692922921671408328288=((59879045111901909196974516555126021403:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18665304907).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/18665304907=5354237199451203819250314336 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^5354237199451203819250314336=((54577294813153958591067884131619517683:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_710027723687831).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (99938469872158492354510033237033246753-1)/710027723687831=140752912228674028807392 by norm_num]
      have value : (5:ZMod 99938469872158492354510033237033246753)^140752912228674028807392=((61270986538712160863909408874706953259:ℕ):ZMod 99938469872158492354510033237033246753) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_14160592749608169310105968617929382962471 : Nat.Prime 14160592749608169310105968617929382962471 := by
  refine lucas_primality 14160592749608169310105968617929382962471 (6 : ZMod 14160592749608169310105968617929382962471) ?_ (fun q hq hd => ?_)
  · rw [show 14160592749608169310105968617929382962471-1=14160592749608169310105968617929382962470 by norm_num]
    reduce_mod_char
  · have e : 14160592749608169310105968617929382962471-1 = [2^1, 3^1, 5^1, 941^1, 10891^1, 46057758335912327490604719941779^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/2=7080296374804084655052984308964691481235 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^7080296374804084655052984308964691481235=((14160592749608169310105968617929382962470:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/3=4720197583202723103368656205976460987490 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^4720197583202723103368656205976460987490=((13755157359208888286697549856118164782200:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/5=2832118549921633862021193723585876592494 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^2832118549921633862021193723585876592494=((7081805718086075023801662636068244742633:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/941=15048451381092634761005280146577452670 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^15048451381092634761005280146577452670=((1120382018579228842151579677040195310175:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/10891=1300210517822805005059771243956421170 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^1300210517822805005059771243956421170=((10094716885316441233530419491728943491905:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_46057758335912327490604719941779).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (14160592749608169310105968617929382962471-1)/46057758335912327490604719941779=307452930 by norm_num]
      have value : (6:ZMod 14160592749608169310105968617929382962471)^307452930=((9859012987467034786036676903113318047419:ℕ):ZMod 14160592749608169310105968617929382962471) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_60549436120120813277979267511260922275246059793707 : Nat.Prime 60549436120120813277979267511260922275246059793707 := by
  refine lucas_primality 60549436120120813277979267511260922275246059793707 (2 : ZMod 60549436120120813277979267511260922275246059793707) ?_ (fun q hq hd => ?_)
  · rw [show 60549436120120813277979267511260922275246059793707-1=60549436120120813277979267511260922275246059793706 by norm_num]
    reduce_mod_char
  · have e : 60549436120120813277979267511260922275246059793707-1 = [2^1, 71^1, 4679^1, 18595979^1, 4900604634342047267464308107215863823^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/2=30274718060060406638989633755630461137623029896853 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^30274718060060406638989633755630461137623029896853=((60549436120120813277979267511260922275246059793706:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/71=852808959438321313774355880440294679933043095686 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^852808959438321313774355880440294679933043095686=((11321614705251536754389107876202307405879737921329:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/4679=12940678803188889351993859267206865200950215814 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^12940678803188889351993859267206865200950215814=((1449351448148403109329958129819585919472625727423:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_18595979).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/18595979=3256049929940274361354100663980149809550014 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^3256049929940274361354100663980149809550014=((2770708205564652234587526682626856511415161978110:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_4900604634342047267464308107215863823).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (60549436120120813277979267511260922275246059793707-1)/4900604634342047267464308107215863823=12355503175222 by norm_num]
      have value : (2:ZMod 60549436120120813277979267511260922275246059793707)^12355503175222=((16663446121566579069786199425707295457248336119307:ℕ):ZMod 60549436120120813277979267511260922275246059793707) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem pr_77864943890864034301254882369931862721764026866840598708249 : Nat.Prime 77864943890864034301254882369931862721764026866840598708249 := by
  refine lucas_primality 77864943890864034301254882369931862721764026866840598708249 (7 : ZMod 77864943890864034301254882369931862721764026866840598708249) ?_ (fun q hq hd => ?_)
  · rw [show 77864943890864034301254882369931862721764026866840598708249-1=77864943890864034301254882369931862721764026866840598708248 by norm_num]
    reduce_mod_char
  · have e : 77864943890864034301254882369931862721764026866840598708249-1 = [2^3, 3^3, 857^1, 6947^1, 60549436120120813277979267511260922275246059793707^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/2=38932471945432017150627441184965931360882013433420299354124 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^38932471945432017150627441184965931360882013433420299354124=((77864943890864034301254882369931862721764026866840598708248:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/3=25954981296954678100418294123310620907254675622280199569416 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^25954981296954678100418294123310620907254675622280199569416=((5549202725406367868847571368746807127135640277446677123602:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/857=90857577468919526605898345822557599441965025515566626264 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^90857577468919526605898345822557599441965025515566626264=((31755519320037926731683931725969052225603975851517385926924:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/6947=11208427219067803987513298167544531844215348620532690184 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^11208427219067803987513298167544531844215348620532690184=((40431049043866339230350755986459196097380576340251548196744:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq pr_60549436120120813277979267511260922275246059793707).mp (hq.dvd_of_dvd_pow hqx)
      subst eq
      rw [show (77864943890864034301254882369931862721764026866840598708249-1)/60549436120120813277979267511260922275246059793707=1285973064 by norm_num]
      have value : (7:ZMod 77864943890864034301254882369931862721764026866840598708249)^1285973064=((29433572209811358933096888745049147828116614065056691603857:ℕ):ZMod 77864943890864034301254882369931862721764026866840598708249) := by
        push_cast
        reduce_mod_char
      rw [value]
      exact zmod_ne_one (by norm_num)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_809 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^809 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member305803 : 305803∈P := seed 305803 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 305803∣1+3^809).trans shift)
  have member859 : 859∈P := child 859 (by norm_num) (by decide) (outside (by decide)) 305803 member305803 (by decide +kernel)
  have member89 : 89∈P := child 89 (by norm_num) (by decide) (outside (by decide)) 305803 member305803 (by decide +kernel)
  exact (by decide : 859≠89) (unique 5 (by norm_num) (by decide) (outside (by decide)) 859 member859 89 member89 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_821 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^821 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1787694661 : 1787694661∈P := seed 1787694661 pr_1787694661 (by decide) (outside (by decide)) ((by decide +kernel : 1787694661∣1+3^821).trans shift)
  have member68757487 : 68757487∈P := child 68757487 pr_68757487 (by decide) (outside (by decide)) 1787694661 member1787694661 (by decide +kernel)
  have member186841 : 186841∈P := child 186841 (by norm_num) (by decide) (outside (by decide)) 68757487 member68757487 (by decide +kernel)
  have member103 : 103∈P := child 103 (by norm_num) (by decide) (outside (by decide)) 186841 member186841 (by decide +kernel)
  exact (by decide : 103≠1787694661) (unique 13 (by norm_num) (by decide) (outside (by decide)) 103 member103 1787694661 member1787694661 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_823 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^823 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5990268049 : 5990268049∈P := seed 5990268049 pr_5990268049 (by decide) (outside (by decide)) ((by decide +kernel : 5990268049∣1+3^823).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 5990268049 member5990268049 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_829 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^829 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member9949 : 9949∈P := seed 9949 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 9949∣1+3^829).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 9949 member9949 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_839 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^839 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member512582017 : 512582017∈P := seed 512582017 pr_512582017 (by decide) (outside (by decide)) ((by decide +kernel : 512582017∣1+3^839).trans shift)
  have member1109 : 1109∈P := child 1109 (by norm_num) (by decide) (outside (by decide)) 512582017 member512582017 (by decide +kernel)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 512582017 member512582017 (by decide +kernel)
  exact (by decide : 1109≠29) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1109 member1109 29 member29 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_844 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^844 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member11910917294481528189013988185708193473 : 11910917294481528189013988185708193473∈P := seed 11910917294481528189013988185708193473 pr_11910917294481528189013988185708193473 (by decide) (outside (by decide)) ((by decide +kernel : 11910917294481528189013988185708193473∣1+3^844).trans shift)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^844).trans shift)
  exact (by decide : 11910917294481528189013988185708193473≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 11910917294481528189013988185708193473 member11910917294481528189013988185708193473 41 member41 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_853 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^853 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member99938469872158492354510033237033246753 : 99938469872158492354510033237033246753∈P := seed 99938469872158492354510033237033246753 pr_99938469872158492354510033237033246753 (by decide) (outside (by decide)) ((by decide +kernel : 99938469872158492354510033237033246753∣1+3^853).trans shift)
  have member49969234936079246177255016618516623377 : 49969234936079246177255016618516623377∈P := child 49969234936079246177255016618516623377 pr_49969234936079246177255016618516623377 (by decide) (outside (by decide)) 99938469872158492354510033237033246753 member99938469872158492354510033237033246753 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 49969234936079246177255016618516623377 member49969234936079246177255016618516623377 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_857 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^857 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member77864943890864034301254882369931862721764026866840598708249 : 77864943890864034301254882369931862721764026866840598708249∈P := seed 77864943890864034301254882369931862721764026866840598708249 pr_77864943890864034301254882369931862721764026866840598708249 (by decide) (outside (by decide)) ((by decide +kernel : 77864943890864034301254882369931862721764026866840598708249∣1+3^857).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 77864943890864034301254882369931862721764026866840598708249 member77864943890864034301254882369931862721764026866840598708249 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_859 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^859 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member254267437 : 254267437∈P := seed 254267437 pr_254267437 (by decide) (outside (by decide)) ((by decide +kernel : 254267437∣1+3^859).trans shift)
  have member733 : 733∈P := child 733 (by norm_num) (by decide) (outside (by decide)) 254267437 member254267437 (by decide +kernel)
  have member367 : 367∈P := child 367 (by norm_num) (by decide) (outside (by decide)) 733 member733 (by decide +kernel)
  exact (by decide : 367≠254267437) (unique 23 (by norm_num) (by decide) (outside (by decide)) 367 member367 254267437 member254267437 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_863 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^863 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5179 : 5179∈P := seed 5179 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5179∣1+3^863).trans shift)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 5179 member5179 (by decide +kernel)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 (by decide +kernel)
  exact (by decide : 19≠5179) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 5179 member5179 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_881 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^881 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member121579 : 121579∈P := seed 121579 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 121579∣1+3^881).trans shift)
  have member6079 : 6079∈P := child 6079 (by norm_num) (by decide) (outside (by decide)) 121579 member121579 (by decide +kernel)
  exact (by decide : 6079≠121579) (unique 5 (by norm_num) (by decide) (outside (by decide)) 6079 member6079 121579 member121579 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_883 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^883 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member498013 : 498013∈P := seed 498013 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 498013∣1+3^883).trans shift)
  have member22637 : 22637∈P := child 22637 (by norm_num) (by decide) (outside (by decide)) 498013 member498013 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 22637 member22637 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_887 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^887 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5323 : 5323∈P := seed 5323 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5323∣1+3^887).trans shift)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 5323 member5323 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_892 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^892 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member31721710753 : 31721710753∈P := seed 31721710753 pr_31721710753 (by decide) (outside (by decide)) ((by decide +kernel : 31721710753∣1+3^892).trans shift)
  have member15860855377 : 15860855377∈P := child 15860855377 pr_15860855377 (by decide) (outside (by decide)) 31721710753 member31721710753 (by decide +kernel)
  have member259733 : 259733∈P := child 259733 (by norm_num) (by decide) (outside (by decide)) 15860855377 member15860855377 (by decide +kernel)
  have member73 : 73∈P := child 73 (by norm_num) (by decide) (outside (by decide)) 259733 member259733 (by decide +kernel)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 73 member73 (by decide +kernel)
  exact (by decide : 37≠15860855377) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 15860855377 member15860855377 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_907 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^907 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member100377691 : 100377691∈P := seed 100377691 pr_100377691 (by decide) (outside (by decide)) ((by decide +kernel : 100377691∣1+3^907).trans shift)
  have member25094423 : 25094423∈P := child 25094423 pr_25094423 (by decide) (outside (by decide)) 100377691 member100377691 (by decide +kernel)
  exact square 61 (by norm_num) (by decide) (outside (by decide)) 25094423 member25094423 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_908 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^908 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7465501948118706854066491869052409 : 7465501948118706854066491869052409∈P := seed 7465501948118706854066491869052409 pr_7465501948118706854066491869052409 (by decide) (outside (by decide)) ((by decide +kernel : 7465501948118706854066491869052409∣1+3^908).trans shift)
  have member23609 : 23609∈P := seed 23609 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 23609∣1+3^908).trans shift)
  exact (by decide : 7465501948118706854066491869052409≠23609) (unique 5 (by norm_num) (by decide) (outside (by decide)) 7465501948118706854066491869052409 member7465501948118706854066491869052409 23609 member23609 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_911 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^911 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member32797 : 32797∈P := seed 32797 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 32797∣1+3^911).trans shift)
  exact square 23 (by norm_num) (by decide) (outside (by decide)) 32797 member32797 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_916 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^916 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member108089 : 108089∈P := seed 108089 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 108089∣1+3^916).trans shift)
  have member1201 : 1201∈P := child 1201 (by norm_num) (by decide) (outside (by decide)) 108089 member108089 (by decide +kernel)
  have member601 : 601∈P := child 601 (by norm_num) (by decide) (outside (by decide)) 1201 member1201 (by decide +kernel)
  have member41 : 41∈P := seed 41 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 41∣1+3^916).trans shift)
  exact (by decide : 601≠41) (unique 7 (by norm_num) (by decide) (outside (by decide)) 601 member601 41 member41 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_919 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^919 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1003549 : 1003549∈P := seed 1003549 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1003549∣1+3^919).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 1003549 member1003549 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_929 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^929 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member2137413706128446325775080043858046917 : 2137413706128446325775080043858046917∈P := seed 2137413706128446325775080043858046917 pr_2137413706128446325775080043858046917 (by decide) (outside (by decide)) ((by decide +kernel : 2137413706128446325775080043858046917∣1+3^929).trans shift)
  have member241 : 241∈P := child 241 (by norm_num) (by decide) (outside (by decide)) 2137413706128446325775080043858046917 member2137413706128446325775080043858046917 (by decide +kernel)
  exact square 11 (by norm_num) (by decide) (outside (by decide)) 241 member241 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_932 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^932 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member359753 : 359753∈P := seed 359753 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 359753∣1+3^932).trans shift)
  have member3527 : 3527∈P := child 3527 (by norm_num) (by decide) (outside (by decide)) 359753 member359753 (by decide +kernel)
  exact square 7 (by norm_num) (by decide) (outside (by decide)) 3527 member3527 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_937 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^937 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member5623 : 5623∈P := seed 5623 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 5623∣1+3^937).trans shift)
  have member37 : 37∈P := child 37 (by norm_num) (by decide) (outside (by decide)) 5623 member5623 (by decide +kernel)
  exact (by decide : 37≠5623) (unique 19 (by norm_num) (by decide) (outside (by decide)) 37 member37 5623 member5623 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_941 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^941 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member14160592749608169310105968617929382962471 : 14160592749608169310105968617929382962471∈P := seed 14160592749608169310105968617929382962471 pr_14160592749608169310105968617929382962471 (by decide) (outside (by decide)) ((by decide +kernel : 14160592749608169310105968617929382962471∣1+3^941).trans shift)
  have member13 : 13∈P := child 13 (by norm_num) (by decide) (outside (by decide)) 14160592749608169310105968617929382962471 member14160592749608169310105968617929382962471 (by decide +kernel)
  exact (by decide : 13≠14160592749608169310105968617929382962471) (unique 7 (by norm_num) (by decide) (outside (by decide)) 13 member13 14160592749608169310105968617929382962471 member14160592749608169310105968617929382962471 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_947 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^947 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member101261676940429 : 101261676940429∈P := seed 101261676940429 pr_101261676940429 (by decide) (outside (by decide)) ((by decide +kernel : 101261676940429∣1+3^947).trans shift)
  have member149 : 149∈P := child 149 (by norm_num) (by decide) (outside (by decide)) 101261676940429 member101261676940429 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 member149 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_956 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^956 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member1913 : 1913∈P := seed 1913 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 1913∣1+3^956).trans shift)
  have member29 : 29∈P := child 29 (by norm_num) (by decide) (outside (by decide)) 1913 member1913 (by decide +kernel)
  have member152623520554541809 : 152623520554541809∈P := seed 152623520554541809 pr_152623520554541809 (by decide) (outside (by decide)) ((by decide +kernel : 152623520554541809∣1+3^956).trans shift)
  exact (by decide : 29≠152623520554541809) (unique 5 (by norm_num) (by decide) (outside (by decide)) 29 member29 152623520554541809 member152623520554541809 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_964 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^964 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member20323049 : 20323049∈P := seed 20323049 pr_20323049 (by decide) (outside (by decide)) ((by decide +kernel : 20323049∣1+3^964).trans shift)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 20323049 member20323049 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_967 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^967 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member133447 : 133447∈P := seed 133447 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 133447∣1+3^967).trans shift)
  have member2383 : 2383∈P := child 2383 (by norm_num) (by decide) (outside (by decide)) 133447 member133447 (by decide +kernel)
  have member149 : 149∈P := child 149 (by norm_num) (by decide) (outside (by decide)) 2383 member2383 (by decide +kernel)
  exact square 5 (by norm_num) (by decide) (outside (by decide)) 149 member149 (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_971 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^971 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member13265451714546481 : 13265451714546481∈P := seed 13265451714546481 pr_13265451714546481 (by decide) (outside (by decide)) ((by decide +kernel : 13265451714546481∣1+3^971).trans shift)
  have member17486154857 : 17486154857∈P := child 17486154857 pr_17486154857 (by decide) (outside (by decide)) 13265451714546481 member13265451714546481 (by decide +kernel)
  have member416873 : 416873∈P := child 416873 (by norm_num) (by decide) (outside (by decide)) 17486154857 member17486154857 (by decide +kernel)
  have member67 : 67∈P := child 67 (by norm_num) (by decide) (outside (by decide)) 416873 member416873 (by decide +kernel)
  exact (by decide : 67≠416873) (unique 17 (by norm_num) (by decide) (outside (by decide)) 67 member67 416873 member416873 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_977 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^977 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member580339 : 580339∈P := seed 580339 (by norm_num) (by decide) (outside (by decide)) ((by decide +kernel : 580339∣1+3^977).trans shift)
  have member29017 : 29017∈P := child 29017 (by norm_num) (by decide) (outside (by decide)) 580339 member580339 (by decide +kernel)
  have member1319 : 1319∈P := child 1319 (by norm_num) (by decide) (outside (by decide)) 29017 member29017 (by decide +kernel)
  exact (by decide : 1319≠580339) (unique 5 (by norm_num) (by decide) (outside (by decide)) 1319 member1319 580339 member580339 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_991 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^991 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member7518505459159 : 7518505459159∈P := seed 7518505459159 pr_7518505459159 (by decide) (outside (by decide)) ((by decide +kernel : 7518505459159∣1+3^991).trans shift)
  have member19 : 19∈P := child 19 (by norm_num) (by decide) (outside (by decide)) 7518505459159 member7518505459159 (by decide +kernel)
  exact (by decide : 19≠7518505459159) (unique 5 (by norm_num) (by decide) (outside (by decide)) 19 member19 7518505459159 member7518505459159 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem excludes_997 : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^997 ∣ 1+3^e → False := by
  intro m e P pr eq shift
  have fixed : ∀c : ℕ, c.Prime → c∣3^e → c∈({3}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have outside {c : ℕ} (ne : c≠3) : c∉({3}:Finset ℕ) := fun h => ne (Finset.mem_singleton.mp h)
  obtain ⟨child,_,unique,_,_,square,seed,mixed⟩ := facts pr fixed eq
  have member13902169 : 13902169∈P := seed 13902169 pr_13902169 (by decide) (outside (by decide)) ((by decide +kernel : 13902169∣1+3^997).trans shift)
  have member59 : 59∈P := child 59 (by norm_num) (by decide) (outside (by decide)) 13902169 member13902169 (by decide +kernel)
  exact (by decide : 59≠13902169) (unique 5 (by norm_num) (by decide) (outside (by decide)) 59 member59 13902169 member13902169 (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem table_sound {d : ℕ} (member : d∈([809, 821, 823, 829, 839, 844, 853, 857, 859, 863, 881, 883, 887, 892, 907, 908, 911, 916, 919, 929, 932, 937, 941, 947, 956, 964, 967, 971, 977, 991, 997] : List ℕ)) : ∀ {m e : ℕ} {P : Finset ℕ}, (∀p∈P,p.Prime ∧ p≠2) →
    (2^m+1)*(1+3^e)*∏p∈P,(p+1)=2^(m+1)*3^e*∏p∈P,p → 1+3^d ∣ 1+3^e → False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes_809
  · exact excludes_821
  · exact excludes_823
  · exact excludes_829
  · exact excludes_839
  · exact excludes_844
  · exact excludes_853
  · exact excludes_857
  · exact excludes_859
  · exact excludes_863
  · exact excludes_881
  · exact excludes_883
  · exact excludes_887
  · exact excludes_892
  · exact excludes_907
  · exact excludes_908
  · exact excludes_911
  · exact excludes_916
  · exact excludes_919
  · exact excludes_929
  · exact excludes_932
  · exact excludes_937
  · exact excludes_941
  · exact excludes_947
  · exact excludes_956
  · exact excludes_964
  · exact excludes_967
  · exact excludes_971
  · exact excludes_977
  · exact excludes_991
  · exact excludes_997

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem power_divides {d e : ℕ} (res : e%(2*d)=d) : 1+3^d ∣ (1+3^e : ℕ) := by
  let k := e/(2*d)
  have key := Nat.mod_add_div e (2*d)
  rw [res] at key
  have split : e=d*(2*k+1) := by dsimp [k]; nlinarith only [key]
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  rw [split,pow_mul]
  simpa only [one_pow,Nat.add_comm 1] using odd.nat_add_dvd_pow_add_pow (3^d) 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem earlier_member {d : ℕ} (h : d∈([8, 9, 12, 15, 16, 17, 20, 21, 23, 25, 28, 29, 31, 32, 43, 44, 47, 49, 52, 64, 65, 67, 71, 73, 77, 79, 83, 89, 127, 128, 131, 137, 139, 163, 167, 173, 179, 181, 191, 193, 197, 199, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ)) : d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39,41,43,44,46,47,49,52,53,55,57,58,59,61,62,64,65,67,68,71,73,74,76,77,79,82,83,86,89,91,92,94,95,97,101,103,106,107,109,113,116,118,121,122,124,127,128,131,133,134,137,139,142,143,146,148,149,151,157,158,163,164,166,167,169,172,173,178,179,181,188,191,193,194,197,199,202,206,209,211,212,214,218,223,226,227,229,233,236,239,241,244,247,251,254,256,257,262,263,268,269,271,274,277,278,281,283,284,292,293,298,302,307,311,313,314,316,317,326,331,332,334,337,346,347,349,353,356,358,361,367,373,379,382,383,386,388,389,394,397,398,401,404,409,412,419,421,422,428,431,433,436,439,443,449,452,454,457,461,463,466,467,478,479,482,491} : Finset ℕ) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem grid {e : ℕ} (lo : 800<e) (hi : e≤1000) (mod4 : e%4≠2) :
    (∃d∈([8, 9, 12, 15, 16, 17, 20, 21, 23, 25, 28, 29, 31, 32, 43, 44, 47, 49, 52, 64, 65, 67, 71, 73, 77, 79, 83, 89, 127, 128, 131, 137, 139, 163, 167, 173, 179, 181, 191, 193, 197, 199, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ), e%(2*d)=d) ∨
    (∃d∈([809, 821, 823, 829, 839, 844, 853, 857, 859, 863, 881, 883, 887, 892, 907, 908, 911, 916, 919, 929, 932, 937, 941, 947, 956, 964, 967, 971, 977, 991, 997] : List ℕ), e%(2*d)=d) ∨ e∈([811, 827, 877, 953, 983] : List ℕ) := by
  let ok (x : ℕ) := decide (x%4=2) || (([8, 9, 12, 15, 16, 17, 20, 21, 23, 25, 28, 29, 31, 32, 43, 44, 47, 49, 52, 64, 65, 67, 71, 73, 77, 79, 83, 89, 127, 128, 131, 137, 139, 163, 167, 173, 179, 181, 191, 193, 197, 199, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331] : List ℕ).any (fun d => decide (x%(2*d)=d)) ||
    (([809, 821, 823, 829, 839, 844, 853, 857, 859, 863, 881, 883, 887, 892, 907, 908, 911, 916, 919, 929, 932, 937, 941, 947, 956, 964, 967, 971, 977, 991, 997] : List ℕ).any (fun d => decide (x%(2*d)=d)) || decide (x∈([811, 827, 877, 953, 983] : List ℕ))))
  have checked : (List.range 200).all (fun i => ok (801+i))=true := by decide +kernel
  have member : e-801∈List.range 200 := List.mem_range.mpr (by omega)
  have done := List.all_eq_true.mp checked (e-801) member
  rw [show 801+(e-801)=e by omega] at done
  simpa only [ok,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,mod4,false_or] using done

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n h only lo mod4 late sa sb => ?_⟩
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r mem two three
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2≤n.factorization r := fun k =>
      three ((only r).mp ⟨prime,two,(prime.pow_dvd_iff_le_factorization h.2.ne').mpr k⟩)
    omega
  have div : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, div, h.2.ne'⟩
  obtain ⟨pr,eq⟩ := kernel_balance_one h mem (by decide) simple
  have avoid : ∀d∈([809, 821, 823, 829, 839, 844, 853, 857, 859, 863, 881, 883, 887, 892, 907, 908, 911, 916, 919, 929, 932, 937, 941, 947, 956, 964, 967, 971, 977, 991, 997] : List ℕ), n.factorization 3%(2*d)≠d := fun d hd res =>
    table_sound hd pr eq (power_divides res)
  by_cases hi : n.factorization 3≤1000
  · rcases grid lo hi mod4 with ⟨d,hd,res⟩|⟨d,hd,res⟩|remains
    · exact ((odd_mul_three_new (three_exponent_residues_200 h div simple) (core3_residues_new pr eq)) d (earlier_member hd) res).elim
    · exact (avoid d hd res).elim
    · exact (hA n h only remains late sa sb).trans (le_max_left A B)
  · exact (hB n h only (by omega) mod4 avoid late sa sb).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R3
