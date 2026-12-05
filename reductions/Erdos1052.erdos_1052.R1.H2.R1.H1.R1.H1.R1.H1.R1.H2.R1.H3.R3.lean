import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# The exceptional seed primes in the exponent-seven branch of Erdős 1052

For a unitary perfect number with 3 as its only repeated odd prime, with
multiplicity seven, put a = v₂(n). When 2²⁰ divides a, we prove that five and seven
divide n and that the squarefree seed 2^a + 1 has either one or three
prime divisors equal to two modulo three. In the first case one prime is
common to all even sub-exponents with odd quotient. A separate set
of nine Fermat-factor certificates removes impossible valuations of a.

The two residual bounds may use different constants. The path estimates,
3-adic budget, and normalized product are taken from the imported reduction
series by @adammcarter. The numerical Fermat factors are credited below.
-/

/-! The unique repeated odd prime is 3, of exponent 7.
The Fermat-number prime factors (k·2^j+1 dividing F_r) come from the
FermatSearch table, https://www.fermatsearch.org/factors/faclist.php.
Their primality and divisibility are both verified by the proofs below.
The unitary product identities and collision lemmas are from the imported
reductions by @adammcarter. A second source of 23 is impossible since
3^7+1 supplies 547, 547+1 supplies 137, and 137+1 supplies 23. -/

namespace ThreeSevenFermat23

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow zmod_ne_one)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p2748779069441 : Nat.Prime 2748779069441 := by
  refine lucas_primality 2748779069441 (3 : ZMod 2748779069441) ?_ (fun l hl hld => ?_)
  · rw [show 2748779069441 - 1 = 2748779069440 from by norm_num]
    reduce_mod_char
  · have he : 2748779069441 - 1 = [2 ^ 39, 5 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (2748779069441 - 1) / 2 = 1374389534720 from by norm_num]
      have hm : (3 : ZMod 2748779069441) ^ 1374389534720 = ((2748779069440 : ℕ) : ZMod 2748779069441) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (2748779069441 - 1) / 5 = 549755813888 from by norm_num]
      have hm : (3 : ZMod 2748779069441) ^ 549755813888 = ((319891390327 : ℕ) : ZMod 2748779069441) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p11689 : Nat.Prime 11689 := by
  refine lucas_primality 11689 (7 : ZMod 11689) ?_ (fun l hl hld => ?_)
  · rw [show 11689 - 1 = 11688 from by norm_num]
    reduce_mod_char
  · have he : 11689 - 1 = [2 ^ 3, 3 ^ 1, 487 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (11689 - 1) / 2 = 5844 from by norm_num]
      have hm : (7 : ZMod 11689) ^ 5844 = ((11688 : ℕ) : ZMod 11689) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (11689 - 1) / 3 = 3896 from by norm_num]
      have hm : (7 : ZMod 11689) ^ 3896 = ((9788 : ℕ) : ZMod 11689) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (11689 - 1) / 487 = 24 from by norm_num]
      have hm : (7 : ZMod 11689) ^ 24 = ((11362 : ℕ) : ZMod 11689) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p7855009 : Nat.Prime 7855009 := by
  refine lucas_primality 7855009 (11 : ZMod 7855009) ?_ (fun l hl hld => ?_)
  · rw [show 7855009 - 1 = 7855008 from by norm_num]
    reduce_mod_char
  · have he : 7855009 - 1 = [2 ^ 5, 3 ^ 1, 7 ^ 1, 11689 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (7855009 - 1) / 2 = 3927504 from by norm_num]
      have hm : (11 : ZMod 7855009) ^ 3927504 = ((7855008 : ℕ) : ZMod 7855009) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (7855009 - 1) / 3 = 2618336 from by norm_num]
      have hm : (11 : ZMod 7855009) ^ 2618336 = ((3857395 : ℕ) : ZMod 7855009) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (7855009 - 1) / 7 = 1122144 from by norm_num]
      have hm : (11 : ZMod 7855009) ^ 1122144 = ((7613947 : ℕ) : ZMod 7855009) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p11689).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (7855009 - 1) / 11689 = 672 from by norm_num]
      have hm : (11 : ZMod 7855009) ^ 672 = ((5492531 : ℕ) : ZMod 7855009) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 := by
  refine lucas_primality 4057181540151185357230047233 (3 : ZMod 4057181540151185357230047233) ?_ (fun l hl hld => ?_)
  · rw [show 4057181540151185357230047233 - 1 = 4057181540151185357230047232 from by norm_num]
    reduce_mod_char
  · have he : 4057181540151185357230047233 - 1 = [2 ^ 66, 7 ^ 1, 7855009 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (4057181540151185357230047233 - 1) / 2 = 2028590770075592678615023616 from by norm_num]
      have hm : (3 : ZMod 4057181540151185357230047233) ^ 2028590770075592678615023616 = ((4057181540151185357230047232 : ℕ) : ZMod 4057181540151185357230047233) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (4057181540151185357230047233 - 1) / 7 = 579597362878740765318578176 from by norm_num]
      have hm : (3 : ZMod 4057181540151185357230047233) ^ 579597362878740765318578176 = ((3083506435590312694197472976 : ℕ) : ZMod 4057181540151185357230047233) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p7855009).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (4057181540151185357230047233 - 1) / 7855009 = 516508834063867445248 from by norm_num]
      have hm : (3 : ZMod 4057181540151185357230047233) ^ 516508834063867445248 = ((1744449139868126783761408961 : ℕ) : ZMod 4057181540151185357230047233) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p256896736668108699625062401 : Nat.Prime 256896736668108699625062401 := by
  refine lucas_primality 256896736668108699625062401 (3 : ZMod 256896736668108699625062401) ?_ (fun l hl hld => ?_)
  · rw [show 256896736668108699625062401 - 1 = 256896736668108699625062400 from by norm_num]
    reduce_mod_char
  · have he : 256896736668108699625062401 - 1 = [2 ^ 79, 5 ^ 2, 17 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (256896736668108699625062401 - 1) / 2 = 128448368334054349812531200 from by norm_num]
      have hm : (3 : ZMod 256896736668108699625062401) ^ 128448368334054349812531200 = ((256896736668108699625062400 : ℕ) : ZMod 256896736668108699625062401) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (256896736668108699625062401 - 1) / 5 = 51379347333621739925012480 from by norm_num]
      have hm : (3 : ZMod 256896736668108699625062401) ^ 51379347333621739925012480 = ((85257439451120493045172198 : ℕ) : ZMod 256896736668108699625062401) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (256896736668108699625062401 - 1) / 17 = 15111572745182864683827200 from by norm_num]
      have hm : (3 : ZMod 256896736668108699625062401) ^ 15111572745182864683827200 = ((176748558441216427757439226 : ℕ) : ZMod 256896736668108699625062401) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p59467 : Nat.Prime 59467 := by
  refine lucas_primality 59467 (2 : ZMod 59467) ?_ (fun l hl hld => ?_)
  · rw [show 59467 - 1 = 59466 from by norm_num]
    reduce_mod_char
  · have he : 59467 - 1 = [2 ^ 1, 3 ^ 1, 11 ^ 1, 17 ^ 1, 53 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (59467 - 1) / 2 = 29733 from by norm_num]
      have hm : (2 : ZMod 59467) ^ 29733 = ((59466 : ℕ) : ZMod 59467) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (59467 - 1) / 3 = 19822 from by norm_num]
      have hm : (2 : ZMod 59467) ^ 19822 = ((58349 : ℕ) : ZMod 59467) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (59467 - 1) / 11 = 5406 from by norm_num]
      have hm : (2 : ZMod 59467) ^ 5406 = ((39518 : ℕ) : ZMod 59467) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (59467 - 1) / 17 = 3498 from by norm_num]
      have hm : (2 : ZMod 59467) ^ 3498 = ((11647 : ℕ) : ZMod 59467) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (59467 - 1) / 53 = 1122 from by norm_num]
      have hm : (2 : ZMod 59467) ^ 1122 = ((18675 : ℕ) : ZMod 59467) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p557205791 : Nat.Prime 557205791 := by
  refine lucas_primality 557205791 (7 : ZMod 557205791) ?_ (fun l hl hld => ?_)
  · rw [show 557205791 - 1 = 557205790 from by norm_num]
    reduce_mod_char
  · have he : 557205791 - 1 = [2 ^ 1, 5 ^ 1, 937 ^ 1, 59467 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (557205791 - 1) / 2 = 278602895 from by norm_num]
      have hm : (7 : ZMod 557205791) ^ 278602895 = ((557205790 : ℕ) : ZMod 557205791) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (557205791 - 1) / 5 = 111441158 from by norm_num]
      have hm : (7 : ZMod 557205791) ^ 111441158 = ((230202053 : ℕ) : ZMod 557205791) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (557205791 - 1) / 937 = 594670 from by norm_num]
      have hm : (7 : ZMod 557205791) ^ 594670 = ((546495654 : ℕ) : ZMod 557205791) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p59467).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (557205791 - 1) / 59467 = 9370 from by norm_num]
      have hm : (7 : ZMod 557205791) ^ 9370 = ((515263618 : ℕ) : ZMod 557205791) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p985016348367230226078056532654006730753 : Nat.Prime 985016348367230226078056532654006730753 := by
  refine lucas_primality 985016348367230226078056532654006730753 (5 : ZMod 985016348367230226078056532654006730753) ?_ (fun l hl hld => ?_)
  · rw [show 985016348367230226078056532654006730753 - 1 = 985016348367230226078056532654006730752 from by norm_num]
    reduce_mod_char
  · have he : 985016348367230226078056532654006730753 - 1 = [2 ^ 92, 3 ^ 1, 7 ^ 1, 17 ^ 1, 557205791 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (985016348367230226078056532654006730753 - 1) / 2 = 492508174183615113039028266327003365376 from by norm_num]
      have hm : (5 : ZMod 985016348367230226078056532654006730753) ^ 492508174183615113039028266327003365376 = ((985016348367230226078056532654006730752 : ℕ) : ZMod 985016348367230226078056532654006730753) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (985016348367230226078056532654006730753 - 1) / 3 = 328338782789076742026018844218002243584 from by norm_num]
      have hm : (5 : ZMod 985016348367230226078056532654006730753) ^ 328338782789076742026018844218002243584 = ((604432105169876276232621912561945661594 : ℕ) : ZMod 985016348367230226078056532654006730753) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (985016348367230226078056532654006730753 - 1) / 7 = 140716621195318603725436647522000961536 from by norm_num]
      have hm : (5 : ZMod 985016348367230226078056532654006730753) ^ 140716621195318603725436647522000961536 = ((933710615971308319134748549928250720836 : ℕ) : ZMod 985016348367230226078056532654006730753) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (985016348367230226078056532654006730753 - 1) / 17 = 57942138139248836828120972509059219456 from by norm_num]
      have hm : (5 : ZMod 985016348367230226078056532654006730753) ^ 57942138139248836828120972509059219456 = ((892096199376248473371275985857650417256 : ℕ) : ZMod 985016348367230226078056532654006730753) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p557205791).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (985016348367230226078056532654006730753 - 1) / 557205791 = 1767778376099523032555949391872 from by norm_num]
      have hm : (5 : ZMod 985016348367230226078056532654006730753) ^ 1767778376099523032555949391872 = ((948803737129578373982781729446372511679 : ℕ) : ZMod 985016348367230226078056532654006730753) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p850705917302346158658436518579420528641 : Nat.Prime 850705917302346158658436518579420528641 := by
  refine lucas_primality 850705917302346158658436518579420528641 (17 : ZMod 850705917302346158658436518579420528641) ?_ (fun l hl hld => ?_)
  · rw [show 850705917302346158658436518579420528641 - 1 = 850705917302346158658436518579420528640 from by norm_num]
    reduce_mod_char
  · have he : 850705917302346158658436518579420528641 - 1 = [2 ^ 127, 5 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (850705917302346158658436518579420528641 - 1) / 2 = 425352958651173079329218259289710264320 from by norm_num]
      have hm : (17 : ZMod 850705917302346158658436518579420528641) ^ 425352958651173079329218259289710264320 = ((850705917302346158658436518579420528640 : ℕ) : ZMod 850705917302346158658436518579420528641) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (850705917302346158658436518579420528641 - 1) / 5 = 170141183460469231731687303715884105728 from by norm_num]
      have hm : (17 : ZMod 850705917302346158658436518579420528641) ^ 170141183460469231731687303715884105728 = ((745421565522755548929608216294693236045 : ℕ) : ZMod 850705917302346158658436518579420528641) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p10993 : Nat.Prime 10993 := by
  refine lucas_primality 10993 (7 : ZMod 10993) ?_ (fun l hl hld => ?_)
  · rw [show 10993 - 1 = 10992 from by norm_num]
    reduce_mod_char
  · have he : 10993 - 1 = [2 ^ 4, 3 ^ 1, 229 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (10993 - 1) / 2 = 5496 from by norm_num]
      have hm : (7 : ZMod 10993) ^ 5496 = ((10992 : ℕ) : ZMod 10993) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (10993 - 1) / 3 = 3664 from by norm_num]
      have hm : (7 : ZMod 10993) ^ 3664 = ((9448 : ℕ) : ZMod 10993) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (10993 - 1) / 229 = 48 from by norm_num]
      have hm : (7 : ZMod 10993) ^ 48 = ((560 : ℕ) : ZMod 10993) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p28477 : Nat.Prime 28477 := by
  refine lucas_primality 28477 (2 : ZMod 28477) ?_ (fun l hl hld => ?_)
  · rw [show 28477 - 1 = 28476 from by norm_num]
    reduce_mod_char
  · have he : 28477 - 1 = [2 ^ 2, 3 ^ 2, 7 ^ 1, 113 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (28477 - 1) / 2 = 14238 from by norm_num]
      have hm : (2 : ZMod 28477) ^ 14238 = ((28476 : ℕ) : ZMod 28477) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (28477 - 1) / 3 = 9492 from by norm_num]
      have hm : (2 : ZMod 28477) ^ 9492 = ((13215 : ℕ) : ZMod 28477) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (28477 - 1) / 7 = 4068 from by norm_num]
      have hm : (2 : ZMod 28477) ^ 4068 = ((11130 : ℕ) : ZMod 28477) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (28477 - 1) / 113 = 252 from by norm_num]
      have hm : (2 : ZMod 28477) ^ 252 = ((21017 : ℕ) : ZMod 28477) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p479744144560996421795040836675707785358665797968769873751310337 : Nat.Prime 479744144560996421795040836675707785358665797968769873751310337 := by
  refine lucas_primality 479744144560996421795040836675707785358665797968769873751310337 (3 : ZMod 479744144560996421795040836675707785358665797968769873751310337) ?_ (fun l hl hld => ?_)
  · rw [show 479744144560996421795040836675707785358665797968769873751310337 - 1 = 479744144560996421795040836675707785358665797968769873751310336 from by norm_num]
    reduce_mod_char
  · have he : 479744144560996421795040836675707785358665797968769873751310337 - 1 = [2 ^ 180, 10993 ^ 1, 28477 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (479744144560996421795040836675707785358665797968769873751310337 - 1) / 2 = 239872072280498210897520418337853892679332898984384936875655168 from by norm_num]
      have hm : (3 : ZMod 479744144560996421795040836675707785358665797968769873751310337) ^ 239872072280498210897520418337853892679332898984384936875655168 = ((479744144560996421795040836675707785358665797968769873751310336 : ℕ) : ZMod 479744144560996421795040836675707785358665797968769873751310337) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p10993).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (479744144560996421795040836675707785358665797968769873751310337 - 1) / 10993 = 43640875517237917019470648292159354621910833982422439165952 from by norm_num]
      have hm : (3 : ZMod 479744144560996421795040836675707785358665797968769873751310337) ^ 43640875517237917019470648292159354621910833982422439165952 = ((124537903669368884644040434123048722640284530092192396430130635 : ℕ) : ZMod 479744144560996421795040836675707785358665797968769873751310337) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p28477).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (479744144560996421795040836675707785358665797968769873751310337 - 1) / 28477 = 16846723480738716219933308869463348855520799170164338720768 from by norm_num]
      have hm : (3 : ZMod 479744144560996421795040836675707785358665797968769873751310337) ^ 16846723480738716219933308869463348855520799170164338720768 = ((153626427378422791799035841863816505251873251448587730125066638 : ℕ) : ZMod 479744144560996421795040836675707785358665797968769873751310337) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p1800199 : Nat.Prime 1800199 := by
  refine lucas_primality 1800199 (3 : ZMod 1800199) ?_ (fun l hl hld => ?_)
  · rw [show 1800199 - 1 = 1800198 from by norm_num]
    reduce_mod_char
  · have he : 1800199 - 1 = [2 ^ 1, 3 ^ 3, 17 ^ 1, 37 ^ 1, 53 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (1800199 - 1) / 2 = 900099 from by norm_num]
      have hm : (3 : ZMod 1800199) ^ 900099 = ((1800198 : ℕ) : ZMod 1800199) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (1800199 - 1) / 3 = 600066 from by norm_num]
      have hm : (3 : ZMod 1800199) ^ 600066 = ((415903 : ℕ) : ZMod 1800199) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (1800199 - 1) / 17 = 105894 from by norm_num]
      have hm : (3 : ZMod 1800199) ^ 105894 = ((439337 : ℕ) : ZMod 1800199) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (1800199 - 1) / 37 = 48654 from by norm_num]
      have hm : (3 : ZMod 1800199) ^ 48654 = ((1480249 : ℕ) : ZMod 1800199) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (1800199 - 1) / 53 = 33966 from by norm_num]
      have hm : (3 : ZMod 1800199) ^ 33966 = ((532441 : ℕ) : ZMod 1800199) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p22953190542224652377639611826608942557783370967811443134226759681 : Nat.Prime 22953190542224652377639611826608942557783370967811443134226759681 := by
  refine lucas_primality 22953190542224652377639611826608942557783370967811443134226759681 (3 : ZMod 22953190542224652377639611826608942557783370967811443134226759681) ?_ (fun l hl hld => ?_)
  · rw [show 22953190542224652377639611826608942557783370967811443134226759681 - 1 = 22953190542224652377639611826608942557783370967811443134226759680 from by norm_num]
    reduce_mod_char
  · have he : 22953190542224652377639611826608942557783370967811443134226759681 - 1 = [2 ^ 187, 5 ^ 1, 13 ^ 1, 1800199 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (22953190542224652377639611826608942557783370967811443134226759681 - 1) / 2 = 11476595271112326188819805913304471278891685483905721567113379840 from by norm_num]
      have hm : (3 : ZMod 22953190542224652377639611826608942557783370967811443134226759681) ^ 11476595271112326188819805913304471278891685483905721567113379840 = ((22953190542224652377639611826608942557783370967811443134226759680 : ℕ) : ZMod 22953190542224652377639611826608942557783370967811443134226759681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (22953190542224652377639611826608942557783370967811443134226759681 - 1) / 5 = 4590638108444930475527922365321788511556674193562288626845351936 from by norm_num]
      have hm : (3 : ZMod 22953190542224652377639611826608942557783370967811443134226759681) ^ 4590638108444930475527922365321788511556674193562288626845351936 = ((15187036892291604177585266870488829239881027437707363952648947295 : ℕ) : ZMod 22953190542224652377639611826608942557783370967811443134226759681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (22953190542224652377639611826608942557783370967811443134226759681 - 1) / 13 = 1765630041709588644433816294354534042906413151370111010325135360 from by norm_num]
      have hm : (3 : ZMod 22953190542224652377639611826608942557783370967811443134226759681) ^ 1765630041709588644433816294354534042906413151370111010325135360 = ((9947432498704524344092834978729801123765228353688523109513105117 : ℕ) : ZMod 22953190542224652377639611826608942557783370967811443134226759681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p1800199).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (22953190542224652377639611826608942557783370967811443134226759681 - 1) / 1800199 = 12750362900004195301541447265890572407707909496567570104320 from by norm_num]
      have hm : (3 : ZMod 22953190542224652377639611826608942557783370967811443134226759681) ^ 12750362900004195301541447265890572407707909496567570104320 = ((10835877397592672290256440995396522377060613424630871376515078009 : ℕ) : ZMod 22953190542224652377639611826608942557783370967811443134226759681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p12940774400232307101440167241769422723345829322819474790929732919623681 : Nat.Prime 12940774400232307101440167241769422723345829322819474790929732919623681 := by
  refine lucas_primality 12940774400232307101440167241769422723345829322819474790929732919623681 (7 : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) ?_ (fun l hl hld => ?_)
  · rw [show 12940774400232307101440167241769422723345829322819474790929732919623681 - 1 = 12940774400232307101440167241769422723345829322819474790929732919623680 from by norm_num]
    reduce_mod_char
  · have he : 12940774400232307101440167241769422723345829322819474790929732919623681 - 1 = [2 ^ 229, 3 ^ 1, 5 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (12940774400232307101440167241769422723345829322819474790929732919623681 - 1) / 2 = 6470387200116153550720083620884711361672914661409737395464866459811840 from by norm_num]
      have hm : (7 : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) ^ 6470387200116153550720083620884711361672914661409737395464866459811840 = ((12940774400232307101440167241769422723345829322819474790929732919623680 : ℕ) : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (12940774400232307101440167241769422723345829322819474790929732919623681 - 1) / 3 = 4313591466744102367146722413923140907781943107606491596976577639874560 from by norm_num]
      have hm : (7 : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) ^ 4313591466744102367146722413923140907781943107606491596976577639874560 = ((7391087584793398369508103458492729217183345020808840186537876605571644 : ℕ) : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (12940774400232307101440167241769422723345829322819474790929732919623681 - 1) / 5 = 2588154880046461420288033448353884544669165864563894958185946583924736 from by norm_num]
      have hm : (7 : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) ^ 2588154880046461420288033448353884544669165864563894958185946583924736 = ((8861736541121962988142063492953359152567046969618042336821521981532747 : ℕ) : ZMod 12940774400232307101440167241769422723345829322819474790929732919623681) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p34253 : Nat.Prime 34253 := by
  refine lucas_primality 34253 (2 : ZMod 34253) ?_ (fun l hl hld => ?_)
  · rw [show 34253 - 1 = 34252 from by norm_num]
    reduce_mod_char
  · have he : 34253 - 1 = [2 ^ 2, 8563 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (34253 - 1) / 2 = 17126 from by norm_num]
      have hm : (2 : ZMod 34253) ^ 17126 = ((34252 : ℕ) : ZMod 34253) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (34253 - 1) / 8563 = 4 from by norm_num]
      have hm : (2 : ZMod 34253) ^ 4 = ((16 : ℕ) : ZMod 34253) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p68507 : Nat.Prime 68507 := by
  refine lucas_primality 68507 (2 : ZMod 68507) ?_ (fun l hl hld => ?_)
  · rw [show 68507 - 1 = 68506 from by norm_num]
    reduce_mod_char
  · have he : 68507 - 1 = [2 ^ 1, 34253 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (68507 - 1) / 2 = 34253 from by norm_num]
      have hm : (2 : ZMod 68507) ^ 34253 = ((68506 : ℕ) : ZMod 68507) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p34253).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (68507 - 1) / 34253 = 2 from by norm_num]
      have hm : (2 : ZMod 68507) ^ 2 = ((4 : ℕ) : ZMod 68507) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p631291 : Nat.Prime 631291 := by
  refine lucas_primality 631291 (2 : ZMod 631291) ?_ (fun l hl hld => ?_)
  · rw [show 631291 - 1 = 631290 from by norm_num]
    reduce_mod_char
  · have he : 631291 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 11 ^ 1, 1913 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (631291 - 1) / 2 = 315645 from by norm_num]
      have hm : (2 : ZMod 631291) ^ 315645 = ((631290 : ℕ) : ZMod 631291) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (631291 - 1) / 3 = 210430 from by norm_num]
      have hm : (2 : ZMod 631291) ^ 210430 = ((350805 : ℕ) : ZMod 631291) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (631291 - 1) / 5 = 126258 from by norm_num]
      have hm : (2 : ZMod 631291) ^ 126258 = ((110153 : ℕ) : ZMod 631291) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (631291 - 1) / 11 = 57390 from by norm_num]
      have hm : (2 : ZMod 631291) ^ 57390 = ((94666 : ℕ) : ZMod 631291) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (631291 - 1) / 1913 = 330 from by norm_num]
      have hm : (2 : ZMod 631291) ^ 330 = ((163429 : ℕ) : ZMod 631291) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p79542667 : Nat.Prime 79542667 := by
  refine lucas_primality 79542667 (7 : ZMod 79542667) ?_ (fun l hl hld => ?_)
  · rw [show 79542667 - 1 = 79542666 from by norm_num]
    reduce_mod_char
  · have he : 79542667 - 1 = [2 ^ 1, 3 ^ 2, 7 ^ 1, 631291 ^ 1].prod := by norm_num
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (79542667 - 1) / 2 = 39771333 from by norm_num]
      have hm : (7 : ZMod 79542667) ^ 39771333 = ((79542666 : ℕ) : ZMod 79542667) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (79542667 - 1) / 3 = 26514222 from by norm_num]
      have hm : (7 : ZMod 79542667) ^ 26514222 = ((19228769 : ℕ) : ZMod 79542667) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (79542667 - 1) / 7 = 11363238 from by norm_num]
      have hm : (7 : ZMod 79542667) ^ 11363238 = ((39610970 : ℕ) : ZMod 79542667) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p631291).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (79542667 - 1) / 631291 = 126 from by norm_num]
      have hm : (7 : ZMod 79542667) ^ 126 = ((29736651 : ℕ) : ZMod 79542667) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem p519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 : Nat.Prime 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 := by
  refine lucas_primality 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 (3 : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) ?_ (fun l hl hld => ?_)
  · rw [show 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 - 1 = 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534208 from by norm_num]
    reduce_mod_char
  · have he : 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 - 1 = [2 ^ 465, 68507 ^ 1, 79542667 ^ 1].prod := by decide +kernel
    rw [he] at hld
    obtain ⟨x, hx, hlx⟩ := (Prime.dvd_prod_iff hl.prime).mp hld
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [(Nat.prime_dvd_prime_iff_eq hl (by norm_num)).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 - 1) / 2 = 259569156723491395419722309756950743194707184133049084259664837092684915745776198704051491000370472975358651995381540357664318379376453598538105150767104 from by norm_num]
      have hm : (3 : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) ^ 259569156723491395419722309756950743194707184133049084259664837092684915745776198704051491000370472975358651995381540357664318379376453598538105150767104 = ((519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534208 : ℕ) : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p68507).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 - 1) / 68507 = 7577887127548758387309977367479257395440091790125069971234029722296551177128649589211364999207977957737418132318786119890356266640677700046363295744 from by norm_num]
      have hm : (3 : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) ^ 7577887127548758387309977367479257395440091790125069971234029722296551177128649589211364999207977957737418132318786119890356266640677700046363295744 = ((490930395713143363614397733831878608567051691762283574319507670825092938734120334174882504894351488579390874418817762363185015398573227457645150776687974 : ℕ) : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)
    · rw [(Nat.prime_dvd_prime_iff_eq hl p79542667).mp (hl.dvd_of_dvd_pow hlx)]
      rw [show (519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 - 1) / 79542667 = 6526538938491750482033053021894544803098120512681554523678841120393534598123952738573663641435871718391304430247015488119459670100738603560730624 from by norm_num]
      have hm : (3 : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) ^ 6526538938491750482033053021894544803098120512681554523678841120393534598123952738573663641435871718391304430247015488119459670100738603560730624 = ((288529309437831955098024048143161374172009790654617862627414345754965073492116616525091983227446126082159536606811366363212351660203642879223858190135756 : ℕ) : ZMod 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209) := by
        push_cast
        reduce_mod_char
      rw [hm]
      exact zmod_ne_one (by norm_num)

/-- A second simple-prime source of 23 contradicts the fixed 3^7 kernel. -/
private theorem forbid_root {m q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hq137 : q ≠ 137)
    (hs : 23 ∣ q + 1) (hd : q ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨forcePrime, binaryRoot, uniqueSource, _, _, _, core, _⟩ := facts hP hK E
  have g547 := core 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 := forcePrime 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  have gq := binaryRoot q hq hq2 (hnz hq3) hd
  exact hq137 (uniqueSource 23 (by norm_num) (by norm_num) (hnz (by norm_num))
    q gq 137 g137 hs (by norm_num))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
/-- The nine explicit Fermat levels are excluded by the binary product balance. -/
theorem excludes_levels_of_balance {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ r ∈ ({36, 61, 77, 90, 125, 178, 184, 226, 459} : Finset ℕ), m % (2 * 2 ^ r) ≠ 2 ^ r := by
  intro r hr hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply forbid_root hP E p2748779069441 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 2748779069441 ∣ 2 ^ (2 ^ 36) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 2748779069441).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 36 = 68719476736 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p4057181540151185357230047233 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 4057181540151185357230047233 ∣ 2 ^ (2 ^ 61) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 4057181540151185357230047233).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 61 = 2305843009213693952 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p256896736668108699625062401 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 256896736668108699625062401 ∣ 2 ^ (2 ^ 77) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 256896736668108699625062401).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 77 = 151115727451828646838272 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p985016348367230226078056532654006730753 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 985016348367230226078056532654006730753 ∣ 2 ^ (2 ^ 90) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 985016348367230226078056532654006730753).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 90 = 1237940039285380274899124224 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p850705917302346158658436518579420528641 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 850705917302346158658436518579420528641 ∣ 2 ^ (2 ^ 125) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 850705917302346158658436518579420528641).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 125 = 42535295865117307932921825928971026432 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p479744144560996421795040836675707785358665797968769873751310337 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 479744144560996421795040836675707785358665797968769873751310337 ∣ 2 ^ (2 ^ 178) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 479744144560996421795040836675707785358665797968769873751310337).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 178 = 383123885216472214589586756787577295904684780545900544 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p22953190542224652377639611826608942557783370967811443134226759681 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 22953190542224652377639611826608942557783370967811443134226759681 ∣ 2 ^ (2 ^ 184) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 22953190542224652377639611826608942557783370967811443134226759681).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 184 = 24519928653854221733733552434404946937899825954937634816 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p12940774400232307101440167241769422723345829322819474790929732919623681 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 12940774400232307101440167241769422723345829322819474790929732919623681 ∣ 2 ^ (2 ^ 226) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 12940774400232307101440167241769422723345829322819474790929732919623681).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 226 = 107839786668602559178668060348078522694548577690162289924414440996864 by decide +kernel]
    reduce_mod_char
  · apply forbid_root hP E p519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (show 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209 ∣ 2 ^ (2 ^ 459) + 1 from ?_).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul hm)
    apply (ZMod.natCast_eq_zero_iff _ 519138313446982790839444619513901486389414368266098168519329674185369831491552397408102982000740945950717303990763080715328636758752907197076210301534209).mp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (2 : ℕ) ^ 459 = 1488565707357402911845015158554633286356257506687627387456491927921949262056238946972039271861787782268441644249633132407878864135402815488 by decide +kernel]
    reduce_mod_char

/-- Direct specialization to the numerical hypotheses of the target step. -/
theorem excludes_levels {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) :
    ∀ r ∈ ({36, 61, 77, 90, 125, 178, 184, 226, 459} : Finset ℕ),
      padicValNat 2 n % (2 * 2 ^ r) ≠ 2 ^ r := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun hh =>
      hp3 ((hiff p).mp ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hs := excludes_levels_of_balance hP E
  rwa [Nat.factorization_def n Nat.prime_two] at hs

end ThreeSevenFermat23

/- Short path weights for the exponent-seven balance, together with a six-unit 3-adic budget.
   Uses the reduction series' master_gen and budget_kernel3 by @adammcarter. The correction
   factors follow the product proof in the ElevenLeaves reduction. -/
namespace ThreeSevenSmall
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

private def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / (q - 1 : ℚ)
private def beta (q : ℕ) : ℚ :=
  if q = 3 then 1 else if q = 5 then 4/3 else if q = 7 then 64/51 else if q = 11 then 8/7 else
  if q = 13 then 56/51 else if q = 17 then 12/11 else if q = 23 then 18/17 else B q

private theorem shape {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    1 + 1/(p : ℚ) ≤ beta p ∧ beta p ≤ B p := by
  unfold beta
  split_ifs with h h h h h h h
  all_goals first | contradiction | (subst p; norm_num [B]) | exact ⟨one_add_le_B hp.two_le, le_rfl⟩

private theorem step {p c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc3 : c ≠ 3) (hd : c ∣ p+1)
    (hne : beta c ≠ B c) : (1+1/(c : ℚ))*beta p ≤ beta c := by
  have hb := (shape hp hp3).2
  have htab : c ∈ ({5,7,11,13,17,23} : Finset ℕ) := by
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact hne (by simp [beta,hc3,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2])
  simp only [mem_insert,mem_singleton] at htab
  rcases htab with rfl | rfl | rfl | rfl | rfl | rfl
  · have bound : 19 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 19, (i : ℕ).Prime → ¬ 5 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (5 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · by_cases he : p = 13
    · subst p; norm_num [beta]
    have bound : 23 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 23, (i : ℕ).Prime → 7 ∣ (i : ℕ)+1 → (i : ℕ)=13 := by decide +kernel
      exact he (check ⟨p,by omega⟩ hp hd)
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (7 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 43 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 43, (i : ℕ).Prime → ¬ 11 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (11 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 103 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 103, (i : ℕ).Prime → ¬ 13 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (13 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 67 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 67, (i : ℕ).Prime → ¬ 17 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (17 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 137 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 137, (i : ℕ).Prime → ¬ 23 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (23 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]

private def w (q : ℕ) := if q = 17 then 2 else 1
private def C : ℚ := 24/23
private def d (q : ℕ) : ℚ := beta q / C^(w q)

private theorem z_bound (Z : Finset ℕ)
    (hp : ∀ q ∈ Z, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ 3 ∣ q+1)
    (only3 : ∀ q ∈ Z, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3)
    (budget : ∑ q ∈ Z, w q ≤ 6) :
    ∏ q ∈ Z, beta q ≤ C^6 * (if 5∈Z then d 5 else 1) * d 11 * d 17 * d 23 := by
  have hunit : 1 ≤ C := by norm_num [C]
  let corr (p q : ℕ) : ℚ := if q=p then d p else 1
  have dd : ∀ p ∈ ({5,11,17,23} : Finset ℕ), 1 ≤ d p := by
    intro p h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [d,beta,C,w]
  have hcorr (p : ℕ) (h : p ∈ ({5,11,17,23} : Finset ℕ)) : (∏ q ∈ Z, corr p q) ≤ d p := by
    simp only [corr,prod_ite_eq']; split <;> first | exact le_rfl | exact dd p h
  have hpos (p : ℕ) (h : p ∈ ({5,11,17,23} : Finset ℕ)) : 0 ≤ ∏ q ∈ Z, corr p q := by
    apply prod_nonneg; intro q _; unfold corr; split <;> first | exact zero_le_one | exact zero_le_one.trans (dd p h)
  have hq (q : ℕ) (hq : q ∈ Z) : beta q ≤ C^(w q)*corr 5 q*corr 11 q*corr 17 q*corr 23 q := by
    obtain ⟨hpr,h2,h3,h3d⟩ := hp q hq
    by_cases h5 : q=5
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases a : q=11
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases b : q=17
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases e : q=23
    · subst q; norm_num [C,w,corr,d,beta]
    have ge : 47 ≤ q := by
      by_contra! h
      have check : ∀ i : Fin 47, (i : ℕ).Prime → (i : ℕ) ≠ 2 → 3 ∣ (i : ℕ)+1 →
          (i : ℕ) ≠ 5 → (i : ℕ) ≠ 11 → (i : ℕ) ≠ 17 → (i : ℕ) ≠ 23 → (i : ℕ)=29 ∨ (i : ℕ)=41 := by decide +kernel
      rcases check ⟨q,by omega⟩ hpr h2 h3d h5 a b e with hq'|hq'
      · change q=29 at hq'; subst q
        exact absurd (only3 29 hq 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      · change q=41 at hq'; subst q
        exact absurd (only3 41 hq 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have hh := (shape hpr h3).2.trans (B_anti (by norm_num) ge)
    norm_num [w,corr,h5,a,b,e,C] at hh ⊢
    exact hh
  have bdd := Finset.prod_le_prod (fun q hq => (by
    have hh := (shape (hp q hq).1 (hp q hq).2.2.1).1
    have : (0 : ℚ) ≤ 1/(q : ℚ) := by positivity
    linarith : 0 ≤ beta q)) hq
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum] at bdd
  have ht := pow_le_pow_right₀ hunit budget
  have h11 := hcorr 11 (by decide); have h17 := hcorr 17 (by decide); have h23 := hcorr 23 (by decide)
  have s11 := hpos 11 (by decide); have s17 := hpos 17 (by decide); have s23 := hpos 23 (by decide)
  have s5 := hpos 5 (by decide)
  have hfive : (∏ q ∈ Z, corr 5 q) = (if 5∈Z then d 5 else 1) := by simp only [corr,prod_ite_eq']
  have hnon5 : 0 ≤ (if 5∈Z then d 5 else 1) := hfive ▸ s5
  rw [hfive] at bdd
  by_cases five : 5 ∈ Z
  · rw [if_pos five] at bdd ⊢
    exact bdd.trans (by gcongr <;> first | assumption | positivity | norm_num [C,d,beta,w])
  · rw [if_neg five] at bdd ⊢
    exact bdd.trans (by gcongr <;> first | assumption | positivity | norm_num [C,d,beta,w])

set_option maxHeartbeats 2000000 in
theorem small_mem {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (ha : 10 ≤ a) : 5 ∈ P ∧ 7 ∈ P := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^7 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := by simp
  have ne3 : ∀ p ∈ P, p ≠ 3 := fun p hp h => h3 (h ▸ hp)
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP hK E
  have h547 := s7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h137 := s1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 h547 (by norm_num)
  obtain ⟨L,hLP,hlf,main⟩ := master_gen hP hK (by norm_num) E beta
    (fun p hp => shape (hP p hp).1 (ne3 p hp)) (fun p hp c hc hd _ hne => step (hP p hp).1 (ne3 p hp) (ne3 c hc) hd hne)
  let good := fun q : ℕ => ∃ k : ℕ, q+1 = 2^k
  let M := L.filter good
  let Z := L.filter fun q => ¬good q
  have inZ : ∀ q ∈ Z, q ∈ L := fun q h => (mem_filter.mp h).1
  have only3 : ∀ q ∈ Z, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 → p=3 := fun q h p hp h2 hd =>
    mem_singleton.mp (hlf q (inZ q h) p hp h2 hd)
  have hZd : ∀ q ∈ Z, 3 ∣ q+1 := by
    intro q h
    by_contra hno
    apply (mem_filter.mp h).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    exact hno (only3 q h c hc hc2 hd ▸ hd)
  have h137Z : 137 ∉ Z := by
    intro h; exact absurd (only3 137 h 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have budget : ∑ q ∈ Z, w q ≤ 6 := by
    by_contra! bad
    have ad : 3^(∑ q ∈ Z, w q) ∣ ∏ q ∈ Z, (q+1) := by
      rw [← prod_pow_eq_pow_sum]
      apply prod_dvd_prod_of_dvd (fun q => 3 ^ w q) (fun q => q + 1)
      intro q h; by_cases eq : q=17
      · subst q; norm_num [w]
      · simpa [w,eq] using hZd q h
    have sub : insert 137 Z ⊆ P := insert_subset h137 (fun q hq => hLP (inZ q hq))
    apply budget_kernel3 hP h3 E sub
    rw [prod_insert h137Z]
    apply dvd_mul_of_dvd_right
    have h7 : 3^7 ∣ ∏ q ∈ Z, (q+1) := (pow_dvd_pow 3 (by omega : 7 ≤ ∑ q ∈ Z,w q)).trans ad
    rw [show (3 : ℕ) ^ (7 + 1) = 3 * 3^7 by decide]
    exact mul_dvd_mul (by norm_num : 3 ∣ 137+1) h7
  have zb := z_bound Z (fun q h => ⟨(hP q (hLP (inZ q h))).1,(hP q (hLP (inZ q h))).2,ne3 q (hLP (inZ q h)),hZd q h⟩) only3 budget
  let mu := fun q : ℕ => if q=7 ∧ 7∉P then (1:ℚ) else beta q
  have same (q : ℕ) (h : q∈M) : mu q=beta q := by
    have hq := hLP (mem_filter.mp h).1
    have no : ¬ (q=7 ∧ 7∉P) := by
      rintro ⟨rfl,h7⟩; exact h7 hq
    simp only [mu,if_neg no]
  have mb : ∏ q ∈ M,beta q ≤ (mu 3*mu 7*mu 31*mu 127)*(2048/2047) := by
    rw [Finset.prod_congr rfl fun q h => (same q h).symm]
    apply mersenne_bound mu M
    · exact fun q h => (hP q (hLP (mem_filter.mp h).1)).1
    · exact fun q h => (mem_filter.mp h).2
    · intro q h
      change 0 < mu q ∧ mu q ≤ _
      rw [same q h]
      have hh := shape (hP q (hLP (mem_filter.mp h).1)).1 (ne3 q (hLP (mem_filter.mp h).1))
      exact ⟨lt_of_lt_of_le (by positivity) hh.1,hh.2⟩
    · by_cases h7 : 7∈P <;> norm_num [mu,beta,B,h7]
  have split := prod_filter_mul_prod_filter_not L good beta
  change (∏ q ∈ M,beta q)*(∏ q ∈ Z,beta q) = _ at split
  rw [← split] at main
  have ht : 1 + 1 / (2 : ℚ) ^ a ≤ 1025/1024 := by
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    have h := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h ⊢ <;> linarith
  have posZ : 0 ≤ ∏ q ∈ Z,beta q := prod_nonneg fun q h => by
    have hh := (shape (hP q (hLP (inZ q h))).1 (ne3 q (hLP (inZ q h)))).1
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have posM : 0 ≤ ∏ q ∈ M,beta q := prod_nonneg fun q h => by
    have hp := hLP (mem_filter.mp h).1
    have hh := (shape (hP q hp).1 (ne3 q hp)).1
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have both := mul_le_mul mb zb posZ (by by_cases h7 : 7∈P <;> norm_num [mu,beta,B,h7])
  have main' := main.trans (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) both (mul_nonneg posM posZ) (by positivity))
  constructor
  · by_contra h5
    have h5z : 5∉Z := fun hz => h5 (hLP (inZ 5 hz))
    by_cases h7 : 7∈P <;> norm_num [mu,beta,B,w,C,d,h5z,h7] at main'
  · by_contra h7
    by_cases h5z : 5∈Z <;> norm_num [mu,beta,B,w,C,d,h5z,h7] at main' 

end ThreeSevenSmall

namespace ThreeSevenSeedCount

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

theorem product_mod_three (S : Finset ℕ) (h : ∀ p ∈ S, p % 3 ≠ 0) :
    (∏ p ∈ S, p) % 3 = if (S.filter (fun p => p % 3 = 2)).card % 2 = 0 then 1 else 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hmod := h p (Finset.mem_insert_self p S)
    have hrest := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have hn : p ∉ S.filter (fun q => q % 3 = 2) := fun hh => hp (Finset.mem_filter.mp hh).1
    rw [Finset.prod_insert hp, Nat.mul_mod, hrest]
    by_cases htwo : p % 3 = 2
    · rw [Finset.filter_insert, if_pos htwo, Finset.card_insert_of_notMem hn, htwo]
      split_ifs <;> omega
    · have hone : p % 3 = 1 := by omega
      rw [Finset.filter_insert, if_neg htwo, hone]
      split_ifs <;> omega

theorem squarefree_mod_three_count {n : ℕ} (hs : Squarefree n) (hm : n % 3 = 2) :
    Odd ((n.primeFactors.filter (fun p => p % 3 = 2)).card) := by
  have hn : ∀ p ∈ n.primeFactors, p % 3 ≠ 0 := by
    intro p hp hzero
    have hdiv : 3 ∣ n := (Nat.dvd_of_mod_eq_zero hzero).trans (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hh := product_mod_three n.primeFactors hn
  rw [Nat.prod_primeFactors_of_squarefree hs, hm] at hh
  have hpar : (n.primeFactors.filter (fun p => p % 3 = 2)).card % 2 ≠ 0 := by
    intro he
    rw [if_pos he] at hh
    omega
  refine ⟨(n.primeFactors.filter (fun p => p % 3 = 2)).card / 2, ?_⟩
  omega

theorem successor_product_divisibility (S : Finset ℕ) (h : ∀ p ∈ S, 3 ∣ p + 1) :
    3 ^ S.card ∣ ∏ p ∈ S, (p + 1) := by
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ h

theorem disjoint_budget {a e j : ℕ} {P T Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hT : T ⊆ P) (hQ : Q ⊆ P) (hd : Disjoint T Q)
    (ht : ∀ p ∈ T, 3 ∣ p + 1) (hq : 3 ^ j ∣ ∏ p ∈ Q, (p + 1)) :
    T.card + j ≤ e := by
  have hprod : 3 ^ (T.card + j) ∣ ∏ p ∈ T ∪ Q, (p + 1) := by
    rw [Finset.prod_union hd, pow_add]
    exact mul_dvd_mul (successor_product_divisibility T ht) hq
  by_contra! h
  exact budget_kernel3 hP h3P E (Finset.union_subset hT hQ)
    ((pow_dvd_pow 3 (show e + 1 ≤ T.card + j by omega)).trans (hprod.mul_left _))

theorem seed_count {a : ℕ} {P : Finset ℕ} (ha : 0 < a) (h4 : 4 ∣ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    let T := (2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)
    Squarefree (2 ^ a + 1) ∧ T ⊆ P ∧ Odd T.card ∧ T.card ≤ 5 ∧ (5 ∈ P → T.card ≤ 4) := by
  let T := (2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)
  change Squarefree (2 ^ a + 1) ∧ T ⊆ P ∧ Odd T.card ∧ T.card ≤ 5 ∧ (5 ∈ P → T.card ≤ 4)
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, _, S4, S5, _, S7, _⟩ := facts hP hK E
  obtain ⟨k, hk⟩ := h4
  have hmod3 : (2 ^ a + 1) % 3 = 2 := by
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hmod5 : (2 ^ a + 1) % 5 = 2 := by
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have htwo_pow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
  have n2 : ¬ 2 ∣ 2 ^ a + 1 := by omega
  have n3 : ¬ 3 ∣ 2 ^ a + 1 := by omega
  have hsf : Squarefree (2 ^ a + 1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hs
    have hd : p ∣ 2 ^ a + 1 := (dvd_mul_right p p).trans hs
    exact S5 p hp (fun he => n2 (he ▸ hd)) (hnz (fun he => n3 (he ▸ hd))) hs
  have hdof {p : ℕ} (hp : p ∈ T) : p ∣ 2 ^ a + 1 :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hsP : T ⊆ P := by
    intro p hp
    have hd := hdof hp
    exact S2 p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (fun he => n2 (he ▸ hd)) (hnz (fun he => n3 (he ▸ hd))) hd
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
  have n137 : 137 ∉ T := fun hh =>
    S4 137 (by norm_num) (by norm_num) (hnz (by norm_num)) (hdof hh) 547 g547 (by norm_num)
  have n23 : 23 ∉ T := fun hh =>
    S4 23 (by norm_num) (by norm_num) (hnz (by norm_num)) (hdof hh) 137 g137 (by norm_num)
  have n5 : 5 ∉ T := by
    intro hh
    have hd := hdof hh
    omega
  have hdiv := successor_product_divisibility T (by
    intro p hp
    have hmod : p % 3 = 2 := (Finset.mem_filter.mp hp).2
    omega)
  have budget : T ⊆ P ∧ 3 ^ T.card ∣ (2 ^ a + 1) * ∏ p ∈ T, (p + 1) :=
    ⟨hsP, hdiv.mul_left _⟩
  have b1 := bud_cons budget g137 n137 (by norm_num : 3 ^ 1 ∣ 137 + 1)
  have b2 := bud_cons b1 g23 (by simp [n23]) (by norm_num : 3 ^ 1 ∣ 23 + 1)
  refine ⟨hsf, hsP, squarefree_mod_three_count hsf hmod3, ?_, ?_⟩
  · by_contra! h
    exact budget_kernel3 hP h3P E b2.1 ((pow_dvd_pow 3 (show 7 + 1 ≤ T.card + 1 + 1 by omega)).trans b2.2)
  · intro g5
    have b3 := bud_cons b2 g5 (by simp [n5]) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    by_contra! h
    exact budget_kernel3 hP h3P E b3.1 ((pow_dvd_pow 3 (show 7 + 1 ≤ T.card + 1 + 1 + 1 by omega)).trans b3.2)

end ThreeSevenSeedCount

namespace ThreeSevenLayers

/-- A unique prime 2 mod 3 in the seed divides every sub-seed with an even
exponent whose odd multiple is the original exponent. -/
theorem unique_layer {a q : ℕ}
    (unique : ∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 3 = 2 → p = q)
    {d : ℕ} (even : 2 ∣ d) (layer : a % (2*d) = d) : q ∣ 2 ^ d + 1 := by
  have mod3 : (2 ^ d + 1) % 3 = 2 := by
    obtain ⟨k, rfl⟩ := even
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨p, hp, hd, hp3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ mod3
  have ha : p ∣ 2^a + 1 := hd.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul layer)
  simpa only [unique p hp ha hp3] using hd

end ThreeSevenLayers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3

/-- Uniform bound when every even sub-exponent with odd quotient has the
same distinguished prime divisor, and it is the only seed prime equal to
two modulo three. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
  n.factorization 3 = 7 → 1048576 ∣ padicValNat 2 n →
  5 ∣ n → 7 ∣ n → Squarefree (2 ^ padicValNat 2 n + 1) →
  (∀ r ∈ ({36,61,77,90,125,178,184,226,459} : Finset ℕ),
    padicValNat 2 n % (2 * 2 ^ r) ≠ 2 ^ r) →
  (∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → p % 3 = 2 → p = q) ∧
    ∀ d : ℕ, 2 ∣ d → padicValNat 2 n % (2*d) = d → q ∣ 2 ^ d + 1) →
  padicValNat 2 n ≤ A

/-- Uniform bound for seeds with three distinct prime factors equal to
two modulo three. Each costs at least one of the seven copies of three. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
  n.factorization 3 = 7 → 1048576 ∣ padicValNat 2 n →
  5 ∣ n → 7 ∣ n → Squarefree (2 ^ padicValNat 2 n + 1) →
  (∀ r ∈ ({36,61,77,90,125,178,184,226,459} : Finset ℕ),
    padicValNat 2 n % (2 * 2 ^ r) ≠ 2 ^ r) →
  (((2 ^ padicValNat 2 n + 1).primeFactors).filter (fun p => p % 3 = 2)).card = 3 →
  padicValNat 2 n ≤ A

private theorem singleton_layers {a : ℕ}
    (hc : (((2^a + 1).primeFactors).filter fun p => p % 3 = 2).card = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2 ^ a + 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → p % 3 = 2 → p = q) ∧
      ∀ d : ℕ, 2 ∣ d → a % (2*d) = d → q ∣ 2 ^ d + 1 := by
  obtain ⟨q, ht⟩ := Finset.card_eq_one.mp hc
  have memq : q ∈ ((2^a + 1).primeFactors.filter fun p => p % 3 = 2) := by
    rw [ht]; exact Finset.mem_singleton_self _
  obtain ⟨primeq, remq⟩ := Finset.mem_filter.mp memq
  have uniq (p : ℕ) (hp : p.Prime) (hd : p ∣ 2^a+1) (hm : p%3=2) : p=q := by
    have inside : p ∈ ((2^a + 1).primeFactors.filter fun p => p%3=2) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by positivity⟩, hm⟩
    rw [ht] at inside
    exact Finset.mem_singleton.mp inside
  exact ⟨q, Nat.prime_of_mem_primeFactors primeq, remq, Nat.dvd_of_mem_primeFactors primeq, uniq,
    fun _ hd h => ThreeSevenLayers.unique_layer uniq hd h⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨A₁, one⟩ ⟨A₃, three⟩
  refine ⟨max A₁ A₃, ?_⟩
  intro n h hiff he hd
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let T := (2 ^ a + 1).primeFactors.filter (fun p => p % 3 = 2)
  have hn : n ≠ 0 := h.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have lt : ¬ 2 ≤ n.factorization p := fun hh =>
      h3 ((hiff p).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn).mpr hh⟩)
    omega
  have d3 : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have p3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn⟩
  obtain ⟨hp, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    h p3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  have np : 3 ∉ P := by simp [P]
  have hd' : 1048576 ∣ a := hd
  by_cases hz : a = 0
  · change a ≤ _; omega
  have pos : 0 < a := Nat.pos_of_ne_zero hz
  have large : 1048576 ≤ a := Nat.le_of_dvd pos hd'
  obtain ⟨g5, g7⟩ := ThreeSevenSmall.small_mem hp np E (by change 10 ≤ a; omega)
  have d5 : 5 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp g5).1)
  have d7 : 7 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp g7).1)
  have four : 4 ∣ a := (by decide : 4 ∣ 1048576).trans hd'
  obtain ⟨square, _, odd, _, bound⟩ := ThreeSevenSeedCount.seed_count pos four hp np E
  have tight : T.card ≤ 4 := bound g5
  change Odd T.card at odd
  obtain ⟨k,hk⟩ := odd
  have cases : T.card = 1 ∨ T.card = 3 := by omega
  have sieve := ThreeSevenFermat23.excludes_levels h hiff he
  rcases cases with c | c
  · exact (one n h hiff he hd d5 d7 square sieve (singleton_layers c)).trans (le_max_left _ _)
  · exact (three n h hiff he hd d5 d7 square sieve c).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3
