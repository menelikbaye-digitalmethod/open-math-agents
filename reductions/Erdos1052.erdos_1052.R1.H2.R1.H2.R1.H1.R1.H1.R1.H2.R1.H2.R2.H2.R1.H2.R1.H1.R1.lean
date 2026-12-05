import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1
-- Credit: @ivanstambuk

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1 (dvd_of_shift_mod kill)

-- Valuation three of the exponent of 137089: 137089^8 + 1 = 2 * 2794657 * q2 with
-- q2 = 22318364151844200756591470395612513. Both primes divide n. The successor of q2 is divisible by the
-- unlisted prime 4229, so q2 is repeated with even exponent. If 2794657 has odd exponent, its
-- successor 2 * 1397329 forces 1397329, whose successor is divisible by the unlisted prime 11.

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := fun h' =>
  h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using h'))

private theorem prime_2794657 : Nat.Prime 2794657 := by
  refine lucas_primality 2794657 (7 : ZMod 2794657) ?_ (fun q hq hd => ?_)
  · rw [show 2794657 - 1 = 2794656 from by norm_num]
    reduce_mod_char
  · have e : 2794657 - 1 = [2 ^ 5, 3 ^ 1, 43 ^ 1, 677 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 2 = 1397328 from by norm_num]
      have h2 : (7 : ZMod 2794657) ^ 1397328 = ((2794656 : ℕ) : ZMod 2794657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 3 = 931552 from by norm_num]
      have h2 : (7 : ZMod 2794657) ^ 931552 = ((539733 : ℕ) : ZMod 2794657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 43 = 64992 from by norm_num]
      have h2 : (7 : ZMod 2794657) ^ 64992 = ((1375920 : ℕ) : ZMod 2794657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2794657 - 1) / 677 = 4128 from by norm_num]
      have h2 : (7 : ZMod 2794657) ^ 4128 = ((1224559 : ℕ) : ZMod 2794657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_1397329 : Nat.Prime 1397329 := by
  refine lucas_primality 1397329 (7 : ZMod 1397329) ?_ (fun q hq hd => ?_)
  · rw [show 1397329 - 1 = 1397328 from by norm_num]
    reduce_mod_char
  · have e : 1397329 - 1 = [2 ^ 4, 3 ^ 1, 43 ^ 1, 677 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 2 = 698664 from by norm_num]
      have h2 : (7 : ZMod 1397329) ^ 698664 = ((1397328 : ℕ) : ZMod 1397329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 3 = 465776 from by norm_num]
      have h2 : (7 : ZMod 1397329) ^ 465776 = ((1364805 : ℕ) : ZMod 1397329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 43 = 32496 from by norm_num]
      have h2 : (7 : ZMod 1397329) ^ 32496 = ((593408 : ℕ) : ZMod 1397329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1397329 - 1) / 677 = 2064 from by norm_num]
      have h2 : (7 : ZMod 1397329) ^ 2064 = ((1357754 : ℕ) : ZMod 1397329) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_278872587757 : Nat.Prime 278872587757 := by
  refine lucas_primality 278872587757 (2 : ZMod 278872587757) ?_ (fun q hq hd => ?_)
  · rw [show 278872587757 - 1 = 278872587756 from by norm_num]
    reduce_mod_char
  · have e : 278872587757 - 1 = [2 ^ 2, 3 ^ 2, 7 ^ 1, 17 ^ 1, 103 ^ 1, 613 ^ 1, 1031 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 2 = 139436293878 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 139436293878 = ((278872587756 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 3 = 92957529252 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 92957529252 = ((89388173911 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 7 = 39838941108 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 39838941108 = ((163425672914 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 17 = 16404269868 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 16404269868 = ((156049903856 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 103 = 2707500852 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 2707500852 = ((60554767979 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 613 = 454930812 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 454930812 = ((262988688338 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (278872587757 - 1) / 1031 = 270487476 from by norm_num]
      have h2 : (2 : ZMod 278872587757) ^ 270487476 = ((43765791808 : ℕ) : ZMod 278872587757) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_1168602335431 : Nat.Prime 1168602335431 := by
  refine lucas_primality 1168602335431 (12 : ZMod 1168602335431) ?_ (fun q hq hd => ?_)
  · rw [show 1168602335431 - 1 = 1168602335430 from by norm_num]
    reduce_mod_char
  · have e : 1168602335431 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 31 ^ 1, 83 ^ 1, 1423 ^ 1, 10639 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 2 = 584301167715 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 584301167715 = ((1168602335430 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 3 = 389534111810 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 389534111810 = ((597535390237 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 5 = 233720467086 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 233720467086 = ((824310540175 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 31 = 37696849530 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 37696849530 = ((1032855861720 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 83 = 14079546210 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 14079546210 = ((927837287568 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 1423 = 821224410 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 821224410 = ((880474866416 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1168602335431 - 1) / 10639 = 109841370 from by norm_num]
      have h2 : (12 : ZMod 1168602335431) ^ 109841370 = ((703507523957 : ℕ) : ZMod 1168602335431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem prime_22318364151844200756591470395612513 : Nat.Prime 22318364151844200756591470395612513 := by
  refine lucas_primality 22318364151844200756591470395612513 (5 : ZMod 22318364151844200756591470395612513) ?_ (fun q hq hd => ?_)
  · rw [show 22318364151844200756591470395612513 - 1 = 22318364151844200756591470395612512 from by norm_num]
    reduce_mod_char
  · have e : 22318364151844200756591470395612513 - 1 = [2 ^ 5, 3 ^ 1, 149 ^ 1, 337 ^ 1, 14207 ^ 1, 278872587757 ^ 1, 1168602335431 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 2 = 11159182075922100378295735197806256 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 11159182075922100378295735197806256 = ((22318364151844200756591470395612512 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 3 = 7439454717281400252197156798537504 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 7439454717281400252197156798537504 = ((16120194218963975438360061067704281 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 149 = 149787678871437588970412552990688 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 149787678871437588970412552990688 = ((17727650573080220247234841690537743 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 337 = 66226599857104453283654214823776 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 66226599857104453283654214823776 = ((14142860832863148598162246267765078 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 14207 = 1570941377619779035446714323616 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 1570941377619779035446714323616 = ((4138787541800125569920333499105966 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_278872587757).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 278872587757 = 80030684734390807701216 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 80030684734390807701216 = ((22317176965801134341491628790221195 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_1168602335431).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (22318364151844200756591470395612513 - 1) / 1168602335431 = 19098339507949739317152 from by norm_num]
      have h2 : (5 : ZMod 22318364151844200756591470395612513) ^ 19098339507949739317152 = ((20092143533897465529693118766447749 : ℕ) : ZMod 22318364151844200756591470395612513) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

private theorem mem_of_not_odd {n r : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hodd : n.factorization r % 2 ≠ 1) : r ∈ S := by
  have hpos := hr.factorization_pos_of_dvd hn0 hrn
  have h2 : 2 ≤ n.factorization r := by omega
  exact (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn0).mpr h2⟩

/-- Both forced primes are repeated, with even exponents. -/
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
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    n.factorization 137089 % 16 = 8 →
    22318364151844200756591470395612513 ∈ S → n.factorization 22318364151844200756591470395612513 % 2 = 0 →
    2794657 ∈ S → n.factorization 2794657 % 2 = 0 →
    padicValNat 2 n ≤ A

/-- The smaller forced prime has odd exponent, so 1397329 is repeated with even exponent. -/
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
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    274177 ∉ S → 137089 ∈ S → n.factorization 137089 % 4 ≠ 2 → n.factorization 137089 % 8 ≠ 4 →
    n.factorization 137089 % 32 ≠ 16 → n.factorization 137089 % 256 ≠ 128 →
    n.factorization 137089 % 16 = 8 →
    22318364151844200756591470395612513 ∈ S → n.factorization 22318364151844200756591470395612513 % 2 = 0 →
    n.factorization 2794657 % 2 = 1 → 1397329 ∈ S → n.factorization 1397329 % 2 = 0 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
      hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
      hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hThree
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp := ((hS 137089).mp hB).1
  have hpn : 137089 ∣ n := (dvd_pow_self 137089 (by norm_num)).trans ((hS 137089).mp hB).2.2
  have hq1n : 2794657 ∣ n := dvd_of_shift_mod (v := 3) (r := 2794657) hn hp hpn hThree
    prime_2794657 (by norm_num) (by decide)
  have hq2n : 22318364151844200756591470395612513 ∣ n :=
    dvd_of_shift_mod (v := 3) (r := 22318364151844200756591470395612513) hn hp hpn hThree
      prime_22318364151844200756591470395612513 (by norm_num) (by decide)
  have hq2odd : n.factorization 22318364151844200756591470395612513 % 2 ≠ 1 :=
    kill (v := 0) (r := 4229) hn hSmall prime_22318364151844200756591470395612513 hq2n
      (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hq2S := mem_of_not_odd hn0 hS prime_22318364151844200756591470395612513 (by norm_num) hq2n hq2odd
  by_cases hq1 : n.factorization 2794657 % 2 = 1
  · have ht : 1397329 ∣ n := dvd_of_shift_mod (v := 0) (r := 1397329) hn prime_2794657 hq1n hq1
      prime_1397329 (by norm_num) (by decide)
    have htodd : n.factorization 1397329 % 2 ≠ 1 :=
      kill (v := 0) (r := 11) hn hSmall prime_1397329 ht
        (by norm_num) (by norm_num) (by norm_num) (by decide)
    have htS := mem_of_not_odd hn0 hS prime_1397329 (by norm_num) ht htodd
    exact (h2 n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
      hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
      hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hThree
      hq2S (Nat.mod_two_ne_one.mp hq2odd) hq1 htS (Nat.mod_two_ne_one.mp htodd)).trans (le_max_right _ _)
  · have hq1S := mem_of_not_odd hn0 hS prime_2794657 (by norm_num) hq1n hq1
    exact (h1 n hn hN S hS hFloor hProd hFour h3n h5 h7 h19 hEnlarge hSixteen hSixtyFour h31
      hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq hOneTwentyEight
      hD hMb hOr hCard h8e hE32 hE128 hA hB hB4 hB8 hB32 hB256 hThree
      hq2S (Nat.mod_two_ne_one.mp hq2odd) hq1S (Nat.mod_two_ne_one.mp hq1)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
