import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-! One binary-source prime absorbs a factor of three. Removing it separates
the finite-set abundance estimate from the two remaining exponent bounds.
The factor estimates are recorded in Dolcruz's UnitaryElevenDonors.md.
The six-prime cancellation is the upstream E1052Strip identity. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)

/-- The numerical forest is independent of the unitary perfect number. -/
def H1 : Prop :=
  ∀ (b : ℕ) (R : Finset ℕ),
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (∏ p ∈ R, (p+1)) ∣ 2^b*2187*(∏ p ∈ R, p) →
    1601*(∏ p ∈ R,p) ≤ 1000*(∏ p ∈ R,(p+1)) →
    19 ∈ R ∨ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ) ⊆ R

/-- Bound the exponent on the branch containing 19. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    128 ∣ padicValNat 2 n → 19 ∣ n → padicValNat 2 n ≤ A

/-- On the other branch the finite-set estimate supplies twelve divisors. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({4, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({6, 15, 17, 19, 21, 41, 107, 113, 159, 166, 173, 178, 194, 200, 202, 206, 213, 214,
        218, 226, 227, 232, 233, 237, 239, 241, 248, 253, 254, 263, 267, 274, 278, 279, 283, 293,
        296, 298, 299, 301, 305, 309, 326, 327, 329, 331, 337, 341, 344, 365, 367, 373, 381, 382,
        386, 394, 395, 397, 398} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ n → 1000^6 < padicValNat 2 n →
    (∀ d ∈ ({419, 421, 446, 454, 458, 461, 466, 499, 502, 509, 526, 536, 538, 541, 542, 554, 557, 562, 569, 577, 586, 607, 614, 617, 622, 626, 641, 659, 661, 662, 674, 683, 698, 712, 718, 727, 746, 751, 758, 766, 769, 773, 776, 778, 787, 794, 797, 807, 808, 809, 813, 818, 821, 823, 824, 838, 856, 862, 866, 877, 878, 881, 883, 887, 898, 904, 911, 914, 922, 933, 934, 937, 941, 947, 967, 971, 974, 977, 997, 998} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →

    128 ∣ padicValNat 2 n →
    (∀ p ∈ ({5,11,23,29,31,43,47,61,71,127,283,367} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A


theorem negative_factor (n : ℕ) : n % 3 = 2 → ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    have hb3 := Nat.mod_lt b (by decide : 0 < 3)
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      by_contra! bad
      rcases (show a % 3 = 0 ∨ a % 3 = 1 by omega) with h0 | h0 <;>
        rcases (show b % 3 = 0 ∨ b % 3 = 1 by omega) with h1 | h1 <;>
        simp [h0,h1] at h
    rcases hor with h | h
    · obtain ⟨p,hp,hd,hm⟩ := ha h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩
    · obtain ⟨p,hp,hd,hm⟩ := hb h
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩

private theorem incompatible {p k d : ℕ} (hp : 2 < p) (hd : Odd d)
    (ho : (2:ℕ)^(128*d) ≡ 1 [MOD p]) (h : p ∣ 2^(128*k)+1) : False := by
  have h1 : (2 : ZMod p)^(128*k) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h
  have h2 : (2 : ZMod p)^(128*d) = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr ho
  have e : ((2 : ZMod p)^(128*k))^d = ((2 : ZMod p)^(128*d))^k := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [h1,h2,one_pow,hd.neg_one_pow] at e
  have hz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -e
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
    ((ZMod.natCast_eq_zero_iff _ _).mp hz)

theorem binary_source {a : ℕ} (ha : 128 ∣ a) (hpos : 0 < a) :
    ∃ p, p.Prime ∧ p ∣ 2^a+1 ∧ p % 3 = 2 ∧ 11777 ≤ p := by
  obtain ⟨k,rfl⟩ := ha
  have e : (2:ℕ)^(128*k) ≡ 1 [MOD 3] := by
    simpa [pow_mul] using (show (2:ℕ)^128 ≡ 1 [MOD 3] by decide).pow k
  obtain ⟨p,hp,hd,hm⟩ := negative_factor _ (show (2^(128*k)+1) % 3 = 2 by
    rw [Nat.add_mod]; change (2^(128*k) % 3 + 1) % 3 = 2
    rw [show 2^(128*k) % 3 = 1 from e])
  have hodd : p ≠ 2 := by
    intro h
    subst p
    have hpow : 2 ∣ (2:ℕ)^(128*k) := dvd_pow_self _ (by omega)
    have := Nat.dvd_sub hd hpow
    simp at this
  have hd' : p ∣ (2^k)^(2^7)+1 := by simpa [← pow_mul,Nat.mul_comm] using hd
  obtain ⟨v,hv⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hodd hd'
  norm_num at hv
  refine ⟨p,hp,hd,hm,?_⟩
  by_contra! small
  obtain ⟨t, ht⟩ : ∃ t, v = 3*t+1 := ⟨v/3, by omega⟩
  have tv : t ≤ 14 := by omega
  subst v
  interval_cases t <;> norm_num at hv <;> subst p
  · exact incompatible (p := 257) (d := 1) (by decide) (by decide) (by decide) hd
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 5 ∣ 1025) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 11 ∣ 1793) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 13 ∣ 2561) (by decide) (by decide) hp
  · apply incompatible (p := 3329) (d := 13) (by decide) (by decide) _ hd
    rw [pow_mul]
    exact ((show (2:ℕ)^128 ≡ 3095 [MOD 3329] by decide).pow 13).trans (by decide)
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 17 ∣ 4097) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 5 ∣ 4865) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 43 ∣ 5633) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 37 ∣ 6401) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 67 ∣ 7169) (by decide) (by decide) hp
  · apply incompatible (p := 7937) (d := 31) (by decide) (by decide) _ hd
    rw [pow_mul]
    exact ((show (2:ℕ)^128 ≡ 1352 [MOD 7937] by decide).pow 31).trans (by decide)
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 5 ∣ 8705) (by decide) (by decide) hp
  · apply incompatible (p := 9473) (d := 37) (by decide) (by decide) _ hd
    rw [pow_mul]
    exact ((show (2:ℕ)^128 ≡ 266 [MOD 9473] by decide).pow 37).trans (by decide)
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 7 ∣ 10241) (by decide) (by decide) hp
  · exact Nat.not_prime_of_dvd_of_ne (by decide : 101 ∣ 11009) (by decide) (by decide) hp



theorem remove_source {a s X Y : ℕ} (ha : 128 ≤ a) (hs : 11777 ≤ s)
    (hmod : s % 3 = 2) (hd : s ∣ 2^a+1)
    (H : (2^a+1)*8192*((s+1)*X) = 2^(a+1)*6561*(s*Y)) :
    X ∣ 2^(a+1)*2187*Y ∧ 1601*Y ≤ 1000*X := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨u,hu⟩ : 3 ∣ s+1 := by omega
  have product : (3*s)*(k*8192*u*X) = (3*s)*(2^(a+1)*2187*Y) := by
    calc
      _ = (s*k)*8192*((3*u)*X) := by ring
      _ = 2^(a+1)*6561*(s*Y) := by rw [← hk, ← hu, H]
      _ = _ := by ring
  have cancel := Nat.eq_of_mul_eq_mul_left (show 0 < 3*s by omega) product
  constructor
  · exact ⟨k*8192*u, by rw [← cancel]; ring⟩
  · have hx : 65536 ≤ 2^a :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ a by omega)
    have coefficient :
        1601*((2^a+1)*8192*(s+1)) ≤ 1000*(2^a*2*6561*s) := by
      obtain ⟨x,hx'⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨y,hy'⟩ := Nat.exists_eq_add_of_le hs
      rw [hx',hy']
      nlinarith only [Nat.zero_le x,Nat.zero_le y,Nat.zero_le (x*y)]
    have exact_balance : (2^a+1)*8192*(s+1)*X = (2^a*2*6561*s)*Y := by
      rw [pow_succ] at H
      simpa only [Nat.mul_assoc] using H
    have h : ((2^a+1)*8192*(s+1))*(1601*Y) ≤ ((2^a+1)*8192*(s+1))*(1000*X) :=
      calc
        _ = (1601*((2^a+1)*8192*(s+1)))*Y := by ring
        _ ≤ (1000*(2^a*2*6561*s))*Y := Nat.mul_le_mul_right _ coefficient
        _ = 1000*((2^a+1)*8192*(s+1)*X) := by rw [exact_balance]; ring
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h (by positivity)


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H3 := by
  intro forest h19 h29
  obtain ⟨A,hA⟩ := h19
  obtain ⟨B,hB⟩ := h29
  refine ⟨max A B, ?_⟩
  intro n hperfect unique he old₁ old₂ old₃ hfive lower sieve even
  let a := padicValNat 2 n
  have hn0 := hperfect.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬2 ≤ n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hperfect h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  obtain ⟨advance,seed,_,_,_,_,from3,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have fixed := E1052Strip.forced_fixed advance from3
  have stripped := E1052Strip.strip_eleven fixed E
  have ha : 128 ≤ a := by dsimp [a]; omega
  obtain ⟨s,hs,hsd,hm,hlarge⟩ := binary_source even (show 0 < a by omega)
  have hsP : s ∈ P := seed s hs (by omega) (by simpa using (show s ≠ 3 by omega)) hsd
  let Q := P \ ({7,17,67,83,331,661} : Finset ℕ)
  have hsQ : s ∈ Q := by
    refine mem_sdiff.mpr ⟨hsP, ?_⟩
    simp only [mem_insert, mem_singleton]
    omega
  let R := Q.erase s
  have reduced_balance :
      (2^a+1)*8192*((s+1)*(∏ p ∈ R,(p+1))) =
        2^(a+1)*6561*(s*(∏ p ∈ R,p)) := by
    change (2^a+1)*8192*(∏ p ∈ Q,(p+1)) = 2^(a+1)*6561*(∏ p ∈ Q,p) at stripped
    have hX := Finset.mul_prod_erase Q (fun p => p+1) hsQ
    have hY := Finset.mul_prod_erase Q (fun p => p) hsQ
    dsimp only [R]
    simpa only [hX,hY] using stripped
  obtain ⟨divisor,abundance⟩ := remove_source ha hlarge hm hsd reduced_balance
  have inside {p : ℕ} (hp : p ∈ R) : p ∈ P ∧ p ∉ ({7,17,67,83,331,661} : Finset ℕ) :=
    mem_sdiff.mp (mem_erase.mp hp).2
  have primes_in_R : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ∉ ({7,17,67,83,331,661} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpP,hf⟩ := inside hp
    exact ⟨(hP p hpP).1,(hP p hpP).2,fun e => h3P (e ▸ hpP),hf⟩
  have divides {p : ℕ} (hp : p ∈ R) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp (inside hp).1).1)
  rcases forest (a+1) R primes_in_R divisor abundance with left | right
  · exact (hA n hperfect unique he old₁ old₂ old₃ hfive lower sieve even
      (divides left)).trans (le_max_left A B)
  · exact (hB n hperfect unique he old₁ old₂ old₃ hfive lower sieve even
      (fun _ hp => divides (right hp))).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3
