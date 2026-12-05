import OMAReductions.R_OeisA250131_conjecture_1_R1
import Mathlib

/-!
# Prime divisors occurring before a composite in Shevelev's sieve

For a composite value at index `n`, its least prime divisor `p` satisfies `p² ≤ b n`.
The digit sum of a power of three is divisible by nine from exponent two onward and
has at most nine times the number of digits. Hence `2 * b n ≤ n` for `n ≥ 4`.
An occurrence of `p` before index `2*p²` therefore excludes that composite.
The tables below certify such occurrences for all 168 primes below 1009.

It remains to locate an earlier prime divisor for values with large prime factors.
For a proper prime power the earlier prime must be its base. For a value with several
prime factors any one will do. The converse argument takes the first index whose
nonunit value divides the composite, proving that the two conditions are necessary as well.

Source: OEIS A250131, Vladimir Shevelev, 2014.
-/

namespace OMA.R_OeisA250131_conjecture_1_R1_H2_R1
open OeisA250131

lemma digit_length (n : ℕ) : (Nat.digits 10 (3^n)).length ≤ n/2+1 := by
  apply (Nat.digits_length_le_iff (by decide : 1<10) _).mpr
  calc
    3^n ≤ 3^(2*(n/2)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 9^(n/2)*3 := by rw [pow_succ,pow_mul]; norm_num
    _ < 10^(n/2)*10 := by
      have h := Nat.pow_le_pow_left (by decide : 9≤10) (n/2)
      have pos : 0 < (10:ℕ)^(n/2) := by positivity
      omega
    _ = _ := by rw [pow_succ]

lemma sum_bound (l : List ℕ) (h : ∀ d∈l,d≤9) : l.sum ≤ 9*l.length := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.sum_cons,List.length_cons]
    omega

lemma a_bound {k : ℕ} (hk : 2≤k) : a k ≤ k/2+1 := by
  let d := (Nat.digits 10 (3^k)).sum
  let den := 3^(padicValNat 3 d)*2^(padicValNat 2 d)
  change d/den ≤ _
  by_cases hd : d=0
  · simp [hd]
  have h9 : 9∣d := (Nat.nine_dvd_iff _).mp (pow_dvd_pow 3 hk)
  have v : 2 ≤ padicValNat 3 d := (Nat.pow_dvd_iff_le_padicValNat (by decide : 3≠1) hd).mp h9
  have h3 : 9 ≤ 3^padicValNat 3 d := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) v
  have hd9 : 9 ≤ den := h3.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have small := (Nat.mul_le_mul_left (d/den) hd9).trans (Nat.div_mul_le_self d den)
  have ub : d ≤ 9*(Nat.digits 10 (3^k)).length := sum_bound _ (fun x hx => by
    have := Nat.digits_lt_base (by decide : 1<10) hx
    omega)
  have le := digit_length k
  omega

theorem b_bound {n : ℕ} (hn : 4≤n) : 2*b n ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 k]
  change 2*a (k+2) ≤ k+4
  have := a_bound (k:=k+2) (by omega)
  omega

/-- A table stores an occurrence index for each candidate in a short interval.
Its certificate checks primality, the deadline, and the original digit-sum definition in the kernel. -/
private theorem witness_block {offset width : ℕ} (w : Array ℕ)
    (certificate : ∀ i : Fin width, Nat.Prime (offset+i.val) →
      1 ≤ w[i.val]?.getD 0 ∧ w[i.val]?.getD 0 < 2*(offset+i.val)^2 ∧ b (w[i.val]?.getD 0) = offset+i.val)
    (i : Fin width) (hp : Nat.Prime (offset+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(offset+i.val)^2 ∧ b j = offset+i.val :=
  ⟨w[i.val]?.getD 0, certificate i hp⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_0 (i : Fin 64) (hp : Nat.Prime (0+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(0+i.val)^2 ∧ b j = 0+i.val := by
  exact witness_block #[
    0, 0, 1, 2, 0, 16, 0, 27, 0, 0, 0, 36, 0, 50, 0, 0,
    0, 64, 0, 76, 0, 0, 0, 101, 0, 0, 0, 0, 0, 119, 0, 120,
    0, 0, 0, 0, 0, 152, 0, 0, 0, 167, 0, 168, 0, 0, 0, 199,
    0, 0, 0, 0, 0, 205, 0, 0, 0, 0, 0, 232, 0, 245, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_64 (i : Fin 64) (hp : Nat.Prime (64+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(64+i.val)^2 ∧ b j = 64+i.val := by
  exact witness_block #[
    0, 0, 0, 278, 0, 0, 0, 281, 0, 279, 0, 0, 0, 0, 0, 310,
    0, 0, 0, 319, 0, 0, 0, 0, 0, 364, 0, 0, 0, 0, 0, 0,
    0, 413, 0, 0, 0, 378, 0, 391, 0, 0, 0, 440, 0, 466, 0, 0,
    0, 473, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 535
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_128 (i : Fin 64) (hp : Nat.Prime (128+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(128+i.val)^2 ∧ b j = 128+i.val := by
  exact witness_block #[
    0, 0, 0, 527, 0, 0, 0, 0, 0, 564, 0, 559, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 610, 0, 617, 0, 0, 0, 0, 0, 632, 0, 0,
    0, 0, 0, 637, 0, 0, 0, 684, 0, 0, 0, 0, 0, 715, 0, 0,
    0, 0, 0, 727, 0, 726, 0, 0, 0, 0, 0, 0, 0, 0, 0, 771
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_192 (i : Fin 64) (hp : Nat.Prime (192+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(192+i.val)^2 ∧ b j = 192+i.val := by
  exact witness_block #[
    0, 822, 0, 0, 0, 794, 0, 816, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 877, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 955,
    0, 0, 0, 919, 0, 937, 0, 0, 0, 939, 0, 0, 0, 0, 0, 964,
    0, 2002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 996, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_256 (i : Fin 64) (hp : Nat.Prime (256+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(256+i.val)^2 ∧ b j = 256+i.val := by
  exact witness_block #[
    0, 1054, 0, 0, 0, 0, 0, 1102, 0, 0, 0, 0, 0, 1086, 0, 1093,
    0, 0, 0, 0, 0, 1130, 0, 0, 0, 1165, 0, 1158, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1213, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1260, 0, 0, 0, 1243, 0, 1317, 0, 0, 0, 1290, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_320 (i : Fin 64) (hp : Nat.Prime (320+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(320+i.val)^2 ∧ b j = 320+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1354, 0, 0, 0, 0,
    0, 1364, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1447, 0, 1407, 0, 0,
    0, 2912, 0, 0, 0, 0, 0, 1440, 0, 0, 0, 0, 0, 0, 0, 1541,
    0, 0, 0, 0, 0, 1527, 0, 0, 0, 0, 0, 1603, 0, 0, 0, 1581
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_384 (i : Fin 64) (hp : Nat.Prime (384+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(384+i.val)^2 ∧ b j = 384+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 1631, 0, 0, 0, 0, 0, 0, 0, 1599, 0, 0,
    0, 1578, 0, 0, 0, 0, 0, 0, 0, 1679, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1673, 0, 1671, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1775,
    0, 1802, 0, 0, 0, 0, 0, 1834, 0, 0, 0, 1853, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_448 (i : Fin 64) (hp : Nat.Prime (448+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(448+i.val)^2 ∧ b j = 448+i.val := by
  exact witness_block #[
    0, 1836, 0, 0, 0, 0, 0, 0, 0, 1872, 0, 0, 0, 1921, 0, 1852,
    0, 0, 0, 1909, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2021,
    0, 0, 0, 0, 0, 0, 0, 1989, 0, 0, 0, 2032, 0, 0, 0, 0,
    0, 0, 0, 1988, 0, 0, 0, 2126, 0, 0, 0, 0, 0, 2044, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_512 (i : Fin 64) (hp : Nat.Prime (512+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(512+i.val)^2 ∧ b j = 512+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2148, 0, 2136, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2224, 0, 0,
    0, 0, 0, 2317, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2358, 0, 0,
    0, 0, 0, 2342, 0, 0, 0, 0, 0, 2355, 0, 2479, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_576 (i : Fin 64) (hp : Nat.Prime (576+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(576+i.val)^2 ∧ b j = 576+i.val := by
  exact witness_block #[
    0, 2382, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2394, 0, 0, 0, 0,
    0, 2453, 0, 0, 0, 0, 0, 2431, 0, 5022, 0, 0, 0, 0, 0, 2499,
    0, 0, 0, 0, 0, 2579, 0, 0, 0, 2534, 0, 2532, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 2613, 0, 0, 0, 0, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_640 (i : Fin 64) (hp : Nat.Prime (640+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(640+i.val)^2 ∧ b j = 640+i.val := by
  exact witness_block #[
    0, 2653, 0, 2554, 0, 0, 0, 2697, 0, 0, 0, 0, 0, 2776, 0, 0,
    0, 0, 0, 2731, 0, 2704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2770, 0, 0, 0, 2849, 0, 0, 0, 0, 0, 2831, 0, 0, 0, 0,
    0, 0, 0, 2833, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2848, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_704 (i : Fin 64) (hp : Nat.Prime (704+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(704+i.val)^2 ∧ b j = 704+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 2938, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2967,
    0, 0, 0, 0, 0, 0, 0, 3050, 0, 0, 0, 0, 0, 3032, 0, 0,
    0, 0, 0, 3046, 0, 0, 0, 3035, 0, 0, 0, 0, 0, 0, 0, 3122,
    0, 0, 0, 0, 0, 3092, 0, 0, 0, 3038, 0, 0, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_768 (i : Fin 64) (hp : Nat.Prime (768+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(768+i.val)^2 ∧ b j = 768+i.val := by
  exact witness_block #[
    0, 3142, 0, 0, 0, 3176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 3237, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3289, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 3396, 0, 3374, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 3412, 0, 3334, 0, 0, 0, 3425, 0, 3405, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_832 (i : Fin 64) (hp : Nat.Prime (832+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(832+i.val)^2 ∧ b j = 832+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 0, 0, 3470, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 3508, 0, 0, 0, 3506, 0, 3513, 0, 0, 0, 3597,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3615, 0, 0,
    0, 3634, 0, 3648, 0, 0, 0, 3745, 0, 0, 0, 0, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_896 (i : Fin 64) (hp : Nat.Prime (896+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(896+i.val)^2 ∧ b j = 896+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3750, 0, 0, 0, 3765,
    0, 0, 0, 0, 0, 0, 0, 3779, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 3780, 0, 0, 0, 0, 0, 0, 0, 3830, 0, 0, 0, 3881, 0, 0,
    0, 0, 0, 3948, 0, 0, 0, 0, 0, 3916, 0, 0, 0, 0, 0, 0
  ] (by decide +kernel) i hp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem prime_witnesses_960 (i : Fin 49) (hp : Nat.Prime (960+i.val)) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*(960+i.val)^2 ∧ b j = 960+i.val := by
  exact witness_block #[
    0, 0, 0, 0, 0, 0, 0, 4096, 0, 0, 0, 4064, 0, 0, 0, 0,
    0, 4073, 0, 0, 0, 0, 0, 4034, 0, 0, 0, 0, 0, 0, 0, 4035,
    0, 0, 0, 0, 0, 4120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0
  ] (by decide +kernel) i hp

/-- Each prime below 1009 appears early enough to eliminate any composite with that least factor. -/
theorem small_prime_occurrence {p : ℕ} (hp : p.Prime) (hlt : p < 1009) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 2*p^2 ∧ b j=p := by
  by_cases h0 : p < 64
  · simpa only [Nat.zero_add] using prime_witnesses_0 ⟨p,by omega⟩ (by simpa only [Nat.zero_add] using hp)
  by_cases h64 : p < 128
  · have e : 64+(p-64)=p := by omega
    simpa only [e] using prime_witnesses_64 ⟨p-64,by omega⟩ (by simpa only [e] using hp)
  by_cases h128 : p < 192
  · have e : 128+(p-128)=p := by omega
    simpa only [e] using prime_witnesses_128 ⟨p-128,by omega⟩ (by simpa only [e] using hp)
  by_cases h192 : p < 256
  · have e : 192+(p-192)=p := by omega
    simpa only [e] using prime_witnesses_192 ⟨p-192,by omega⟩ (by simpa only [e] using hp)
  by_cases h256 : p < 320
  · have e : 256+(p-256)=p := by omega
    simpa only [e] using prime_witnesses_256 ⟨p-256,by omega⟩ (by simpa only [e] using hp)
  by_cases h320 : p < 384
  · have e : 320+(p-320)=p := by omega
    simpa only [e] using prime_witnesses_320 ⟨p-320,by omega⟩ (by simpa only [e] using hp)
  by_cases h384 : p < 448
  · have e : 384+(p-384)=p := by omega
    simpa only [e] using prime_witnesses_384 ⟨p-384,by omega⟩ (by simpa only [e] using hp)
  by_cases h448 : p < 512
  · have e : 448+(p-448)=p := by omega
    simpa only [e] using prime_witnesses_448 ⟨p-448,by omega⟩ (by simpa only [e] using hp)
  by_cases h512 : p < 576
  · have e : 512+(p-512)=p := by omega
    simpa only [e] using prime_witnesses_512 ⟨p-512,by omega⟩ (by simpa only [e] using hp)
  by_cases h576 : p < 640
  · have e : 576+(p-576)=p := by omega
    simpa only [e] using prime_witnesses_576 ⟨p-576,by omega⟩ (by simpa only [e] using hp)
  by_cases h640 : p < 704
  · have e : 640+(p-640)=p := by omega
    simpa only [e] using prime_witnesses_640 ⟨p-640,by omega⟩ (by simpa only [e] using hp)
  by_cases h704 : p < 768
  · have e : 704+(p-704)=p := by omega
    simpa only [e] using prime_witnesses_704 ⟨p-704,by omega⟩ (by simpa only [e] using hp)
  by_cases h768 : p < 832
  · have e : 768+(p-768)=p := by omega
    simpa only [e] using prime_witnesses_768 ⟨p-768,by omega⟩ (by simpa only [e] using hp)
  by_cases h832 : p < 896
  · have e : 832+(p-832)=p := by omega
    simpa only [e] using prime_witnesses_832 ⟨p-832,by omega⟩ (by simpa only [e] using hp)
  by_cases h896 : p < 960
  · have e : 896+(p-896)=p := by omega
    simpa only [e] using prime_witnesses_896 ⟨p-896,by omega⟩ (by simpa only [e] using hp)
  have e : 960+(p-960)=p := by omega
  simpa only [e] using prime_witnesses_960 ⟨p-960,by omega⟩ (by simpa only [e] using hp)

/-- Proper prime powers with a large base must have been preceded by that base. -/
def H1 : Prop :=
  ∀ n p e : ℕ, 2036162 ≤ n → 1009 ≤ p → p.Prime → 2 ≤ e → b n = p^e →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ b j = p

/-- For a value with two different prime factors, one of its prime divisors must have appeared. -/
def H2 : Prop :=
  ∀ n : ℕ, 2036162 ≤ n → 1009 ≤ (b n).minFac →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b n ∧ q ∣ b n) →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (b j).Prime ∧ b j ∣ b n

/-- A composite survivor has a large least prime divisor and can occur only past the indicated index. -/
theorem composite_survivor {n : ℕ} (hn : 4 ≤ n) (hs : n ∈ sievedIndices)
    (np : ¬ (b n).Prime) : 1009 ≤ (b n).minFac ∧ 2036162 ≤ n := by
  let p := (b n).minFac
  have excl := hs.2.2
  have nz : b n ≠ 0 := by
    intro eq
    exact excl 1 ⟨le_rfl,by omega,by decide⟩ (by simp [eq])
  have pp : p.Prime := Nat.minFac_prime hs.2.1
  have sq : p^2 ≤ b n := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero nz) np
  have bn := b_bound hn
  have cut : 1009 ≤ p := by
    by_contra! lt
    obtain ⟨k,hk,early,bk⟩ := small_prime_occurrence pp lt
    exact excl k ⟨hk,by omega,bk ▸ pp.ne_one⟩ (bk ▸ Nat.minFac_dvd _)
  have lower := Nat.pow_le_pow_left cut 2
  exact ⟨cut,by omega⟩

theorem checked_range {n : ℕ} (hs : n ∈ sievedIndices) (top : n < 2036162) : (b n).Prime := by
  by_cases hn : 4 ≤ n
  · by_contra np
    exact (Nat.not_le_of_lt top) (composite_survivor hn hs np).2
  have pos := hs.1
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl | rfl | rfl
  · decide
  · decide
  · exact (hs.2.1 OeisA250131.a_1).elim

/-- The least index of a nonunit divisor always survives. This lets prime values witness every covered composite. -/
theorem prime_predecessor (prime_survivors : ∀ k ∈ sievedIndices, (b k).Prime)
    {n : ℕ} (hn : 1 ≤ n) (hne : b n ≠ 1) (np : ¬ (b n).Prime) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (b j).Prime ∧ b j ∣ b n := by
  classical
  let candidate := fun k => 1 ≤ k ∧ b k ≠ 1 ∧ b k ∣ b n
  have exists_candidate : ∃ k, candidate k := ⟨n,hn,hne,dvd_rfl⟩
  let j := Nat.find exists_candidate
  have hj : candidate j := Nat.find_spec exists_candidate
  have survives : j ∈ sievedIndices := by
    refine ⟨hj.1,hj.2.1,?_⟩
    intro k hk divides
    exact Nat.find_min exists_candidate hk.2.1 ⟨hk.1,hk.2.2,divides.trans hj.2.2⟩
  have jp := prime_survivors j survives
  have le : j ≤ n := Nat.find_min' exists_candidate ⟨hn,hne,dvd_rfl⟩
  have ne : j ≠ n := fun eq => np (eq ▸ jp)
  exact ⟨j,hj.1,lt_of_le_of_ne le ne,jp,hj.2.2⟩

/-- Both arithmetic conditions also follow from the original tail assertion. -/
theorem necessary (tail : ∀ n : ℕ, 79 < n → n ∈ sievedIndices → (b n).Prime) : H1 ∧ H2 := by
  have all_prime : ∀ k ∈ sievedIndices, (b k).Prime := by
    intro k hs
    by_cases h : 79 < k
    · exact tail k h hs
    · exact checked_range hs (by omega)
  constructor
  · intro n p e hn _ hp he eq
    have ne : b n ≠ 1 := by simp [eq,hp.ne_one,show e ≠ 0 by omega]
    have np : ¬ (b n).Prime := eq ▸ Nat.Prime.not_prime_pow he
    obtain ⟨j,pos,lt,jp,d⟩ := prime_predecessor all_prime (by omega : 1 ≤ n) ne np
    exact ⟨j,pos,lt,Nat.prime_eq_prime_of_dvd_pow jp hp (eq ▸ d)⟩
  · intro n hn _ ⟨p,q,pp,qp,ne,pd,qd⟩
    have none : b n ≠ 1 := fun eq => pp.not_dvd_one (eq ▸ pd)
    have np : ¬ (b n).Prime := fun bp =>
      ne (((Nat.prime_dvd_prime_iff_eq pp bp).mp pd).trans ((Nat.prime_dvd_prime_iff_eq qp bp).mp qd).symm)
    exact prime_predecessor all_prime (by omega) none np

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R1.H2 := by
  intro pure mixed n hn hs
  by_contra np
  obtain ⟨cut,large⟩ := composite_survivor (by omega) hs np
  let p := (b n).minFac
  have pp : p.Prime := Nat.minFac_prime hs.2.1
  have pd : p ∣ b n := Nat.minFac_dvd _
  by_cases other : ∃ q : ℕ, q.Prime ∧ q ∣ b n ∧ q ≠ p
  · obtain ⟨q,qp,qd,ne⟩ := other
    obtain ⟨j,pos,lt,jp,d⟩ := mixed n large cut ⟨p,q,pp,qp,ne.symm,pd,qd⟩
    exact hs.2.2 j ⟨pos,lt,jp.ne_one⟩ d
  · have nz : b n ≠ 0 := by
      intro eq
      exact hs.2.2 1 ⟨le_rfl,by omega,by decide⟩ (by simp [eq])
    have power := Nat.eq_prime_pow_of_unique_prime_dvd nz (p:=p) (fun {q} qp qd =>
      Classical.byContradiction fun ne => other ⟨q,qp,qd,ne⟩)
    let e := (b n).primeFactorsList.length
    have eq : b n = p^e := power
    have ge : 2 ≤ e := by
      by_contra! lt
      rcases (show e = 0 ∨ e = 1 by omega) with zero | one
      · exact hs.2.1 (by simpa [zero] using eq)
      · exact np (by rwa [eq,one,pow_one])
    obtain ⟨j,pos,lt,bj⟩ := pure n p e large cut pp ge eq
    exact hs.2.2 j ⟨pos,lt,bj ▸ pp.ne_one⟩ (bj ▸ pd)

end OMA.R_OeisA250131_conjecture_1_R1_H2_R1

