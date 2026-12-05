import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H3
-- Credit: @cole-dexter
--
-- Setting: n unitary perfect, 3 the only repeated odd prime, e = v_3(n) > 500, e = 2 mod 4,
-- a = v_2(n).  Balance: (2^a+1)(1+3^e) prod_{p in P} (p+1) = 2^(a+1) 3^e prod_{p in P} p with P the
-- simple odd primes of n.  Since e = 2 mod 4, 10 = 1+3^2 divides 1+3^e, so the simple prime 5 has
-- its unique source in 1+3^e.  Any second source of 5 is impossible.  Proved here:
--   (1) a is never 2 mod 4 (otherwise 5 divides 2^a+1 as well, and 25 divides the left side);
--   (2) a is no odd multiple of any d in a new list of 49 values (9, 11, 13, 21, 23, 44, ...):
--       2^d+1 forces a chain of simple primes ending in a second source of 5, or in another
--       repeated odd prime other than 3 (lemmas kill_d*).
-- What is left: a odd (H1) and 4 | a (H2), each with the new exclusions as an extra hypothesis.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul
  five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

def H1 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    500 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({9, 11, 13, 21, 23, 44, 73, 88, 89, 113, 136, 137, 173, 181, 200, 208, 213, 227, 232,
        233, 236, 237, 248, 263, 268, 271, 272, 283, 284, 289, 293, 301, 305, 309, 311, 316,
        321, 323, 329, 332, 337, 344, 367, 373, 381, 395, 397, 412, 417} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 2 = 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    500 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38,
        39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73, 74,
        76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116, 118,
        121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199,
        202, 206, 209, 211, 212, 214, 218, 223, 226, 227, 229, 233, 236, 239, 241, 244, 247,
        251, 254, 256, 257, 262, 263, 268, 269, 271, 274, 277, 278, 281, 283, 284, 292, 293,
        298, 302, 307, 311, 313, 314, 316, 317, 326, 331, 332, 334, 337, 346, 347, 349, 353,
        356, 358, 361, 367, 373, 379, 382, 383, 386, 388, 389, 394, 397, 398, 401, 404, 409,
        412, 419, 421, 422, 428, 431, 433, 436, 439, 443, 449, 452, 454, 457, 461, 463, 466,
        467, 478, 479, 482, 491} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({9, 11, 13, 21, 23, 44, 73, 88, 89, 113, 136, 137, 173, 181, 200, 208, 213, 227, 232,
        233, 236, 237, 248, 263, 268, 271, 272, 283, 284, 289, 293, 301, 305, 309, 311, 316,
        321, 323, 329, 332, 337, 344, 367, 373, 381, 395, 397, 412, 417} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 0 →
    padicValNat 2 n ≤ A

theorem five_dvd_core {e : ℕ} (he : e % 4 = 2) : 5 ∣ 1 + 3 ^ e :=
  (by norm_num : 5 ∣ 1 + 3 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 2) he)

theorem two_exp_not_two_mod_four {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (he : e % 4 = 2) : m % 4 ≠ 2 := by
  intro hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  refine S_sq hP hK E (c := 5) (by norm_num) (by norm_num)
    (fun h => absurd (Finset.mem_singleton.mp h) (by norm_num)) ?_
  exact (mul_dvd_mul (five_dvd_two_pow_add_one hm) (five_dvd_core he)).mul_right _

theorem kill_d9 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 9 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 19 ∣ 2 ^ 9 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 11 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g683 : 683 ∈ P := S2 683 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 683 ∣ 2 ^ 11 + 1).trans hd)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 13 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2731 ∣ 2 ^ 13 + 1).trans hd)
  have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d21 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 21 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5419 : 5419 ∈ P := S2 5419 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5419 ∣ 2 ^ 21 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 5419 g5419 (by norm_num)

theorem kill_d23 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 23 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2796203 : 2796203 ∈ P := S2 2796203 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2796203 ∣ 2 ^ 23 + 1).trans hd)
  have g5419 : 5419 ∈ P := S1 5419 (by norm_num) (by norm_num) (hnz (by norm_num)) 2796203 g2796203 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 5419 g5419 (by norm_num)

theorem kill_d44 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 44 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g353 : 353 ∈ P := S2 353 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 353 ∣ 2 ^ 44 + 1).trans hd)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 353 g353 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 59 g59 (by norm_num)

theorem kill_d73 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 73 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1753 : 1753 ∈ P := S2 1753 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1753 ∣ 2 ^ 73 + 1).trans hd)
  have g877 : 877 ∈ P := S1 877 (by norm_num) (by norm_num) (hnz (by norm_num)) 1753 g1753 (by norm_num)
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 877 g877 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 439 g439 (by norm_num)

theorem kill_d88 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 88 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g229153 : 229153 ∈ P := S2 229153 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 229153 ∣ 2 ^ 88 + 1).trans hd)
  have g114577 : 114577 ∈ P := S1 114577 (by norm_num) (by norm_num) (hnz (by norm_num)) 229153 g229153 (by norm_num)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 114577 g114577 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 59 g59 (by norm_num)

theorem kill_d89 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 89 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g179 : 179 ∈ P := S2 179 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 179 ∣ 2 ^ 89 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 179 g179 (by norm_num)

theorem kill_d113 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 113 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g227 : 227 ∈ P := S2 227 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 227 ∣ 2 ^ 113 + 1).trans hd)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d136 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 136 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g383521 : 383521 ∈ P := S2 383521 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 383521 ∣ 2 ^ 136 + 1).trans hd)
  have g113 : 113 ∈ P := S1 113 (by norm_num) (by norm_num) (hnz (by norm_num)) 383521 g383521 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 113 g113 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d137 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 137 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g15619 : 15619 ∈ P := S2 15619 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 15619 ∣ 2 ^ 137 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 15619 g15619 (by norm_num)

theorem kill_d173 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 173 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g347 : 347 ∈ P := S2 347 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 347 ∣ 2 ^ 173 + 1).trans hd)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 347 g347 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 29 g29 (by norm_num)

theorem kill_d181 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 181 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1811 : 1811 ∈ P := S2 1811 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1811 ∣ 2 ^ 181 + 1).trans hd)
  have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 1811 g1811 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d200 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 200 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1601 : 1601 ∈ P := S2 1601 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1601 ∣ 2 ^ 200 + 1).trans hd)
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 1601 g1601 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 89 g89 (by norm_num)

theorem kill_d208 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 208 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g928513 : 928513 ∈ P := S2 928513 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 928513 ∣ 2 ^ 208 + 1).trans hd)
  have g464257 : 464257 ∈ P := S1 464257 (by norm_num) (by norm_num) (hnz (by norm_num)) 928513 g928513 (by norm_num)
  have g232129 : 232129 ∈ P := S1 232129 (by norm_num) (by norm_num) (hnz (by norm_num)) 464257 g464257 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 232129 g232129 (by norm_num)

theorem kill_d213 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 213 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g102241 : 102241 ∈ P := S2 102241 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 102241 ∣ 2 ^ 213 + 1).trans hd)
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 102241 g102241 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 109 g109 (by norm_num)

theorem kill_d227 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 227 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g297371 : 297371 ∈ P := S2 297371 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 297371 ∣ 2 ^ 227 + 1).trans hd)
  have g24781 : 24781 ∈ P := S1 24781 (by norm_num) (by norm_num) (hnz (by norm_num)) 297371 g297371 (by norm_num)
  have g12391 : 12391 ∈ P := S1 12391 (by norm_num) (by norm_num) (hnz (by norm_num)) 24781 g24781 (by norm_num)
  have g1549 : 1549 ∈ P := S1 1549 (by norm_num) (by norm_num) (hnz (by norm_num)) 12391 g12391 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1549 g1549 (by norm_num)

theorem kill_d232 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 232 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g929 : 929 ∈ P := S2 929 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 929 ∣ 2 ^ 232 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 929 g929 (by norm_num)

theorem kill_d233 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 233 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g27961 : 27961 ∈ P := S2 27961 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 27961 ∣ 2 ^ 233 + 1).trans hd)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 27961 g27961 (by norm_num)
  have g467 : 467 ∈ P := S2 467 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 467 ∣ 2 ^ 233 + 1).trans hd)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 467 g467 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d236 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 236 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1889 : 1889 ∈ P := S2 1889 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1889 ∣ 2 ^ 236 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 1889 g1889 (by norm_num)

theorem kill_d237 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 237 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g647011 : 647011 ∈ P := S2 647011 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 647011 ∣ 2 ^ 237 + 1).trans hd)
  have g161753 : 161753 ∈ P := S1 161753 (by norm_num) (by norm_num) (hnz (by norm_num)) 647011 g647011 (by norm_num)
  have g26959 : 26959 ∈ P := S1 26959 (by norm_num) (by norm_num) (hnz (by norm_num)) 161753 g161753 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 26959 g26959 (by norm_num)

theorem kill_d248 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 248 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g8929 : 8929 ∈ P := S2 8929 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 8929 ∣ 2 ^ 248 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 8929 g8929 (by norm_num)

theorem kill_d263 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 263 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1579 : 1579 ∈ P := S2 1579 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1579 ∣ 2 ^ 263 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 1579 g1579 (by norm_num)

theorem kill_d268 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 268 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g75041 : 75041 ∈ P := S2 75041 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 75041 ∣ 2 ^ 268 + 1).trans hd)
  have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 75041 g75041 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 379 g379 (by norm_num)

theorem kill_d271 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 271 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1627 : 1627 ∈ P := S2 1627 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1627 ∣ 2 ^ 271 + 1).trans hd)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 1627 g1627 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d272 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 272 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5441 : 5441 ∈ P := S2 5441 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5441 ∣ 2 ^ 272 + 1).trans hd)
  have g907 : 907 ∈ P := S1 907 (by norm_num) (by norm_num) (hnz (by norm_num)) 5441 g5441 (by norm_num)
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 907 g907 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 227 g227 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d283 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 283 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1699 : 1699 ∈ P := S2 1699 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1699 ∣ 2 ^ 283 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699 g1699 (by norm_num)

theorem kill_d284 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 284 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2273 : 2273 ∈ P := S2 2273 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2273 ∣ 2 ^ 284 + 1).trans hd)
  have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2273 g2273 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 379 g379 (by norm_num)

theorem kill_d289 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 289 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g72251 : 72251 ∈ P := S2 72251 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 72251 ∣ 2 ^ 289 + 1).trans hd)
  have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 72251 g72251 (by norm_num)
  have g1077971 : 1077971 ∈ P := S2 1077971 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1077971 ∣ 2 ^ 289 + 1).trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1077971 g1077971 223 g223 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d293 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 293 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g587 : 587 ∈ P := S2 587 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 587 ∣ 2 ^ 293 + 1).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)

theorem kill_d301 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 301 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  exact S5 43 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 43 * 43 ∣ 2 ^ 301 + 1).trans hd)

theorem kill_d305 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 305 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g331841 : 331841 ∈ P := S2 331841 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 331841 ∣ 2 ^ 305 + 1).trans hd)
  have g7901 : 7901 ∈ P := S1 7901 (by norm_num) (by norm_num) (hnz (by norm_num)) 331841 g331841 (by norm_num)
  have g439 : 439 ∈ P := S1 439 (by norm_num) (by norm_num) (hnz (by norm_num)) 7901 g7901 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 439 g439 (by norm_num)

theorem kill_d309 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 309 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g619 : 619 ∈ P := S2 619 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 619 ∣ 2 ^ 309 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 619 g619 (by norm_num)

theorem kill_d311 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 311 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g64067 : 64067 ∈ P := S2 64067 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 64067 ∣ 2 ^ 311 + 1).trans hd)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 64067 g64067 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19 g19 (by norm_num)

theorem kill_d316 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 316 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g994769 : 994769 ∈ P := S2 994769 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 994769 ∣ 2 ^ 316 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 994769 g994769 (by norm_num)

theorem kill_d321 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 321 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g154723 : 154723 ∈ P := S2 154723 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 154723 ∣ 2 ^ 321 + 1).trans hd)
  have g823 : 823 ∈ P := S1 823 (by norm_num) (by norm_num) (hnz (by norm_num)) 154723 g154723 (by norm_num)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 823 g823 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (by norm_num)
  have g643 : 643 ∈ P := S2 643 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 643 ∣ 2 ^ 321 + 1).trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 643 g643 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d323 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 323 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g174763 : 174763 ∈ P := S2 174763 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 174763 ∣ 2 ^ 323 + 1).trans hd)
  exact S4 43691 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 43691 ∣ 2 ^ 323 + 1).trans hd) 174763 g174763 (by norm_num)

theorem kill_d329 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 329 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g659 : 659 ∈ P := S2 659 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 659 ∣ 2 ^ 329 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 659 g659 (by norm_num)

theorem kill_d332 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 332 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 11953 ∣ 2 ^ 332 + 1).trans hd)
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 139 g139 (by norm_num)

theorem kill_d337 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 337 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g21569 : 21569 ∈ P := S2 21569 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 21569 ∣ 2 ^ 337 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 21569 g21569 (by norm_num)

theorem kill_d344 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 344 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4129 : 4129 ∈ P := S2 4129 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 4129 ∣ 2 ^ 344 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 4129 g4129 (by norm_num)

theorem kill_d367 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 367 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g19819 : 19819 ∈ P := S2 19819 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 19819 ∣ 2 ^ 367 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 19819 g19819 (by norm_num)

theorem kill_d373 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 373 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g60427 : 60427 ∈ P := S2 60427 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 60427 ∣ 2 ^ 373 + 1).trans hd)
  have g15107 : 15107 ∈ P := S1 15107 (by norm_num) (by norm_num) (hnz (by norm_num)) 60427 g60427 (by norm_num)
  have g1259 : 1259 ∈ P := S1 1259 (by norm_num) (by norm_num) (hnz (by norm_num)) 15107 g15107 (by norm_num)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 1259 g1259 (by norm_num)

theorem kill_d381 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 381 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g3049 : 3049 ∈ P := S2 3049 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 3049 ∣ 2 ^ 381 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 3049 g3049 (by norm_num)

theorem kill_d395 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 395 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5531 : 5531 ∈ P := S2 5531 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5531 ∣ 2 ^ 395 + 1).trans hd)
  have g461 : 461 ∈ P := S1 461 (by norm_num) (by norm_num) (hnz (by norm_num)) 5531 g5531 (by norm_num)
  exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 11 ∣ 2 ^ 395 + 1).trans hd) 461 g461 (by norm_num)

theorem kill_d397 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 397 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g13499 : 13499 ∈ P := S2 13499 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 13499 ∣ 2 ^ 397 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13499 g13499 (by norm_num)

theorem kill_d412 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 412 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g454849 : 454849 ∈ P := S2 454849 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 454849 ∣ 2 ^ 412 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 454849 g454849 (by norm_num)

theorem kill_d417 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 1 + 3 ^ e) (hd : 2 ^ 417 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1694689 : 1694689 ∈ P := S2 1694689 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1694689 ∣ 2 ^ 417 + 1).trans hd)
  exact S8 5 (by norm_num) (by norm_num) (hnz (by norm_num)) h5 1694689 g1694689 (by norm_num)

theorem two_adic_residues_new {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (he : e % 4 = 2) :
    ∀ d ∈ ({9, 11, 13, 21, 23, 44, 73, 88, 89, 113, 136, 137, 173, 181, 200, 208, 213, 227, 232,
        233, 236, 237, 248, 263, 268, 271, 272, 283, 284, 289, 293, 301, 305, 309, 311, 316,
        321, 323, 329, 332, 337, 344, 367, 373, 381, 395, 397, 412, 417} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have h5 := five_dvd_core he
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_d9 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d11 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d13 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d21 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d23 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d44 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d73 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d88 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d89 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d113 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d136 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d137 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d173 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d181 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d200 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d208 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d213 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d227 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d232 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d233 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d236 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d237 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d248 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d263 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d268 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d271 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d272 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d283 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d284 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d289 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d293 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d301 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d305 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d309 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d311 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d316 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d321 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d323 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d329 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d332 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d337 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d344 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d367 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d373 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d381 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d395 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d397 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d412 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d417 hP E h5 (two_pow_add_one_dvd_of_odd_mul h)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff hbig hs1 hs2 he => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3sq := (hiff 3).mpr rfl
  have he2 : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h3sq.2.2
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [hfac] at E
  have r4 := two_exp_not_two_mod_four hP E he
  have rnew := two_adic_residues_new hP E he
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · have h4 : padicValNat 2 n % 4 = 0 := by
      have := Nat.even_iff.mp hev
      omega
    exact (h2 n h hiff hbig hs1 hs2 he rnew h4).trans (le_max_right _ _)
  · exact (h1 n h hiff hbig hs1 hs2 he rnew (Nat.odd_iff.mp hodd)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H3_R1
