import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @cole-dexter
--
-- Setting: n unitary perfect, 3 the only repeated odd prime, e = v_3(n) > 800, e = 4 mod 8,
-- a = v_2(n).  Balance: (2^a+1)(1+3^e) prod_{p in P} (p+1) = 2^(a+1) 3^e prod_{p in P} p with P the
-- simple odd primes of n.  Since e = 4 mod 8, 82 = 1+3^4 divides 1+3^e, so the simple prime 41 has
-- its unique source in 1+3^e and the simple prime 7 has its unique source in 41+1 = 42.
-- The parent used this only for seed primes r = 6 mod 7 dividing 2^a+1 and for d = 6, 16.
-- Proved here (lemmas kill_d*): a is no odd multiple of any d in a new list of 45 values
-- (15, 17, 19, 202, 206, ...).  If it were, 2^d+1 divides 2^a+1 and forces a chain of simple
-- primes c | p+1 that ends in a second source of 7 or 41, or in a square or a doubled source of
-- another prime outside 2, 3.  Examples: d = 15: 331 | 2^15+1, 83 | 332, 7 | 84;
-- d = 17: 43691 | 2^17+1, 331 | 43692; d = 19: 174763 | 2^19+1, 43691 | 174764.
-- What is left: a odd (H1) and a even (H2), each with the new exclusions as an extra hypothesis.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1 (balance_of_only_three dvd_41_three_pow)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 800 < n.factorization 3 → n.factorization 3 % 8 = 4 → padicValNat 2 n % 12 ≠ 6 → padicValNat 2 n % 32 ≠ 16 → padicValNat 2 n % 4096 ≠ 2048 → (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) → (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) → n.factorization 3 % (r - 1) ≠ (r - 1) / 2) → (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) → (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → (∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n % 2 = 1 → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → 800 < n.factorization 3 → n.factorization 3 % 8 = 4 → padicValNat 2 n % 12 ≠ 6 → padicValNat 2 n % 32 ≠ 16 → padicValNat 2 n % 4096 ≠ 2048 → (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) → padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) → (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) → n.factorization 3 % (r - 1) ≠ (r - 1) / 2) → (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) → (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → (∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) → padicValNat 2 n % 2 = 0 → padicValNat 2 n ≤ A

theorem kill_d15 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 15 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g331 : 331 ∈ P := S2 331 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 331 ∣ 2 ^ 15 + 1).trans hd)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 17 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g43691 : 43691 ∈ P := S2 43691 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 43691 ∣ 2 ^ 17 + 1).trans hd)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 43691 g43691 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 19 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g174763 : 174763 ∈ P := S2 174763 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 174763 ∣ 2 ^ 19 + 1).trans hd)
  have g43691 : 43691 ∈ P := S1 43691 (by norm_num) (by norm_num) (hnz (by norm_num)) 174763 g174763 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 43691 g43691 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 83 g83 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d202 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 202 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g809 : 809 ∈ P := S2 809 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 809 ∣ 2 ^ 202 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 202 + 1).trans hd) 809 g809 (by norm_num)

theorem kill_d206 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 206 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g41201 : 41201 ∈ P := S2 41201 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 41201 ∣ 2 ^ 206 + 1).trans hd)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 41201 g41201 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d214 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 214 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g843589 : 843589 ∈ P := S2 843589 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 843589 ∣ 2 ^ 214 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 214 + 1).trans hd) 843589 g843589 (by norm_num)

theorem kill_d218 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 218 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5669 : 5669 ∈ P := S2 5669 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5669 ∣ 2 ^ 218 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 218 + 1).trans hd) 5669 g5669 (by norm_num)

theorem kill_d226 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 226 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g58309 : 58309 ∈ P := S2 58309 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 58309 ∣ 2 ^ 226 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 226 + 1).trans hd) 58309 g58309 (by norm_num)

theorem kill_d227 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 227 + 1 ∣ 2 ^ m + 1) : False := by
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
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 232 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5569 : 5569 ∈ P := S2 5569 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5569 ∣ 2 ^ 232 + 1).trans hd)
  have g929 : 929 ∈ P := S2 929 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 929 ∣ 2 ^ 232 + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 929 g929 5569 g5569 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d233 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 233 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g27961 : 27961 ∈ P := S2 27961 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 27961 ∣ 2 ^ 233 + 1).trans hd)
  exact S8 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41 27961 g27961 (by norm_num)

theorem kill_d236 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 236 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1889 : 1889 ∈ P := S2 1889 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1889 ∣ 2 ^ 236 + 1).trans hd)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 1889 g1889 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d239 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 239 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g340337 : 340337 ∈ P := S2 340337 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 340337 ∣ 2 ^ 239 + 1).trans hd)
  have g433 : 433 ∈ P := S1 433 (by norm_num) (by norm_num) (hnz (by norm_num)) 340337 g340337 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 433 g433 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d244 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 244 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g977 : 977 ∈ P := S2 977 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 977 ∣ 2 ^ 244 + 1).trans hd)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 977 g977 (by norm_num)
  exact S8 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41 163 g163 (by norm_num)

theorem kill_d248 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 248 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g8929 : 8929 ∈ P := S2 8929 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 8929 ∣ 2 ^ 248 + 1).trans hd)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 8929 g8929 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8929 g8929 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d253 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 253 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4049 : 4049 ∈ P := S2 4049 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 4049 ∣ 2 ^ 253 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4049 g4049 (by norm_num)

theorem kill_d254 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 254 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g509 : 509 ∈ P := S2 509 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 509 ∣ 2 ^ 254 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 254 + 1).trans hd) 509 g509 (by norm_num)

theorem kill_d263 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 263 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1579 : 1579 ∈ P := S2 1579 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1579 ∣ 2 ^ 263 + 1).trans hd)
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1579 g1579 79 g79 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d268 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 268 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g75041 : 75041 ∈ P := S2 75041 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 75041 ∣ 2 ^ 268 + 1).trans hd)
  have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 75041 g75041 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d274 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 274 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g189061 : 189061 ∈ P := S2 189061 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 189061 ∣ 2 ^ 274 + 1).trans hd)
  have g94531 : 94531 ∈ P := S1 94531 (by norm_num) (by norm_num) (hnz (by norm_num)) 189061 g189061 (by norm_num)
  have g23633 : 23633 ∈ P := S1 23633 (by norm_num) (by norm_num) (hnz (by norm_num)) 94531 g94531 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 23633 g23633 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d278 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 278 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1408349 : 1408349 ∈ P := S2 1408349 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1408349 ∣ 2 ^ 278 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1408349 g1408349 (by norm_num)

theorem kill_d283 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 283 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1699 : 1699 ∈ P := S2 1699 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1699 ∣ 2 ^ 283 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1699 g1699 (by norm_num)

theorem kill_d284 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 284 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1433633 : 1433633 ∈ P := S2 1433633 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1433633 ∣ 2 ^ 284 + 1).trans hd)
  have g238939 : 238939 ∈ P := S1 238939 (by norm_num) (by norm_num) (hnz (by norm_num)) 1433633 g1433633 (by norm_num)
  have g2273 : 2273 ∈ P := S2 2273 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2273 ∣ 2 ^ 284 + 1).trans hd)
  have g379 : 379 ∈ P := S1 379 (by norm_num) (by norm_num) (hnz (by norm_num)) 2273 g2273 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 379 g379 238939 g238939 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d296 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 296 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g80513 : 80513 ∈ P := S2 80513 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 80513 ∣ 2 ^ 296 + 1).trans hd)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 80513 g80513 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d298 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 298 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1789 : 1789 ∈ P := S2 1789 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 1789 ∣ 2 ^ 298 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 298 + 1).trans hd) 1789 g1789 (by norm_num)

theorem kill_d299 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 299 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2393 : 2393 ∈ P := S2 2393 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2393 ∣ 2 ^ 299 + 1).trans hd)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 2393 g2393 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d316 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 316 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g994769 : 994769 ∈ P := S2 994769 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 994769 ∣ 2 ^ 316 + 1).trans hd)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 994769 g994769 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d326 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 326 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g653 : 653 ∈ P := S2 653 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 653 ∣ 2 ^ 326 + 1).trans hd)
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 653 g653 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 326 + 1).trans hd) 109 g109 (by norm_num)

theorem kill_d331 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 331 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5297 : 5297 ∈ P := S2 5297 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5297 ∣ 2 ^ 331 + 1).trans hd)
  have g883 : 883 ∈ P := S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297 g5297 (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 883 g883 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d332 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 332 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g11953 : 11953 ∈ P := S2 11953 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 11953 ∣ 2 ^ 332 + 1).trans hd)
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 11953 g11953 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 139 g139 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d337 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 337 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g21569 : 21569 ∈ P := S2 21569 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 21569 ∣ 2 ^ 337 + 1).trans hd)
  have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 21569 g21569 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 21569 g21569 719 g719 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d344 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 344 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4129 : 4129 ∈ P := S2 4129 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 4129 ∣ 2 ^ 344 + 1).trans hd)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 4129 g4129 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d367 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 367 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2203 : 2203 ∈ P := S2 2203 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2203 ∣ 2 ^ 367 + 1).trans hd)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2203 g2203 (by norm_num)
  have g19819 : 19819 ∈ P := S2 19819 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 19819 ∣ 2 ^ 367 + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19819 g19819 19 g19 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d373 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 373 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g60427 : 60427 ∈ P := S2 60427 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 60427 ∣ 2 ^ 373 + 1).trans hd)
  have g15107 : 15107 ∈ P := S1 15107 (by norm_num) (by norm_num) (hnz (by norm_num)) 60427 g60427 (by norm_num)
  have g1259 : 1259 ∈ P := S1 1259 (by norm_num) (by norm_num) (hnz (by norm_num)) 15107 g15107 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 1259 g1259 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d382 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 382 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g3821 : 3821 ∈ P := S2 3821 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 3821 ∣ 2 ^ 382 + 1).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3821 g3821 (by norm_num)

theorem kill_d386 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 386 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g3089 : 3089 ∈ P := S2 3089 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 3089 ∣ 2 ^ 386 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 386 + 1).trans hd) 3089 g3089 (by norm_num)

theorem kill_d394 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 394 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4729 : 4729 ∈ P := S2 4729 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 4729 ∣ 2 ^ 394 + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by decide : 5 ∣ 2 ^ 394 + 1).trans hd) 4729 g4729 (by norm_num)

theorem kill_d397 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 397 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g13499 : 13499 ∈ P := S2 13499 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 13499 ∣ 2 ^ 397 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 13499 g13499 (by norm_num)

theorem kill_d412 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 412 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g454849 : 454849 ∈ P := S2 454849 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 454849 ∣ 2 ^ 412 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 454849 g454849 (by norm_num)

theorem kill_d419 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 419 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5867 : 5867 ∈ P := S2 5867 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5867 ∣ 2 ^ 419 + 1).trans hd)
  have g163 : 163 ∈ P := S1 163 (by norm_num) (by norm_num) (hnz (by norm_num)) 5867 g5867 (by norm_num)
  exact S8 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41 163 g163 (by norm_num)

theorem kill_d421 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 421 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4211 : 4211 ∈ P := S2 4211 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 4211 ∣ 2 ^ 421 + 1).trans hd)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 4211 g4211 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 13 g13 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d436 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 436 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g598193 : 598193 ∈ P := S2 598193 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 598193 ∣ 2 ^ 436 + 1).trans hd)
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 598193 g598193 (by norm_num)
  have g41 : 41 ∈ P := S7 41 (by norm_num) (by norm_num) (hnz (by norm_num)) h41
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 41 g41 167 g167 (by norm_num) (by norm_num)) (by norm_num)

theorem kill_d446 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 446 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g11597 : 11597 ∈ P := S2 11597 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 11597 ∣ 2 ^ 446 + 1).trans hd)
  have g1933 : 1933 ∈ P := S1 1933 (by norm_num) (by norm_num) (hnz (by norm_num)) 11597 g11597 (by norm_num)
  have g967 : 967 ∈ P := S1 967 (by norm_num) (by norm_num) (hnz (by norm_num)) 1933 g1933 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 967 g967 (by norm_num)

theorem kill_d454 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 454 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5449 : 5449 ∈ P := S2 5449 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 5449 ∣ 2 ^ 454 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5449 g5449 (by norm_num)

theorem kill_d458 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∣ 1 + 3 ^ e) (hd : 2 ^ 458 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2749 : 2749 ∈ P := S2 2749 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by decide : 2749 ∣ 2 ^ 458 + 1).trans hd)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2749 g2749 (by norm_num)

theorem two_adic_residues_new {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (he : e % 8 = 4) :
    ∀ d ∈ ({15,17,19,202,206,214,218,226,227,232,233,236,239,244,248,253,254,263,268,274,278,283,284,296,298,299,316,326,331,332,337,344,367,373,382,386,394,397,412,419,421,436,446,454,458} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have h41 := dvd_41_three_pow he
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_d15 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d17 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d19 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d202 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d206 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d214 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d218 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d226 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d227 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d232 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d233 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d236 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d239 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d244 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d248 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d253 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d254 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d263 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d268 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d274 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d278 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d283 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d284 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d296 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d298 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d299 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d316 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d326 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d331 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d332 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d337 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d344 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d367 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d373 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d382 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d386 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d394 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d397 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d412 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d419 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d421 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d436 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d446 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d454 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)
  · exact fun h => kill_d458 hP E h41 (two_pow_add_one_dvd_of_odd_mul h)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff hbig he c1 c2 c3 c4 c5 c6 c7 c8 => ?_⟩
  obtain ⟨P, hP, E⟩ := balance_of_only_three h hiff
  have rnew := two_adic_residues_new hP E he
  rcases Nat.even_or_odd (padicValNat 2 n) with hev | hodd
  · exact (h2 n h hiff hbig he c1 c2 c3 c4 c5 c6 c7 c8 rnew (Nat.even_iff.mp hev)).trans
      (le_max_right _ _)
  · exact (h1 n h hiff hbig he c1 c2 c3 c4 c5 c6 c7 c8 rnew (Nat.odd_iff.mp hodd)).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
