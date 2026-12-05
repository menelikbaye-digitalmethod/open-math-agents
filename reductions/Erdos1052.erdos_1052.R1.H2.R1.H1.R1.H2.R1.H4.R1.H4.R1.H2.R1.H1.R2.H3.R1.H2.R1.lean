import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R1.H2
-- Credit: @7fff-zip
/-!
A sieve on the exponent a of 2.  Here a = 2u with u odd, so 5 divides 2^a + 1: 5 is a simple
prime of n and so is 3, which divides 5 + 1.  Each simple prime is produced exactly once on the
left of the balance, hence
  (i)   5 is the only simple prime p with 3 | p + 1,
  (ii)  no simple prime p has 5 | p + 1,
  (iii) no simple prime p has c^2 | p + 1 for an odd prime c other than 19.
If an odd d divides a, then 2^(2d) + 1 divides 2^a + 1, so every prime of 2^(2d) + 1 other than
19 is a simple prime of n, as is every odd prime other than 19 of its successor, and so on.
For the 69 values of d listed in the hypotheses (9 and 68 primes up to 397) a certified
chain reaches a prime excluded by (i), (ii) or (iii), so d does not divide a.  For example 19
is excluded because 229 divides 4^19 + 1 and 5 divides 230, and 9 because 109 divides 2^18 + 1
and 5 divides 110.  The prime 3 survives: if 3 divides a, then 13 divides 2^6 + 1, so 13 and
then 7 divide n.  H1 is the case 3 | a and H2 the case where 3 does not divide a.  Primes are
certified by norm_num below 3000000 and by a Lucas certificate above (prime_of_cert, restated
from the reduction ...R1.H3.R2.H1.R1.H2.R1, where it is private).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

def H1 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 = e → e % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3 ∣ padicValNat 2 n → 13 ∣ n → 7 ∣ n →
    (∀ d ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317,
      331, 337, 347, 349, 359, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 = e → e % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ d ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317,
      331, 337, 347, 349, 359, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

-- 2^k + 1 divides 2^m + 1 when m is an odd multiple of k.
theorem two_lift {m k : ℕ} (h : m % (2 * k) = k) : 2 ^ k + 1 ∣ 2 ^ m + 1 := by
  have hm : m = k * (2 * (m / (2 * k)) + 1) := by
    have := Nat.div_add_mod m (2 * k)
    rw [h] at this
    generalize m / (2 * k) = j at this ⊢
    rw [← this]; ring
  rw [hm, pow_mul]
  simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ k) 1 (⟨m / (2 * k), rfl⟩ : Odd (2 * (m / (2 * k)) + 1))

-- If 3 divides a, the root 13 of 2^6 + 1 and its child 7 are simple primes.
theorem thirteen_seven {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 3) + 1 ∣ 2 ^ m + 1) : 13 ∈ P ∧ 7 ∈ P := by
  obtain ⟨S1, S2, -, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 13 ∣ 2 ^ (2 * 3) + 1).trans hd)
  exact ⟨g0, S1 7 (by norm_num) (by norm_num) (by simp) 13 g0 (by norm_num)⟩

-- Lucas certificate checker, as in the reduction ...R1.H3.R2.H1.R1.H2.R1 (private there).
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)


set_option maxRecDepth 20000 in
theorem prime_15358129 : Nat.Prime 15358129 := by
  refine prime_of_cert 15358129 7 [2, 2, 2, 2, 3, 53, 6037] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 53)
  · exact (by norm_num : Nat.Prime 6037)
set_option maxRecDepth 20000 in
theorem prime_28564009 : Nat.Prime 28564009 := by
  refine prime_of_cert 28564009 7 [2, 2, 2, 3, 11, 257, 421] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 257)
  · exact (by norm_num : Nat.Prime 421)
set_option maxRecDepth 20000 in
theorem prime_31815461 : Nat.Prime 31815461 := by
  refine prime_of_cert 31815461 7 [2, 2, 5, 179, 8887] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 179)
  · exact (by norm_num : Nat.Prime 8887)
set_option maxRecDepth 20000 in
theorem prime_75005713 : Nat.Prime 75005713 := by
  refine prime_of_cert 75005713 5 [2, 2, 2, 2, 3, 3, 167, 3119] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 167)
  · exact (by norm_num : Nat.Prime 3119)
set_option maxRecDepth 20000 in
theorem prime_95110361 : Nat.Prime 95110361 := by
  refine prime_of_cert 95110361 3 [2, 2, 2, 5, 59, 191, 211] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 59)
  · exact (by norm_num : Nat.Prime 191)
  · exact (by norm_num : Nat.Prime 211)
set_option maxRecDepth 20000 in
theorem prime_107367629 : Nat.Prime 107367629 := by
  refine prime_of_cert 107367629 3 [2, 2, 29, 113, 8191] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 29)
  · exact (by norm_num : Nat.Prime 113)
  · exact (by norm_num : Nat.Prime 8191)
set_option maxRecDepth 20000 in
theorem prime_269665073 : Nat.Prime 269665073 := by
  refine prime_of_cert 269665073 3 [2, 2, 2, 2, 131, 128657] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 131)
  · exact (by norm_num : Nat.Prime 128657)
set_option maxRecDepth 20000 in
theorem prime_344759057 : Nat.Prime 344759057 := by
  refine prime_of_cert 344759057 3 [2, 2, 2, 2, 101, 317, 673] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 101)
  · exact (by norm_num : Nat.Prime 317)
  · exact (by norm_num : Nat.Prime 673)
set_option maxRecDepth 20000 in
theorem prime_2790467761 : Nat.Prime 2790467761 := by
  refine prime_of_cert 2790467761 41 [2, 2, 2, 2, 3, 5, 103, 157, 719] (by decide) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 103)
  · exact (by norm_num : Nat.Prime 157)
  · exact (by norm_num : Nat.Prime 719)

theorem kill_a_9 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 9) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 109 ∈ P := S2 109 (by norm_num : Nat.Prime 109) (by norm_num) (by simp)
    ((by decide +kernel : 109 ∣ 2 ^ (2 * 9) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 109 g0 (by norm_num)

theorem kill_a_11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 11) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 397 ∈ P := S2 397 (by norm_num : Nat.Prime 397) (by norm_num) (by simp)
    ((by decide +kernel : 397 ∣ 2 ^ (2 * 11) + 1).trans hd)
  have g1 : 199 ∈ P := S1 199 (by norm_num : Nat.Prime 199) (by norm_num) (by simp) 397 g0 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 199 g1 (by norm_num)

theorem kill_a_13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 13) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 53 ∈ P := S2 53 (by norm_num : Nat.Prime 53) (by norm_num) (by simp)
    ((by decide +kernel : 53 ∣ 2 ^ (2 * 13) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 53 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 17) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 137 ∈ P := S2 137 (by norm_num : Nat.Prime 137) (by norm_num) (by simp)
    ((by decide +kernel : 137 ∣ 2 ^ (2 * 17) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 137 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 19) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 229 ∈ P := S2 229 (by norm_num : Nat.Prime 229) (by norm_num) (by simp)
    ((by decide +kernel : 229 ∣ 2 ^ (2 * 19) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 229 g0 (by norm_num)

theorem kill_a_23 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 23) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 277 ∈ P := S2 277 (by norm_num : Nat.Prime 277) (by norm_num) (by simp)
    ((by decide +kernel : 277 ∣ 2 ^ (2 * 23) + 1).trans hd)
  have g1 : 139 ∈ P := S1 139 (by norm_num : Nat.Prime 139) (by norm_num) (by simp) 277 g0 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 139 g1 (by norm_num)

theorem kill_a_29 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 29) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 107367629 ∈ P := S2 107367629 prime_107367629 (by norm_num) (by simp)
    ((by decide +kernel : 107367629 ∣ 2 ^ (2 * 29) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 107367629 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 31) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 5581 ∈ P := S2 5581 (by norm_num : Nat.Prime 5581) (by norm_num) (by simp)
    ((by decide +kernel : 5581 ∣ 2 ^ (2 * 31) + 1).trans hd)
  have g1 : 2791 ∈ P := S1 2791 (by norm_num : Nat.Prime 2791) (by norm_num) (by simp) 5581 g0 (by norm_num)
  have g2 : 349 ∈ P := S1 349 (by norm_num : Nat.Prime 349) (by norm_num) (by simp) 2791 g1 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 349 g2 (by norm_num)

theorem kill_a_37 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 37) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 149 ∈ P := S2 149 (by norm_num : Nat.Prime 149) (by norm_num) (by simp)
    ((by decide +kernel : 149 ∣ 2 ^ (2 * 37) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 149 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 41) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 10169 ∈ P := S2 10169 (by norm_num : Nat.Prime 10169) (by norm_num) (by simp)
    ((by decide +kernel : 10169 ∣ 2 ^ (2 * 41) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 10169 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 43) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 173 ∈ P := S2 173 (by norm_num : Nat.Prime 173) (by norm_num) (by simp)
    ((by decide +kernel : 173 ∣ 2 ^ (2 * 43) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 173 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_47 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 47) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 3761 ∈ P := S2 3761 (by norm_num : Nat.Prime 3761) (by norm_num) (by simp)
    ((by decide +kernel : 3761 ∣ 2 ^ (2 * 47) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 3761 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_53 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 53) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 15358129 ∈ P := S2 15358129 prime_15358129 (by norm_num) (by simp)
    ((by decide +kernel : 15358129 ∣ 2 ^ (2 * 53) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 15358129 g0 (by norm_num)

theorem kill_a_59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 59) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 1181 ∈ P := S2 1181 (by norm_num : Nat.Prime 1181) (by norm_num) (by simp)
    ((by decide +kernel : 1181 ∣ 2 ^ (2 * 59) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 1181 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_61 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 61) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 733 ∈ P := S2 733 (by norm_num : Nat.Prime 733) (by norm_num) (by simp)
    ((by decide +kernel : 733 ∣ 2 ^ (2 * 61) + 1).trans hd)
  have g1 : 367 ∈ P := S1 367 (by norm_num : Nat.Prime 367) (by norm_num) (by simp) 733 g0 (by norm_num)
  have g2 : 23 ∈ P := S1 23 (by norm_num : Nat.Prime 23) (by norm_num) (by simp) 367 g1 (by norm_num)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 23 g2 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_67 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 67) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 269 ∈ P := S2 269 (by norm_num : Nat.Prime 269) (by norm_num) (by simp)
    ((by decide +kernel : 269 ∣ 2 ^ (2 * 67) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 269 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_71 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 71) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 569 ∈ P := S2 569 (by norm_num : Nat.Prime 569) (by norm_num) (by simp)
    ((by decide +kernel : 569 ∣ 2 ^ (2 * 71) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 569 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_73 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 73) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 293 ∈ P := S2 293 (by norm_num : Nat.Prime 293) (by norm_num) (by simp)
    ((by decide +kernel : 293 ∣ 2 ^ (2 * 73) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 293 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_79 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 79) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 317 ∈ P := S2 317 (by norm_num : Nat.Prime 317) (by norm_num) (by simp)
    ((by decide +kernel : 317 ∣ 2 ^ (2 * 79) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 317 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_83 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 83) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 997 ∈ P := S2 997 (by norm_num : Nat.Prime 997) (by norm_num) (by simp)
    ((by decide +kernel : 997 ∣ 2 ^ (2 * 83) + 1).trans hd)
  have g1 : 499 ∈ P := S1 499 (by norm_num : Nat.Prime 499) (by norm_num) (by simp) 997 g0 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 499 g1 (by norm_num)

theorem kill_a_89 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 89) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1069 ∈ P := S2 1069 (by norm_num : Nat.Prime 1069) (by norm_num) (by simp)
    ((by decide +kernel : 1069 ∣ 2 ^ (2 * 89) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 1069 g0 (by norm_num)

theorem kill_a_97 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 97) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 389 ∈ P := S2 389 (by norm_num : Nat.Prime 389) (by norm_num) (by simp)
    ((by decide +kernel : 389 ∣ 2 ^ (2 * 97) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 389 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_101 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 101) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 809 ∈ P := S2 809 (by norm_num : Nat.Prime 809) (by norm_num) (by simp)
    ((by decide +kernel : 809 ∣ 2 ^ (2 * 101) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 809 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_103 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 103) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 41201 ∈ P := S2 41201 (by norm_num : Nat.Prime 41201) (by norm_num) (by simp)
    ((by decide +kernel : 41201 ∣ 2 ^ (2 * 103) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 41201 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_107 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 107) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 857 ∈ P := S2 857 (by norm_num : Nat.Prime 857) (by norm_num) (by simp)
    ((by decide +kernel : 857 ∣ 2 ^ (2 * 107) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 857 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_109 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 109) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 5669 ∈ P := S2 5669 (by norm_num : Nat.Prime 5669) (by norm_num) (by simp)
    ((by decide +kernel : 5669 ∣ 2 ^ (2 * 109) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 5669 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_113 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 113) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 58309 ∈ P := S2 58309 (by norm_num : Nat.Prime 58309) (by norm_num) (by simp)
    ((by decide +kernel : 58309 ∣ 2 ^ (2 * 113) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 58309 g0 (by norm_num)

theorem kill_a_127 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 127) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 509 ∈ P := S2 509 (by norm_num : Nat.Prime 509) (by norm_num) (by simp)
    ((by decide +kernel : 509 ∣ 2 ^ (2 * 127) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 509 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_131 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 131) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 269665073 ∈ P := S2 269665073 prime_269665073 (by norm_num) (by simp)
    ((by decide +kernel : 269665073 ∣ 2 ^ (2 * 131) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 269665073 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_137 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 137) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 189061 ∈ P := S2 189061 (by norm_num : Nat.Prime 189061) (by norm_num) (by simp)
    ((by decide +kernel : 189061 ∣ 2 ^ (2 * 137) + 1).trans hd)
  have g1 : 94531 ∈ P := S1 94531 (by norm_num : Nat.Prime 94531) (by norm_num) (by simp) 189061 g0 (by norm_num)
  have g2 : 23633 ∈ P := S1 23633 (by norm_num : Nat.Prime 23633) (by norm_num) (by simp) 94531 g1 (by norm_num)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 23633 g2 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_139 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 139) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 557 ∈ P := S2 557 (by norm_num : Nat.Prime 557) (by norm_num) (by simp)
    ((by decide +kernel : 557 ∣ 2 ^ (2 * 139) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 557 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_149 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 149) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1789 ∈ P := S2 1789 (by norm_num : Nat.Prime 1789) (by norm_num) (by simp)
    ((by decide +kernel : 1789 ∣ 2 ^ (2 * 149) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 1789 g0 (by norm_num)

theorem kill_a_157 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 157) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 2790467761 ∈ P := S2 2790467761 prime_2790467761 (by norm_num) (by simp)
    ((by decide +kernel : 2790467761 ∣ 2 ^ (2 * 157) + 1).trans hd)
  have g1 : 1493 ∈ P := S1 1493 (by norm_num : Nat.Prime 1493) (by norm_num) (by simp) 2790467761 g0 (by norm_num)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 1493 g1 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_163 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 163) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 653 ∈ P := S2 653 (by norm_num : Nat.Prime 653) (by norm_num) (by simp)
    ((by decide +kernel : 653 ∣ 2 ^ (2 * 163) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 653 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_167 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 167) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 75005713 ∈ P := S2 75005713 prime_75005713 (by norm_num) (by simp)
    ((by decide +kernel : 75005713 ∣ 2 ^ (2 * 167) + 1).trans hd)
  have g1 : 23 ∈ P := S1 23 (by norm_num : Nat.Prime 23) (by norm_num) (by simp) 75005713 g0 (by norm_num)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 23 g1 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_179 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 179) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 31815461 ∈ P := S2 31815461 prime_31815461 (by norm_num) (by simp)
    ((by decide +kernel : 31815461 ∣ 2 ^ (2 * 179) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 31815461 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_181 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 181) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 9413 ∈ P := S2 9413 (by norm_num : Nat.Prime 9413) (by norm_num) (by simp)
    ((by decide +kernel : 9413 ∣ 2 ^ (2 * 181) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 9413 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_191 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 191) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 3821 ∈ P := S2 3821 (by norm_num : Nat.Prime 3821) (by norm_num) (by simp)
    ((by decide +kernel : 3821 ∣ 2 ^ (2 * 191) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 3821 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_193 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 193) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 773 ∈ P := S2 773 (by norm_num : Nat.Prime 773) (by norm_num) (by simp)
    ((by decide +kernel : 773 ∣ 2 ^ (2 * 193) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 773 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_197 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 197) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4729 ∈ P := S2 4729 (by norm_num : Nat.Prime 4729) (by norm_num) (by simp)
    ((by decide +kernel : 4729 ∣ 2 ^ (2 * 197) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 4729 g0 (by norm_num)

theorem kill_a_199 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 199) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 797 ∈ P := S2 797 (by norm_num : Nat.Prime 797) (by norm_num) (by simp)
    ((by decide +kernel : 797 ∣ 2 ^ (2 * 199) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 797 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_211 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 211) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 95110361 ∈ P := S2 95110361 prime_95110361 (by norm_num) (by simp)
    ((by decide +kernel : 95110361 ∣ 2 ^ (2 * 211) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 95110361 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_223 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 223) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 11597 ∈ P := S2 11597 (by norm_num : Nat.Prime 11597) (by norm_num) (by simp)
    ((by decide +kernel : 11597 ∣ 2 ^ (2 * 223) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 11597 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_227 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 227) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 5449 ∈ P := S2 5449 (by norm_num : Nat.Prime 5449) (by norm_num) (by simp)
    ((by decide +kernel : 5449 ∣ 2 ^ (2 * 227) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 5449 g0 (by norm_num)

theorem kill_a_229 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 229) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2749 ∈ P := S2 2749 (by norm_num : Nat.Prime 2749) (by norm_num) (by simp)
    ((by decide +kernel : 2749 ∣ 2 ^ (2 * 229) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 2749 g0 (by norm_num)

theorem kill_a_233 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (_ : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 233) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 30757 ∈ P := S2 30757 (by norm_num : Nat.Prime 30757) (by norm_num) (by simp)
    ((by decide +kernel : 30757 ∣ 2 ^ (2 * 233) + 1).trans hd)
  exact S6 13 (by norm_num) (by norm_num) (by simp) 30757 g0 (by norm_num)

theorem kill_a_241 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 241) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2640397 ∈ P := S2 2640397 (by norm_num : Nat.Prime 2640397) (by norm_num) (by simp)
    ((by decide +kernel : 2640397 ∣ 2 ^ (2 * 241) + 1).trans hd)
  have g1 : 1320199 ∈ P := S1 1320199 (by norm_num : Nat.Prime 1320199) (by norm_num) (by simp) 2640397 g0 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 1320199 g1 (by norm_num)

theorem kill_a_251 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 251) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 5021 ∈ P := S2 5021 (by norm_num : Nat.Prime 5021) (by norm_num) (by simp)
    ((by decide +kernel : 5021 ∣ 2 ^ (2 * 251) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 5021 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 257) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 28564009 ∈ P := S2 28564009 prime_28564009 (by norm_num) (by simp)
    ((by decide +kernel : 28564009 ∣ 2 ^ (2 * 257) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 28564009 g0 (by norm_num)

theorem kill_a_263 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 263) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 119929 ∈ P := S2 119929 (by norm_num : Nat.Prime 119929) (by norm_num) (by simp)
    ((by decide +kernel : 119929 ∣ 2 ^ (2 * 263) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 119929 g0 (by norm_num)

theorem kill_a_269 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 269) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 2153 ∈ P := S2 2153 (by norm_num : Nat.Prime 2153) (by norm_num) (by simp)
    ((by decide +kernel : 2153 ∣ 2 ^ (2 * 269) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 2153 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_271 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 271) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 97561 ∈ P := S2 97561 (by norm_num : Nat.Prime 97561) (by norm_num) (by simp)
    ((by decide +kernel : 97561 ∣ 2 ^ (2 * 271) + 1).trans hd)
  have g1 : 48781 ∈ P := S1 48781 (by norm_num : Nat.Prime 48781) (by norm_num) (by simp) 97561 g0 (by norm_num)
  have g2 : 24391 ∈ P := S1 24391 (by norm_num : Nat.Prime 24391) (by norm_num) (by simp) 48781 g1 (by norm_num)
  have g3 : 3049 ∈ P := S1 3049 (by norm_num : Nat.Prime 3049) (by norm_num) (by simp) 24391 g2 (by norm_num)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 3049 g3 (by norm_num)

theorem kill_a_277 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 277) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 1109 ∈ P := S2 1109 (by norm_num : Nat.Prime 1109) (by norm_num) (by simp)
    ((by decide +kernel : 1109 ∣ 2 ^ (2 * 277) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 1109 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_281 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (_ : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 281) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 3373 ∈ P := S2 3373 (by norm_num : Nat.Prime 3373) (by norm_num) (by simp)
    ((by decide +kernel : 3373 ∣ 2 ^ (2 * 281) + 1).trans hd)
  have g1 : 241 ∈ P := S1 241 (by norm_num : Nat.Prime 241) (by norm_num) (by simp) 3373 g0 (by norm_num)
  exact S6 11 (by norm_num) (by norm_num) (by simp) 241 g1 (by norm_num)

theorem kill_a_293 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 293) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 5861 ∈ P := S2 5861 (by norm_num : Nat.Prime 5861) (by norm_num) (by simp)
    ((by decide +kernel : 5861 ∣ 2 ^ (2 * 293) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 5861 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_307 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 307) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 1229 ∈ P := S2 1229 (by norm_num : Nat.Prime 1229) (by norm_num) (by simp)
    ((by decide +kernel : 1229 ∣ 2 ^ (2 * 307) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 1229 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_311 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 311) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 6221 ∈ P := S2 6221 (by norm_num : Nat.Prime 6221) (by norm_num) (by simp)
    ((by decide +kernel : 6221 ∣ 2 ^ (2 * 311) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 6221 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_313 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 313) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 42569 ∈ P := S2 42569 (by norm_num : Nat.Prime 42569) (by norm_num) (by simp)
    ((by decide +kernel : 42569 ∣ 2 ^ (2 * 313) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 42569 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_317 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 317) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 344759057 ∈ P := S2 344759057 prime_344759057 (by norm_num) (by simp)
    ((by decide +kernel : 344759057 ∣ 2 ^ (2 * 317) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 344759057 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_331 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 331) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 589181 ∈ P := S2 589181 (by norm_num : Nat.Prime 589181) (by norm_num) (by simp)
    ((by decide +kernel : 589181 ∣ 2 ^ (2 * 331) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 589181 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_337 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 337) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 5393 ∈ P := S2 5393 (by norm_num : Nat.Prime 5393) (by norm_num) (by simp)
    ((by decide +kernel : 5393 ∣ 2 ^ (2 * 337) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 5393 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_347 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 347) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 2777 ∈ P := S2 2777 (by norm_num : Nat.Prime 2777) (by norm_num) (by simp)
    ((by decide +kernel : 2777 ∣ 2 ^ (2 * 347) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 2777 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_349 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 349) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 8377 ∈ P := S2 8377 (by norm_num : Nat.Prime 8377) (by norm_num) (by simp)
    ((by decide +kernel : 8377 ∣ 2 ^ (2 * 349) + 1).trans hd)
  have g1 : 59 ∈ P := S1 59 (by norm_num : Nat.Prime 59) (by norm_num) (by simp) 8377 g0 (by norm_num)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 59 g1 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_359 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 359) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 585889 ∈ P := S2 585889 (by norm_num : Nat.Prime 585889) (by norm_num) (by simp)
    ((by decide +kernel : 585889 ∣ 2 ^ (2 * 359) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 585889 g0 (by norm_num)

theorem kill_a_373 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 373) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 1493 ∈ P := S2 1493 (by norm_num : Nat.Prime 1493) (by norm_num) (by simp)
    ((by decide +kernel : 1493 ∣ 2 ^ (2 * 373) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 1493 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_379 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 379) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, S4, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4549 ∈ P := S2 4549 (by norm_num : Nat.Prime 4549) (by norm_num) (by simp)
    ((by decide +kernel : 4549 ∣ 2 ^ (2 * 379) + 1).trans hd)
  exact S4 5 (by norm_num) (by norm_num) (by simp) h5 4549 g0 (by norm_num)

theorem kill_a_383 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (_ : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 383) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, -, -, -, S6, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4597 ∈ P := S2 4597 (by norm_num : Nat.Prime 4597) (by norm_num) (by simp)
    ((by decide +kernel : 4597 ∣ 2 ^ (2 * 383) + 1).trans hd)
  exact S6 11 (by norm_num) (by norm_num) (by simp) 4597 g0 (by norm_num)

theorem kill_a_389 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 389) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 17117 ∈ P := S2 17117 (by norm_num : Nat.Prime 17117) (by norm_num) (by simp)
    ((by decide +kernel : 17117 ∣ 2 ^ (2 * 389) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 17117 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_397 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (h5 : 5 ∣ 2 ^ m + 1) (hd : 2 ^ (2 * 397) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g5 : 5 ∈ P := S2 5 (by norm_num) (by norm_num) (by simp) h5
  have g0 : 11117 ∈ P := S2 11117 (by norm_num : Nat.Prime 11117) (by norm_num) (by simp)
    ((by decide +kernel : 11117 ∣ 2 ^ (2 * 397) + 1).trans hd)
  exact absurd (S3 3 Nat.prime_three (by norm_num) (by simp) 11117 g0 5 g5 (by norm_num)
    (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem sieve_a {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 19 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) :
    ∀ d ∈ ({9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 227, 229, 233, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317,
      331, 337, 347, 349, 359, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ m := by
  have h5 : 5 ∣ 2 ^ m + 1 := (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (two_lift hm)
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_a_9 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_11 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_13 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_17 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_19 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_23 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_29 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_31 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_37 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_41 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_43 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_47 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_53 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_59 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_61 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_67 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_71 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_73 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_79 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_83 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_89 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_97 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_101 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_103 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_107 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_109 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_113 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_127 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_131 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_137 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_139 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_149 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_157 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_163 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_167 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_179 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_181 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_191 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_193 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_197 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_199 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_211 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_223 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_227 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_229 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_233 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_241 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_251 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_257 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_263 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_269 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_271 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_277 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_281 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_293 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_307 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_311 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_313 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_317 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_331 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_337 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_347 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_349 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_359 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_373 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_379 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_383 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_389 hP E h5 (two_lift (by omega))
  · exact fun h => kill_a_397 hP E h5 (two_lift (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1.H2 := by
  classical
  intro h1 h2 e
  obtain ⟨A1, h1⟩ := h1 e
  obtain ⟨A2, h2⟩ := h2 e
  refine ⟨max A1 A2, ?_⟩
  intro n perfect repeated he he32 h20 h28 ha
  have hn : n ≠ 0 := perfect.2.ne'
  have hzn : 19 ∣ n := (dvd_pow_self 19 (by norm_num : 2 ≠ 0)).trans ((repeated 19).mpr rfl).2.2
  have hz : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn⟩
  have simple (p) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 19) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬ 2 ≤ n.factorization p := fun h =>
      hz ((repeated p).mp ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect hz (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have sieveA := sieve_a primes balance ha
  by_cases h3 : 3 ∣ padicValNat 2 n
  · obtain ⟨g13, g7⟩ := thirteen_seven primes balance (two_lift (by omega))
    have dvd_of_mem {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2).filter
        (fun r => ¬ r ∈ ({19} : Finset ℕ))) : q ∣ n :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
    exact (h1 n perfect repeated he he32 h20 h28 ha h3 (dvd_of_mem g13) (dvd_of_mem g7)
      sieveA).trans (le_max_left _ _)
  · exact (h2 n perfect repeated he he32 h20 h28 ha h3 sieveA).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R1_H2_R1
