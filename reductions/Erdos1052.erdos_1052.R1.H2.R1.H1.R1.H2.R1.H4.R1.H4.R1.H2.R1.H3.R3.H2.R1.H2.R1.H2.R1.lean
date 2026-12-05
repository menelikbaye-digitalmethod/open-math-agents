import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R1.H2.R1.H2
-- Credit: @7fff-zip
/-!
A sieve on the exponent a of 2 in the branch z = 257, a = 8 (mod 16), with 3, 5, 7, 19, 31, 223
dividing n and 13, 37, 61, 127, 151, 1783 not dividing n.  It narrows the step: it shows that
a is divisible by none of 67 listed primes and splits what is left in two cases.  It does
not bound a, and both cases remain open.

Write P for the simple odd primes of n (all odd primes of n except 257).  Each of them is
produced exactly once on the left of the balance
  (2^a + 1) (1 + 257^e) prod (p + 1) = 2^(a+1) 257^e prod p,
and 3 divides 5 + 1, 5 divides 19 + 1, 7 divides 223 + 1 with 5, 19, 223 in P.  Hence
  (i)   5 is the only p in P with 3 | p + 1,
  (ii)  19 is the only p in P with 5 | p + 1,
  (iii) 223 is the only p in P with 7 | p + 1,
  (iv)  61 and 151 are not in P.
Here a = 8u with u odd.  If an odd d divides a, then 2^(8d) + 1 divides 2^a + 1, so every prime
of 2^(8d) + 1 other than 257 is in P, as is every odd prime other than 257 of its successor, and
so on.  For the 67 primes d listed in the hypotheses a certified chain of such forced primes
ends at a prime excluded by (i), (ii), (iii) or (iv), so d does not divide a.  For example 3 is
excluded because 97 divides 2^24 + 1 and 7 divides 98, and 13 because 2^104 + 1 = 257 q with q
prime, and q, (q + 1)/2, (q + 3)/4, (q + 7)/8 are all prime while 11 divides (q + 7)/8 + 1 and
3 divides 11 + 1.  The starting primes were found by trial division up to 2 * 10^11 and by
short ECM runs.  Every odd prime below 61 is excluded.  The odd primes below 400 that are not excluded are
61, 151, 167, 181, 241, 251, 293, 311, 337, 349;
for these no prime factor of 2^(8d) + 1 other than 257 was found, so no chain could be started.
H1 is the case 61 | a, where every prime of 2^488 + 1 other than 257 divides n, and H2 is the
case where 61 does not divide a.  Primes are certified by norm_num below 3000000 and by a
Lucas certificate above (prime_of_cert, restated from the reduction ...R1.H3.R2.H1.R1.H2.R1,
where it is private).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179,
      191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 277,
      281, 283, 307, 313, 317, 331, 347, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    61 ∣ padicValNat 2 n →
    (∀ q : ℕ, q.Prime → q ≠ 257 → q ∣ 2 ^ 488 + 1 → q ∣ n) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ e : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → 223 ∣ n → ¬ 1783 ∣ n →
    n.factorization 257 = e →
    (∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179,
      191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 277,
      281, 283, 307, 313, 317, 331, 347, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ padicValNat 2 n) →
    ¬ 61 ∣ padicValNat 2 n →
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

theorem split_mod {m : ℕ} (hm : m % 16 = 8) (hd : 61 ∣ m) : m % (2 * 488) = 488 := by
  omega

-- If 61 divides a, every prime of 2^488 + 1 other than 257 is a simple prime.
theorem forced_split {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 488 + 1 ∣ 2 ^ m + 1) (q : ℕ) (hq : q.Prime) (hz : q ≠ 257)
    (hq2 : q ∣ 2 ^ 488 + 1) : q ∈ P := by
  obtain ⟨-, S2, -, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  refine S2 q hq ?_ (by simpa using hz) (hq2.trans hd)
  rintro rfl
  exact absurd hq2 (by decide +kernel)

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


set_option maxRecDepth 40000 in
theorem prime_3299941 : Nat.Prime 3299941 := by
  refine prime_of_cert 3299941 2 [2, 2, 3, 3, 3, 3, 3, 5, 7, 97] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 97)
set_option maxRecDepth 40000 in
theorem prime_3308801 : Nat.Prime 3308801 := by
  refine prime_of_cert 3308801 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 11, 47] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 47)
set_option maxRecDepth 40000 in
theorem prime_3610693 : Nat.Prime 3610693 := by
  refine prime_of_cert 3610693 2 [2, 2, 3, 3, 100297] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 100297)
set_option maxRecDepth 40000 in
theorem prime_4032409 : Nat.Prime 4032409 := by
  refine prime_of_cert 4032409 7 [2, 2, 2, 3, 19, 37, 239] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 37)
  · exact (by norm_num : Nat.Prime 239)
set_option maxRecDepth 40000 in
theorem prime_4443181 : Nat.Prime 4443181 := by
  refine prime_of_cert 4443181 10 [2, 2, 3, 5, 7, 71, 149] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 71)
  · exact (by norm_num : Nat.Prime 149)
set_option maxRecDepth 40000 in
theorem prime_5332111 : Nat.Prime 5332111 := by
  refine prime_of_cert 5332111 7 [2, 3, 5, 7, 25391] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 25391)
set_option maxRecDepth 40000 in
theorem prime_6925153 : Nat.Prime 6925153 := by
  refine prime_of_cert 6925153 5 [2, 2, 2, 2, 2, 3, 13, 31, 179] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 31)
  · exact (by norm_num : Nat.Prime 179)
set_option maxRecDepth 40000 in
theorem prime_12062621 : Nat.Prime 12062621 := by
  refine prime_of_cert 12062621 2 [2, 2, 5, 603131] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 603131)
set_option maxRecDepth 40000 in
theorem prime_15751691 : Nat.Prime 15751691 := by
  refine prime_of_cert 15751691 2 [2, 5, 17, 92657] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 92657)
set_option maxRecDepth 40000 in
theorem prime_17504303 : Nat.Prime 17504303 := by
  refine prime_of_cert 17504303 5 [2, 229, 38219] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 229)
  · exact (by norm_num : Nat.Prime 38219)
set_option maxRecDepth 40000 in
theorem prime_19419649 : Nat.Prime 19419649 := by
  refine prime_of_cert 19419649 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 47, 269] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 269)
set_option maxRecDepth 40000 in
theorem prime_22253377 : Nat.Prime 22253377 := by
  refine prime_of_cert 22253377 5 [2, 2, 2, 2, 2, 2, 3, 115903] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 115903)
set_option maxRecDepth 40000 in
theorem prime_24403009 : Nat.Prime 24403009 := by
  refine prime_of_cert 24403009 39 [2, 2, 2, 2, 2, 2, 3, 7, 67, 271] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 67)
  · exact (by norm_num : Nat.Prime 271)
set_option maxRecDepth 40000 in
theorem prime_31722973 : Nat.Prime 31722973 := by
  refine prime_of_cert 31722973 5 [2, 2, 3, 2643581] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 2643581)
set_option maxRecDepth 40000 in
theorem prime_95096321 : Nat.Prime 95096321 := by
  refine prime_of_cert 95096321 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 11, 307] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 307)
set_option maxRecDepth 40000 in
theorem prime_231388057 : Nat.Prime 231388057 := by
  refine prime_of_cert 231388057 5 [2, 2, 2, 3, 3, 3, 1071241] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 1071241)
set_option maxRecDepth 40000 in
theorem prime_286314449 : Nat.Prime 286314449 := by
  refine prime_of_cert 286314449 3 [2, 2, 2, 2, 7, 7, 7, 7, 29, 257] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 29)
  · exact (by norm_num : Nat.Prime 257)
set_option maxRecDepth 40000 in
theorem prime_330590881 : Nat.Prime 330590881 := by
  refine prime_of_cert 330590881 17 [2, 2, 2, 2, 2, 3, 3, 5, 19, 43, 281] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 43)
  · exact (by norm_num : Nat.Prime 281)
set_option maxRecDepth 40000 in
theorem prime_371316733 : Nat.Prime 371316733 := by
  refine prime_of_cert 371316733 2 [2, 2, 3, 47, 571, 1153] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 47)
  · exact (by norm_num : Nat.Prime 571)
  · exact (by norm_num : Nat.Prime 1153)
set_option maxRecDepth 40000 in
theorem prime_1835550529 : Nat.Prime 1835550529 := by
  refine prime_of_cert 1835550529 11 [2, 2, 2, 2, 2, 2, 3, 7, 199, 6863] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 199)
  · exact (by norm_num : Nat.Prime 6863)
set_option maxRecDepth 40000 in
theorem prime_2139127681 : Nat.Prime 2139127681 := by
  refine prime_of_cert 2139127681 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 65537)
set_option maxRecDepth 40000 in
theorem prime_4278255361 : Nat.Prime 4278255361 := by
  refine prime_of_cert 4278255361 23 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 65537] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 65537)
set_option maxRecDepth 40000 in
theorem prime_14254355329 : Nat.Prime 14254355329 := by
  refine prime_of_cert 14254355329 13 [2, 2, 2, 2, 2, 2, 2, 3, 71, 522827] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 71)
  · exact (by norm_num : Nat.Prime 522827)
set_option maxRecDepth 40000 in
theorem prime_21163672769 : Nat.Prime 21163672769 := by
  refine prime_of_cert 21163672769 3 [2, 2, 2, 2, 2, 2, 7, 79, 283, 2113] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 79)
  · exact (by norm_num : Nat.Prime 283)
  · exact (by norm_num : Nat.Prime 2113)
set_option maxRecDepth 40000 in
theorem prime_28903012993 : Nat.Prime 28903012993 := by
  refine prime_of_cert 28903012993 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7, 193, 379] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 193)
  · exact (by norm_num : Nat.Prime 379)
set_option maxRecDepth 40000 in
theorem prime_33137243899 : Nat.Prime 33137243899 := by
  refine prime_of_cert 33137243899 2 [2, 3, 11, 113, 4443181] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 113)
  · exact prime_4443181
set_option maxRecDepth 40000 in
theorem prime_43717618369 : Nat.Prime 43717618369 := by
  refine prime_of_cert 43717618369 7 [2, 2, 2, 2, 2, 2, 3, 3, 23, 3299941] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 23)
  · exact prime_3299941
set_option maxRecDepth 40000 in
theorem prime_131101681409 : Nat.Prime 131101681409 := by
  refine prime_of_cert 131101681409 3 [2, 2, 2, 2, 2, 2, 2, 2, 127, 4032409] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 127)
  · exact prime_4032409
set_option maxRecDepth 40000 in
theorem prime_281508753527 : Nat.Prime 281508753527 := by
  refine prime_of_cert 281508753527 7 [2, 7, 11, 13, 3823, 36781] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 3823)
  · exact (by norm_num : Nat.Prime 36781)
set_option maxRecDepth 40000 in
theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine prime_of_cert 286297736737 7 [2, 2, 2, 2, 2, 3, 11, 79, 79, 43441] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 11)
  · exact (by norm_num : Nat.Prime 79)
  · exact (by norm_num : Nat.Prime 79)
  · exact (by norm_num : Nat.Prime 43441)
set_option maxRecDepth 40000 in
theorem prime_457024161409 : Nat.Prime 457024161409 := by
  refine prime_of_cert 457024161409 11 [2, 2, 2, 2, 2, 2, 2, 3, 19, 137, 457229] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 19)
  · exact (by norm_num : Nat.Prime 137)
  · exact (by norm_num : Nat.Prime 457229)
set_option maxRecDepth 40000 in
theorem prime_934309676929 : Nat.Prime 934309676929 := by
  refine prime_of_cert 934309676929 11 [2, 2, 2, 2, 2, 2, 2, 3, 139, 17504303] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 139)
  · exact prime_17504303
set_option maxRecDepth 40000 in
theorem prime_12239719573537 : Nat.Prime 12239719573537 := by
  refine prime_of_cert 12239719573537 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 13, 41, 140627] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 140627)
set_option maxRecDepth 40000 in
theorem prime_17599749180031 : Nat.Prime 17599749180031 := by
  refine prime_of_cert 17599749180031 3 [2, 3, 3, 5, 683, 286314449] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 683)
  · exact prime_286314449
set_option maxRecDepth 40000 in
theorem prime_26766067896961 : Nat.Prime 26766067896961 := by
  refine prime_of_cert 26766067896961 17 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 181, 313, 35153] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 181)
  · exact (by norm_num : Nat.Prime 313)
  · exact (by norm_num : Nat.Prime 35153)
set_option maxRecDepth 40000 in
theorem prime_47907670228193 : Nat.Prime 47907670228193 := by
  refine prime_of_cert 47907670228193 3 [2, 2, 2, 2, 2, 367, 2087, 1954639] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 367)
  · exact (by norm_num : Nat.Prime 2087)
  · exact (by norm_num : Nat.Prime 1954639)
set_option maxRecDepth 40000 in
theorem prime_5316192419977633 : Nat.Prime 5316192419977633 := by
  refine prime_of_cert 5316192419977633 5 [2, 2, 2, 2, 2, 3, 41, 347, 709, 1009, 5441] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 41)
  · exact (by norm_num : Nat.Prime 347)
  · exact (by norm_num : Nat.Prime 709)
  · exact (by norm_num : Nat.Prime 1009)
  · exact (by norm_num : Nat.Prime 5441)
set_option maxRecDepth 40000 in
theorem prime_71469409281476993 : Nat.Prime 71469409281476993 := by
  refine prime_of_cert 71469409281476993 3 [2, 2, 2, 2, 2, 2, 2, 29, 43, 269, 461, 3610693] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 29)
  · exact (by norm_num : Nat.Prime 43)
  · exact (by norm_num : Nat.Prime 269)
  · exact (by norm_num : Nat.Prime 461)
  · exact prime_3610693
set_option maxRecDepth 40000 in
theorem prime_346637541139803649 : Nat.Prime 346637541139803649 := by
  refine prime_of_cert 346637541139803649 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 107, 257, 3221, 121327] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 107)
  · exact (by norm_num : Nat.Prime 257)
  · exact (by norm_num : Nat.Prime 3221)
  · exact (by norm_num : Nat.Prime 121327)
set_option maxRecDepth 40000 in
theorem prime_2024020769633129857 : Nat.Prime 2024020769633129857 := by
  refine prime_of_cert 2024020769633129857 5 [2, 2, 2, 2, 2, 2, 2, 3, 83, 157, 907, 20897, 21341] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 83)
  · exact (by norm_num : Nat.Prime 157)
  · exact (by norm_num : Nat.Prime 907)
  · exact (by norm_num : Nat.Prime 20897)
  · exact (by norm_num : Nat.Prime 21341)
set_option maxRecDepth 40000 in
theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  refine prime_of_cert 32871186029052837857 3 [2, 2, 2, 2, 2, 13, 73, 163, 209333, 31722973] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 163)
  · exact (by norm_num : Nat.Prime 209333)
  · exact prime_31722973
set_option maxRecDepth 40000 in
theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  refine prime_of_cert 3508428556083287152033 5 [2, 2, 2, 2, 2, 3, 71, 83, 151, 2607359, 15751691] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 71)
  · exact (by norm_num : Nat.Prime 83)
  · exact (by norm_num : Nat.Prime 151)
  · exact (by norm_num : Nat.Prime 2607359)
  · exact prime_15751691
set_option maxRecDepth 40000 in
theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine prime_of_cert 25342605037666235678081 3 [2, 2, 2, 2, 2, 2, 2, 5, 59, 41771, 69439, 231388057] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 59)
  · exact (by norm_num : Nat.Prime 41771)
  · exact (by norm_num : Nat.Prime 69439)
  · exact prime_231388057
set_option maxRecDepth 40000 in
theorem prime_127686990171183173306497 : Nat.Prime 127686990171183173306497 := by
  refine prime_of_cert 127686990171183173306497 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 149)
  · exact (by norm_num : Nat.Prime 193)
  · exact prime_17599749180031
set_option maxRecDepth 40000 in
theorem prime_255373980342366346612993 : Nat.Prime 255373980342366346612993 := by
  refine prime_of_cert 255373980342366346612993 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 73, 149, 193, 17599749180031] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 73)
  · exact (by norm_num : Nat.Prime 149)
  · exact (by norm_num : Nat.Prime 193)
  · exact prime_17599749180031
set_option maxRecDepth 40000 in
theorem prime_16655723119873239323195041 : Nat.Prime 16655723119873239323195041 := by
  refine prime_of_cert 16655723119873239323195041 21 [2, 2, 2, 2, 2, 3, 5, 13, 197, 1879, 19419649, 371316733] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 197)
  · exact (by norm_num : Nat.Prime 1879)
  · exact prime_19419649
  · exact prime_371316733
set_option maxRecDepth 40000 in
theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  refine prime_of_cert 9864985215783886392970452961 22 [2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 97)
  · exact (by norm_num : Nat.Prime 193)
  · exact (by norm_num : Nat.Prime 241)
  · exact (by norm_num : Nat.Prime 673)
  · exact (by norm_num : Nat.Prime 65537)
  · exact prime_22253377
set_option maxRecDepth 40000 in
theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  refine prime_of_cert 17547835073985096343806660481 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 109, 881, 2687, 356299, 33137243899] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 109)
  · exact (by norm_num : Nat.Prime 881)
  · exact (by norm_num : Nat.Prime 2687)
  · exact (by norm_num : Nat.Prime 356299)
  · exact prime_33137243899
set_option maxRecDepth 40000 in
theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  refine prime_of_cert 19729970431567772785940905921 22 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 97)
  · exact (by norm_num : Nat.Prime 193)
  · exact (by norm_num : Nat.Prime 241)
  · exact (by norm_num : Nat.Prime 673)
  · exact (by norm_num : Nat.Prime 65537)
  · exact prime_22253377
set_option maxRecDepth 40000 in
theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  refine prime_of_cert 39459940863135545571881811841 23 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 97)
  · exact (by norm_num : Nat.Prime 193)
  · exact (by norm_num : Nat.Prime 241)
  · exact (by norm_num : Nat.Prime 673)
  · exact (by norm_num : Nat.Prime 65537)
  · exact prime_22253377
set_option maxRecDepth 40000 in
theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  refine prime_of_cert 78919881726271091143763623681 47 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 13, 17, 97, 193, 241, 673, 65537, 22253377] (by decide +kernel) ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 2)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 3)
  · exact (by norm_num : Nat.Prime 5)
  · exact (by norm_num : Nat.Prime 7)
  · exact (by norm_num : Nat.Prime 13)
  · exact (by norm_num : Nat.Prime 17)
  · exact (by norm_num : Nat.Prime 97)
  · exact (by norm_num : Nat.Prime 193)
  · exact (by norm_num : Nat.Prime 241)
  · exact (by norm_num : Nat.Prime 673)
  · exact (by norm_num : Nat.Prime 65537)
  · exact prime_22253377

theorem kill_a_3 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 3) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 97 ∈ P := S2 97 (by norm_num : Nat.Prime 97) (by norm_num) (by simp)
    ((by decide +kernel : 97 ∣ 2 ^ (8 * 3) + 1).trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 97 g0 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_5 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 5) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4278255361 ∈ P := S2 4278255361 prime_4278255361 (by norm_num) (by simp)
    ((by decide +kernel : 4278255361 ∣ 2 ^ (8 * 5) + 1).trans hd)
  have g1 : 2139127681 ∈ P := S1 2139127681 prime_2139127681 (by norm_num) (by simp) 4278255361 g0 (by norm_num)
  have g2 : 101 ∈ P := S1 101 (by norm_num : Nat.Prime 101) (by norm_num) (by simp) 2139127681 g1 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 101 g2 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_7 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 7) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 5153 ∈ P := S2 5153 (by norm_num : Nat.Prime 5153) (by norm_num) (by simp)
    ((by decide +kernel : 5153 ∣ 2 ^ (8 * 7) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 5153 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_11 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 11) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 229153 ∈ P := S2 229153 (by norm_num : Nat.Prime 229153) (by norm_num) (by simp)
    ((by decide +kernel : 229153 ∣ 2 ^ (8 * 11) + 1).trans hd)
  have g1 : 114577 ∈ P := S1 114577 (by norm_num : Nat.Prime 114577) (by norm_num) (by simp) 229153 g0 (by norm_num)
  have g2 : 59 ∈ P := S1 59 (by norm_num : Nat.Prime 59) (by norm_num) (by simp) 114577 g1 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 59 g2 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_13 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 13) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 78919881726271091143763623681 ∈ P := S2 78919881726271091143763623681 prime_78919881726271091143763623681 (by norm_num) (by simp)
    ((by decide +kernel : 78919881726271091143763623681 ∣ 2 ^ (8 * 13) + 1).trans hd)
  have g1 : 39459940863135545571881811841 ∈ P := S1 39459940863135545571881811841 prime_39459940863135545571881811841 (by norm_num) (by simp) 78919881726271091143763623681 g0 (by norm_num)
  have g2 : 19729970431567772785940905921 ∈ P := S1 19729970431567772785940905921 prime_19729970431567772785940905921 (by norm_num) (by simp) 39459940863135545571881811841 g1 (by norm_num)
  have g3 : 9864985215783886392970452961 ∈ P := S1 9864985215783886392970452961 prime_9864985215783886392970452961 (by norm_num) (by simp) 19729970431567772785940905921 g2 (by norm_num)
  have g4 : 11 ∈ P := S1 11 (by norm_num : Nat.Prime 11) (by norm_num) (by simp) 9864985215783886392970452961 g3 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 11 g4 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_17 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 17) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 383521 ∈ P := S2 383521 (by norm_num : Nat.Prime 383521) (by norm_num) (by simp)
    ((by decide +kernel : 383521 ∣ 2 ^ (8 * 17) + 1).trans hd)
  have g1 : 113 ∈ P := S1 113 (by norm_num : Nat.Prime 113) (by norm_num) (by simp) 383521 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 113 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_19 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 19) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 27361 ∈ P := S2 27361 (by norm_num : Nat.Prime 27361) (by norm_num) (by simp)
    ((by decide +kernel : 27361 ∣ 2 ^ (8 * 19) + 1).trans hd)
  have g1 : 13681 ∈ P := S1 13681 (by norm_num : Nat.Prime 13681) (by norm_num) (by simp) 27361 g0 (by norm_num)
  have g2 : 6841 ∈ P := S1 6841 (by norm_num : Nat.Prime 6841) (by norm_num) (by simp) 13681 g1 (by norm_num)
  have g3 : 11 ∈ P := S1 11 (by norm_num : Nat.Prime 11) (by norm_num) (by simp) 6841 g2 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 11 g3 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_23 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 23) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 43717618369 ∈ P := S2 43717618369 prime_43717618369 (by norm_num) (by simp)
    ((by decide +kernel : 43717618369 ∣ 2 ^ (8 * 23) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 43717618369 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_29 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 29) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 929 ∈ P := S2 929 (by norm_num : Nat.Prime 929) (by norm_num) (by simp)
    ((by decide +kernel : 929 ∣ 2 ^ (8 * 29) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 929 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 31) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 8929 ∈ P := S2 8929 (by norm_num : Nat.Prime 8929) (by norm_num) (by simp)
    ((by decide +kernel : 8929 ∣ 2 ^ (8 * 31) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 8929 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_37 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 37) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 80513 ∈ P := S2 80513 (by norm_num : Nat.Prime 80513) (by norm_num) (by simp)
    ((by decide +kernel : 80513 ∣ 2 ^ (8 * 37) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 80513 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 41) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 12239719573537 ∈ P := S2 12239719573537 prime_12239719573537 (by norm_num) (by simp)
    ((by decide +kernel : 12239719573537 ∣ 2 ^ (8 * 41) + 1).trans hd)
  have g1 : 83 ∈ P := S1 83 (by norm_num : Nat.Prime 83) (by norm_num) (by simp) 12239719573537 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 83 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 43) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4129 ∈ P := S2 4129 (by norm_num : Nat.Prime 4129) (by norm_num) (by simp)
    ((by decide +kernel : 4129 ∣ 2 ^ (8 * 43) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 4129 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_47 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 47) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 3308801 ∈ P := S2 3308801 prime_3308801 (by norm_num) (by simp)
    ((by decide +kernel : 3308801 ∣ 2 ^ (8 * 47) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 3308801 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_53 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 53) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1697 ∈ P := S2 1697 (by norm_num : Nat.Prime 1697) (by norm_num) (by simp)
    ((by decide +kernel : 1697 ∣ 2 ^ (8 * 53) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 1697 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 59) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 25342605037666235678081 ∈ P := S2 25342605037666235678081 prime_25342605037666235678081 (by norm_num) (by simp)
    ((by decide +kernel : 25342605037666235678081 ∣ 2 ^ (8 * 59) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 25342605037666235678081 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_67 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 67) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 4289 ∈ P := S2 4289 (by norm_num : Nat.Prime 4289) (by norm_num) (by simp)
    ((by decide +kernel : 4289 ∣ 2 ^ (8 * 67) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 4289 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_71 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 71) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 14254355329 ∈ P := S2 14254355329 prime_14254355329 (by norm_num) (by simp)
    ((by decide +kernel : 14254355329 ∣ 2 ^ (8 * 71) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 14254355329 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_73 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 73) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 32871186029052837857 ∈ P := S2 32871186029052837857 prime_32871186029052837857 (by norm_num) (by simp)
    ((by decide +kernel : 32871186029052837857 ∣ 2 ^ (8 * 73) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 32871186029052837857 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_79 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 79) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 286297736737 ∈ P := S2 286297736737 prime_286297736737 (by norm_num) (by simp)
    ((by decide +kernel : 286297736737 ∣ 2 ^ (8 * 79) + 1).trans hd)
  have g1 : 13 ∈ P := S1 13 (by norm_num : Nat.Prime 13) (by norm_num) (by simp) 286297736737 g0 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 13 g1 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_83 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 83) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 3508428556083287152033 ∈ P := S2 3508428556083287152033 prime_3508428556083287152033 (by norm_num) (by simp)
    ((by decide +kernel : 3508428556083287152033 ∣ 2 ^ (8 * 83) + 1).trans hd)
  have g1 : 12062621 ∈ P := S1 12062621 prime_12062621 (by norm_num) (by simp) 3508428556083287152033 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 12062621 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_89 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 89) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 290497 ∈ P := S2 290497 (by norm_num : Nat.Prime 290497) (by norm_num) (by simp)
    ((by decide +kernel : 290497 ∣ 2 ^ (8 * 89) + 1).trans hd)
  have g1 : 13 ∈ P := S1 13 (by norm_num : Nat.Prime 13) (by norm_num) (by simp) 290497 g0 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 13 g1 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_97 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 97) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 782209 ∈ P := S2 782209 (by norm_num : Nat.Prime 782209) (by norm_num) (by simp)
    ((by decide +kernel : 782209 ∣ 2 ^ (8 * 97) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 782209 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_101 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h61 : 61 ∉ P) (hd : 2 ^ (8 * 101) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 203617 ∈ P := S2 203617 (by norm_num : Nat.Prime 203617) (by norm_num) (by simp)
    ((by decide +kernel : 203617 ∣ 2 ^ (8 * 101) + 1).trans hd)
  have g1 : 61 ∈ P := S1 61 (by norm_num : Nat.Prime 61) (by norm_num) (by simp) 203617 g0 (by norm_num)
  exact h61 g1

theorem kill_a_103 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 103) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 19777 ∈ P := S2 19777 (by norm_num : Nat.Prime 19777) (by norm_num) (by simp)
    ((by decide +kernel : 19777 ∣ 2 ^ (8 * 103) + 1).trans hd)
  have g1 : 11 ∈ P := S1 11 (by norm_num : Nat.Prime 11) (by norm_num) (by simp) 19777 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 11 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_107 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 107) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1489441 ∈ P := S2 1489441 (by norm_num : Nat.Prime 1489441) (by norm_num) (by simp)
    ((by decide +kernel : 1489441 ∣ 2 ^ (8 * 107) + 1).trans hd)
  have g1 : 744721 ∈ P := S1 744721 (by norm_num : Nat.Prime 744721) (by norm_num) (by simp) 1489441 g0 (by norm_num)
  have g2 : 11 ∈ P := S1 11 (by norm_num : Nat.Prime 11) (by norm_num) (by simp) 744721 g1 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 11 g2 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_109 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 109) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 17547835073985096343806660481 ∈ P := S2 17547835073985096343806660481 prime_17547835073985096343806660481 (by norm_num) (by simp)
    ((by decide +kernel : 17547835073985096343806660481 ∣ 2 ^ (8 * 109) + 1).trans hd)
  have g1 : 11 ∈ P := S1 11 (by norm_num : Nat.Prime 11) (by norm_num) (by simp) 17547835073985096343806660481 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 11 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_113 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 113) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 3617 ∈ P := S2 3617 (by norm_num : Nat.Prime 3617) (by norm_num) (by simp)
    ((by decide +kernel : 3617 ∣ 2 ^ (8 * 113) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 3617 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_127 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 127) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 131101681409 ∈ P := S2 131101681409 prime_131101681409 (by norm_num) (by simp)
    ((by decide +kernel : 131101681409 ∣ 2 ^ (8 * 127) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 131101681409 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_131 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 131) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1211489 ∈ P := S2 1211489 (by norm_num : Nat.Prime 1211489) (by norm_num) (by simp)
    ((by decide +kernel : 1211489 ∣ 2 ^ (8 * 131) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 1211489 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_137 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 137) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 457024161409 ∈ P := S2 457024161409 prime_457024161409 (by norm_num) (by simp)
    ((by decide +kernel : 457024161409 ∣ 2 ^ (8 * 137) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 457024161409 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_139 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 139) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 934309676929 ∈ P := S2 934309676929 prime_934309676929 (by norm_num) (by simp)
    ((by decide +kernel : 934309676929 ∣ 2 ^ (8 * 139) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 934309676929 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_149 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 149) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 255373980342366346612993 ∈ P := S2 255373980342366346612993 prime_255373980342366346612993 (by norm_num) (by simp)
    ((by decide +kernel : 255373980342366346612993 ∣ 2 ^ (8 * 149) + 1).trans hd)
  have g1 : 127686990171183173306497 ∈ P := S1 127686990171183173306497 prime_127686990171183173306497 (by norm_num) (by simp) 255373980342366346612993 g0 (by norm_num)
  have g2 : 13 ∈ P := S1 13 (by norm_num : Nat.Prime 13) (by norm_num) (by simp) 127686990171183173306497 g1 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 13 g2 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_157 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 157) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 2024020769633129857 ∈ P := S2 2024020769633129857 prime_2024020769633129857 (by norm_num) (by simp)
    ((by decide +kernel : 2024020769633129857 ∣ 2 ^ (8 * 157) + 1).trans hd)
  have g1 : 167 ∈ P := S1 167 (by norm_num : Nat.Prime 167) (by norm_num) (by simp) 2024020769633129857 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 167 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_163 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 163) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 41729 ∈ P := S2 41729 (by norm_num : Nat.Prime 41729) (by norm_num) (by simp)
    ((by decide +kernel : 41729 ∣ 2 ^ (8 * 163) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 41729 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_173 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 173) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 166081 ∈ P := S2 166081 (by norm_num : Nat.Prime 166081) (by norm_num) (by simp)
    ((by decide +kernel : 166081 ∣ 2 ^ (8 * 173) + 1).trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 166081 g0 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_179 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 179) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 6925153 ∈ P := S2 6925153 prime_6925153 (by norm_num) (by simp)
    ((by decide +kernel : 6925153 ∣ 2 ^ (8 * 179) + 1).trans hd)
  have g1 : 17 ∈ P := S1 17 (by norm_num : Nat.Prime 17) (by norm_num) (by simp) 6925153 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 17 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_191 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 191) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 6113 ∈ P := S2 6113 (by norm_num : Nat.Prime 6113) (by norm_num) (by simp)
    ((by decide +kernel : 6113 ∣ 2 ^ (8 * 191) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 6113 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_193 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 193) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 37057 ∈ P := S2 37057 (by norm_num : Nat.Prime 37057) (by norm_num) (by simp)
    ((by decide +kernel : 37057 ∣ 2 ^ (8 * 193) + 1).trans hd)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 37057 g0 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_197 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 197) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 16655723119873239323195041 ∈ P := S2 16655723119873239323195041 prime_16655723119873239323195041 (by norm_num) (by simp)
    ((by decide +kernel : 16655723119873239323195041 ∣ 2 ^ (8 * 197) + 1).trans hd)
  have g1 : 281508753527 ∈ P := S1 281508753527 prime_281508753527 (by norm_num) (by simp) 16655723119873239323195041 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 281508753527 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_199 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 199) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 1835550529 ∈ P := S2 1835550529 prime_1835550529 (by norm_num) (by simp)
    ((by decide +kernel : 1835550529 ∣ 2 ^ (8 * 199) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 1835550529 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_211 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 211) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 94529 ∈ P := S2 94529 (by norm_num : Nat.Prime 94529) (by norm_num) (by simp)
    ((by decide +kernel : 94529 ∣ 2 ^ (8 * 211) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 94529 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_223 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 223) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 784961 ∈ P := S2 784961 (by norm_num : Nat.Prime 784961) (by norm_num) (by simp)
    ((by decide +kernel : 784961 ∣ 2 ^ (8 * 223) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 784961 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_227 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 227) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 50849 ∈ P := S2 50849 (by norm_num : Nat.Prime 50849) (by norm_num) (by simp)
    ((by decide +kernel : 50849 ∣ 2 ^ (8 * 227) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 50849 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_229 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 229) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 43969 ∈ P := S2 43969 (by norm_num : Nat.Prime 43969) (by norm_num) (by simp)
    ((by decide +kernel : 43969 ∣ 2 ^ (8 * 229) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 43969 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_233 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 233) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 7457 ∈ P := S2 7457 (by norm_num : Nat.Prime 7457) (by norm_num) (by simp)
    ((by decide +kernel : 7457 ∣ 2 ^ (8 * 233) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 7457 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_239 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 239) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 7649 ∈ P := S2 7649 (by norm_num : Nat.Prime 7649) (by norm_num) (by simp)
    ((by decide +kernel : 7649 ∣ 2 ^ (8 * 239) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 7649 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 257) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 346637541139803649 ∈ P := S2 346637541139803649 prime_346637541139803649 (by norm_num) (by simp)
    ((by decide +kernel : 346637541139803649 ∣ 2 ^ (8 * 257) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 346637541139803649 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_263 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 263) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 58913 ∈ P := S2 58913 (by norm_num : Nat.Prime 58913) (by norm_num) (by simp)
    ((by decide +kernel : 58913 ∣ 2 ^ (8 * 263) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 58913 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_269 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 269) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 71469409281476993 ∈ P := S2 71469409281476993 prime_71469409281476993 (by norm_num) (by simp)
    ((by decide +kernel : 71469409281476993 ∣ 2 ^ (8 * 269) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 71469409281476993 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_271 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 271) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 24403009 ∈ P := S2 24403009 prime_24403009 (by norm_num) (by simp)
    ((by decide +kernel : 24403009 ∣ 2 ^ (8 * 271) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 24403009 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_277 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 277) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 17729 ∈ P := S2 17729 (by norm_num : Nat.Prime 17729) (by norm_num) (by simp)
    ((by decide +kernel : 17729 ∣ 2 ^ (8 * 277) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 17729 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_281 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h151 : 151 ∉ P) (hd : 2 ^ (8 * 281) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, -, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 330590881 ∈ P := S2 330590881 prime_330590881 (by norm_num) (by simp)
    ((by decide +kernel : 330590881 ∣ 2 ^ (8 * 281) + 1).trans hd)
  have g1 : 5332111 ∈ P := S1 5332111 prime_5332111 (by norm_num) (by simp) 330590881 g0 (by norm_num)
  have g2 : 151 ∈ P := S1 151 (by norm_num : Nat.Prime 151) (by norm_num) (by simp) 5332111 g1 (by norm_num)
  exact h151 g2

theorem kill_a_283 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 283) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 21163672769 ∈ P := S2 21163672769 prime_21163672769 (by norm_num) (by simp)
    ((by decide +kernel : 21163672769 ∣ 2 ^ (8 * 283) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 21163672769 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_307 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 307) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 95096321 ∈ P := S2 95096321 prime_95096321 (by norm_num) (by simp)
    ((by decide +kernel : 95096321 ∣ 2 ^ (8 * 307) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 95096321 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_313 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 313) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 26766067896961 ∈ P := S2 26766067896961 prime_26766067896961 (by norm_num) (by simp)
    ((by decide +kernel : 26766067896961 ∣ 2 ^ (8 * 313) + 1).trans hd)
  have g1 : 541579 ∈ P := S1 541579 (by norm_num : Nat.Prime 541579) (by norm_num) (by simp) 26766067896961 g0 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 541579 g1 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_317 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 317) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 40577 ∈ P := S2 40577 (by norm_num : Nat.Prime 40577) (by norm_num) (by simp)
    ((by decide +kernel : 40577 ∣ 2 ^ (8 * 317) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 40577 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_331 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 331) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 275393 ∈ P := S2 275393 (by norm_num : Nat.Prime 275393) (by norm_num) (by simp)
    ((by decide +kernel : 275393 ∣ 2 ^ (8 * 331) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 275393 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_347 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g223s : 223 ∈ P) (hd : 2 ^ (8 * 347) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 5316192419977633 ∈ P := S2 5316192419977633 prime_5316192419977633 (by norm_num) (by simp)
    ((by decide +kernel : 5316192419977633 ∣ 2 ^ (8 * 347) + 1).trans hd)
  have g1 : 13 ∈ P := S1 13 (by norm_num : Nat.Prime 13) (by norm_num) (by simp) 5316192419977633 g0 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (by simp) 13 g1 223 g223s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_353 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g19s : 19 ∈ P) (hd : 2 ^ (8 * 353) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 33889 ∈ P := S2 33889 (by norm_num : Nat.Prime 33889) (by norm_num) (by simp)
    ((by decide +kernel : 33889 ∣ 2 ^ (8 * 353) + 1).trans hd)
  exact absurd (S3 5 (by norm_num) (by norm_num) (by simp) 33889 g0 19 g19s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_359 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 359) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 11489 ∈ P := S2 11489 (by norm_num : Nat.Prime 11489) (by norm_num) (by simp)
    ((by decide +kernel : 11489 ∣ 2 ^ (8 * 359) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 11489 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_367 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 367) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 47907670228193 ∈ P := S2 47907670228193 prime_47907670228193 (by norm_num) (by simp)
    ((by decide +kernel : 47907670228193 ∣ 2 ^ (8 * 367) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 47907670228193 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_373 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 373) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 23873 ∈ P := S2 23873 (by norm_num : Nat.Prime 23873) (by norm_num) (by simp)
    ((by decide +kernel : 23873 ∣ 2 ^ (8 * 373) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 23873 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_379 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 379) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 28903012993 ∈ P := S2 28903012993 prime_28903012993 (by norm_num) (by simp)
    ((by decide +kernel : 28903012993 ∣ 2 ^ (8 * 379) + 1).trans hd)
  have g1 : 197 ∈ P := S1 197 (by norm_num : Nat.Prime 197) (by norm_num) (by simp) 28903012993 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 197 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_383 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 383) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨-, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 122561 ∈ P := S2 122561 (by norm_num : Nat.Prime 122561) (by norm_num) (by simp)
    ((by decide +kernel : 122561 ∣ 2 ^ (8 * 383) + 1).trans hd)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 122561 g0 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_389 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 389) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 149377 ∈ P := S2 149377 (by norm_num : Nat.Prime 149377) (by norm_num) (by simp)
    ((by decide +kernel : 149377 ∣ 2 ^ (8 * 389) + 1).trans hd)
  have g1 : 3931 ∈ P := S1 3931 (by norm_num : Nat.Prime 3931) (by norm_num) (by simp) 149377 g0 (by norm_num)
  have g2 : 983 ∈ P := S1 983 (by norm_num : Nat.Prime 983) (by norm_num) (by simp) 3931 g1 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 983 g2 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

theorem kill_a_397 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (hd : 2 ^ (8 * 397) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num)) E
  have g0 : 38113 ∈ P := S2 38113 (by norm_num : Nat.Prime 38113) (by norm_num) (by simp)
    ((by decide +kernel : 38113 ∣ 2 ^ (8 * 397) + 1).trans hd)
  have g1 : 17 ∈ P := S1 17 (by norm_num : Nat.Prime 17) (by norm_num) (by simp) 38113 g0 (by norm_num)
  exact absurd (S3 3 (by norm_num) (by norm_num) (by simp) 17 g1 5 g5s (by norm_num)
    (by norm_num)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem sieve_a {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (g5s : 5 ∈ P) (g19s : 19 ∈ P) (g223s : 223 ∈ P) (h61 : 61 ∉ P) (h151 : 151 ∉ P) (hm : m % 16 = 8) :
    ∀ d ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83,
      89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 157, 163, 173, 179,
      191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 257, 263, 269, 271, 277,
      281, 283, 307, 313, 317, 331, 347, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ),
      ¬ d ∣ m := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h => kill_a_3 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_5 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_7 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_11 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_13 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_17 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_19 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_23 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_29 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_31 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_37 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_41 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_43 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_47 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_53 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_59 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_67 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_71 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_73 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_79 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_83 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_89 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_97 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_101 hP E h61 (two_lift (by omega))
  · exact fun h => kill_a_103 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_107 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_109 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_113 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_127 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_131 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_137 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_139 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_149 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_157 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_163 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_173 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_179 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_191 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_193 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_197 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_199 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_211 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_223 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_227 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_229 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_233 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_239 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_257 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_263 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_269 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_271 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_277 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_281 hP E h151 (two_lift (by omega))
  · exact fun h => kill_a_283 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_307 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_313 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_317 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_331 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_347 hP E g223s (two_lift (by omega))
  · exact fun h => kill_a_353 hP E g19s (two_lift (by omega))
  · exact fun h => kill_a_359 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_367 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_373 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_379 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_383 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_389 hP E g5s (two_lift (by omega))
  · exact fun h => kill_a_397 hP E g5s (two_lift (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 e
  obtain ⟨A1, h1⟩ := h1 e
  obtain ⟨A2, h2⟩ := h2 e
  refine ⟨max A1 A2, ?_⟩
  intro n perfect repeated he32 ha ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 he
  have hn : n ≠ 0 := perfect.2.ne'
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn repeated
  have hz : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect hz (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have dvd_of_mem {q : ℕ} (hq : q ∈ (n.primeFactors.erase 2).filter
      (fun r => ¬ r ∈ ({257} : Finset ℕ))) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have mem_of_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ 257) (hd : q ∣ n) :
      q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hd, hn⟩⟩,
      by simpa using hqz⟩
  have sieveA := sieve_a primes balance
    (mem_of_dvd (by norm_num) (by norm_num) (by norm_num) d5)
    (mem_of_dvd (by norm_num) (by norm_num) (by norm_num) d19)
    (mem_of_dvd (by norm_num) (by norm_num) (by norm_num) d223)
    (fun h => d61 (dvd_of_mem h))
    (fun h => d151 (dvd_of_mem h)) ha
  by_cases hs : 61 ∣ padicValNat 2 n
  · have lift : 2 ^ 488 + 1 ∣ 2 ^ padicValNat 2 n + 1 := two_lift (split_mod ha hs)
    exact (h1 n perfect repeated he32 ha ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 he sieveA hs
      (fun q hq hqz hqd => dvd_of_mem (forced_split primes balance lift q hq hqz hqd))).trans
      (le_max_left _ _)
  · exact (h2 n perfect repeated he32 ha ha24 d3 d5 d7 d13 d19 d31 d37 d61 d127 d151 d223 d1783 he sieveA hs).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1
