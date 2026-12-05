import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib.GroupTheory.OrderOfElement

/-!
Strengthens and structurally reduces step H2 (bounding odd divisors of the binary exponent a
in unitary perfect numbers whose sole repeated odd prime is 3 with e > 800 and e = 2 mod 4):

1. Coprimality / Lifting-the-Exponent obstruction (coprime_exponent_seed):
   no prime q > 3 can divide both a and 2^a + 1 (else Fermat + odd_pow_add_one_int forces
   q^2 | 2^a + 1, contradicting simple prime balance s5).
2. Exact multiplicative-order sieves via orderOf (2 : ZMod r) for three infinite families of
   blocked primes r > 3:
   - depth-1: r = 4 mod 5 (sharpening parent r = 19 mod 40 to exact orderOf(2), including
     primes r = 1 mod 8 with even order),
   - square-in-successor: q^2 | r + 1 for some prime q > 3 (via s6),
   - depth-2 cascade-to-5: w | r + 1 for some prime w = 4 mod 5 (via s1 and s8).
3. Explicit odd-case obstructions:
   - a % 578 ≠ 289 (via 79187 | 2^289 + 1, 6599 | 79187 + 1, 5 | 6599 + 1),
   - ¬(a % 2 = 1 ∧ 323 ∣ a) (self-collision at 43691 between 2^17 + 1 and 174763 + 1).
4. Structural split of bounding odd divisors u | a into two independent subgoals:
   - H1: uniform upper bound on odd prime divisors q | a,
   - H2: uniform upper bound on odd prime-power exponents k with q^k | a.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @cole-dexter

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

lemma two_val_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < padicValNat 2 n := by
  have h2 := two_dvd_of_isUnitaryPerfect hn
  have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.2.ne' h2
  rwa [Nat.factorization_def n Nat.prime_two] at hpos

lemma kernel_balance_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p := by
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hsimple 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3), h3n, hn.2.ne'⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hm h2 h3
    have hp := Nat.prime_of_mem_primeFactors hm
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    by_contra hne
    have hd : r ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
    exact h3 ((hsimple r).mp ⟨hp, h2, hd⟩)
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP, E⟩

theorem coprime_exponent_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq3 : 3 < q) (hqa : q ∣ padicValNat 2 n) :
    ¬ q ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨hP, E⟩ := kernel_balance_three hn hsimple
  obtain ⟨_, _, _, _, s5, _, _, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
  intro hd
  set a := padicValNat 2 n
  obtain ⟨b, hab⟩ := hqa
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  obtain ⟨k, hqk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdb : q ∣ 2 ^ b + 1 := by
    apply (ZMod.natCast_eq_zero_iff (2 ^ b + 1) q).mp
    have hza : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).mpr hd
    push_cast at hza ⊢
    rw [hab, mul_comm, pow_mul, ZMod.pow_card] at hza
    exact hza
  have hlift := odd_pow_add_one_int (2 ^ b : ℤ) k
  have hq_dvd_z : (q : ℤ) ∣ (2 ^ b : ℤ) + 1 := by exact_mod_cast hdb
  have hq2_dvd_sq : (q : ℤ) ^ 2 ∣ ((2 ^ b : ℤ) + 1) ^ 2 := pow_dvd_pow_of_dvd hq_dvd_z 2
  have hq2_dvd_lin : (q : ℤ) ^ 2 ∣ (2 * (k : ℤ) + 1) * ((2 ^ b : ℤ) + 1) := by
    have hqeq : (2 * (k : ℤ) + 1) = (q : ℤ) := by exact_mod_cast hqk.symm
    rw [hqeq, sq]
    exact mul_dvd_mul_left (q : ℤ) hq_dvd_z
  have hq2_dvd_sub : (q : ℤ) ^ 2 ∣ (2 ^ b : ℤ) ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * ((2 ^ b : ℤ) + 1) :=
    hq2_dvd_sq.trans hlift
  have hq2_dvd_pow : (q : ℤ) ^ 2 ∣ (2 ^ b : ℤ) ^ (2 * k + 1) + 1 := by
    have := dvd_add hq2_dvd_sub hq2_dvd_lin
    simpa [sub_add_cancel] using this
  have hpow_eq : (2 ^ b : ℤ) ^ (2 * k + 1) + 1 = ((2 ^ a + 1 : ℕ) : ℤ) := by
    push_cast
    rw [← pow_mul, ← hqk, mul_comm, ← hab]
  rw [hpow_eq] at hq2_dvd_pow
  have hq2_nat : q * q ∣ 2 ^ a + 1 := by
    rw [← sq]
    exact_mod_cast hq2_dvd_pow
  have hq3mem : q ∉ ({3} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  exact s5 q hq (by omega) hq3mem hq2_nat

theorem even_order_dvd_one_add_pow {r b k : ℕ} (hr : r.Prime) (hb : ¬ r ∣ b)
    (heven : Even (orderOf (b : ZMod r)))
    (hk : k % orderOf (b : ZMod r) = orderOf (b : ZMod r) / 2) :
    r ∣ 1 + b ^ k := by
  have : Fact r.Prime := ⟨hr⟩
  have hbnz : (b : ZMod r) ≠ 0 := by
    intro h
    exact hb ((ZMod.natCast_eq_zero_iff b r).mp h)
  have hfin : IsOfFinOrder (b : ZMod r) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨r - 1, Nat.sub_pos_of_lt hr.one_lt, ZMod.pow_card_sub_one_eq_one hbnz⟩
  have hpos : 0 < orderOf (b : ZMod r) := orderOf_pos_iff.mpr hfin
  obtain ⟨d, hmd⟩ := heven
  have hd_pos : 0 < d := by omega
  have h2d : orderOf (b : ZMod r) = 2 * d := by omega
  have hsq : ((b : ZMod r) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← h2d]
    exact pow_orderOf_eq_one (b : ZMod r)
  have hne1 : (b : ZMod r) ^ d ≠ 1 := by
    intro h1
    have hle := orderOf_le_of_pow_eq_one hd_pos h1
    omega
  have hneg : (b : ZMod r) ^ d = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exact False.elim (hne1 h1)
    · exact hneg
  have hdvd_d : r ∣ 1 + b ^ d := by
    apply (ZMod.natCast_eq_zero_iff (1 + b ^ d) r).mp
    push_cast
    rw [hneg]
    ring
  have hk' : k % (2 * d) = d := by
    rw [h2d] at hk
    simpa [Nat.mul_div_right d (by decide : 0 < 2)] using hk
  exact hdvd_d.trans (one_add_pow_dvd_of_odd_mul hk')

theorem avoid_square_succ {n r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hr : r.Prime) (hr3 : 3 < r) (hq : q.Prime) (hq3 : 3 < q) (hqr : q ^ 2 ∣ r + 1) :
    ¬ r ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨hP, E⟩ := kernel_balance_three hn hsimple
  obtain ⟨_, s2, _, _, _, s6, _, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
  intro hd
  have hrP := s2 r hr (by omega) (by simp only [Finset.mem_singleton]; omega) hd
  have hqq : q * q ∣ r + 1 := by rwa [← sq]
  exact s6 q hq (by omega) (by simp only [Finset.mem_singleton]; omega) r hrP hqq

theorem avoid_depth_two_five {n r w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2)
    (hr : r.Prime) (hr3 : 3 < r) (hw : w.Prime) (hw5 : w % 5 = 4) (hwr : w ∣ r + 1) :
    ¬ r ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨hP, E⟩ := kernel_balance_three hn hsimple
  obtain ⟨s1, s2, _, _, _, _, _, s8⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
  have hd5 : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) he)
  have hblock := s8 5 (by decide) (by decide) (by decide) hd5
  intro hd
  have hrP := s2 r hr (by omega) (by simp only [Finset.mem_singleton]; omega) hd
  have hw2 : w ≠ 2 := by omega
  have hw3 : w ∉ ({3} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  have hwP := s1 w hw hw2 hw3 r hrP hwr
  exact hblock w hwP (by omega)

theorem order_sieves {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    (∀ r : ℕ, r.Prime → r % 5 = 4 → Even (orderOf (2 : ZMod r)) →
      padicValNat 2 n % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) ∧
    (∀ r q : ℕ, r.Prime → 3 < r → q.Prime → 3 < q → q ^ 2 ∣ r + 1 →
      Even (orderOf (2 : ZMod r)) →
      padicValNat 2 n % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) ∧
    (∀ r w : ℕ, r.Prime → 3 < r → w.Prime → w % 5 = 4 → w ∣ r + 1 →
      Even (orderOf (2 : ZMod r)) →
      padicValNat 2 n % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr hr5 hev hk
    have hr2 : ¬ r ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide) h
      omega
    have hd := even_order_dvd_one_add_pow hr hr2 hev hk
    exact (avoid_four hn hsimple he hr hr5).2 hd
  · intro r q hr hr3 hq hq3 hqr hev hk
    have hr2 : ¬ r ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide) h
      omega
    have hd := even_order_dvd_one_add_pow hr hr2 hev hk
    exact avoid_square_succ hn hsimple hr hr3 hq hq3 hqr (by simpa [add_comm] using hd)
  · intro r w hr hr3 hw hw5 hwr hev hk
    have hr2 : ¬ r ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide) h
      omega
    have hd := even_order_dvd_one_add_pow hr hr2 hev hk
    exact avoid_depth_two_five hn hsimple he hr hr3 hw hw5 hwr (by simpa [add_comm] using hd)

theorem odd_a_not_dvd_289 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 % 4 = 2) :
    padicValNat 2 n % 578 ≠ 289 := by
  intro hmod
  have h1 : 1 + 2 ^ 289 ∣ 1 + 2 ^ padicValNat 2 n := one_add_pow_dvd_of_odd_mul (e0 := 289) hmod
  have hp79187 : Nat.Prime 79187 := by norm_num
  have hp6599 : Nat.Prime 6599 := by norm_num
  have hd79187 : 79187 ∣ 1 + 2 ^ 289 := by
    apply (ZMod.natCast_eq_zero_iff (1 + 2 ^ 289) 79187).mp
    decide
  have hda : 79187 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa [add_comm] using hd79187.trans h1
  exact avoid_depth_two_five hn hsimple he hp79187 (by decide) hp6599 (by decide) (by decide) hda

theorem odd_a_not_dvd_323 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsimple : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ¬ (padicValNat 2 n % 2 = 1 ∧ 323 ∣ padicValNat 2 n) := by
  rintro ⟨hodd, hd323⟩
  obtain ⟨hP, E⟩ := kernel_balance_three hn hsimple
  obtain ⟨_, s2, _, s4, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow (z := 3) (e := n.factorization 3) (by decide)) E
  have hmod17 : padicValNat 2 n % 34 = 17 := by
    obtain ⟨m, hm⟩ := hd323
    omega
  have hmod19 : padicValNat 2 n % 38 = 19 := by
    obtain ⟨m, hm⟩ := hd323
    omega
  have hp43691 : Nat.Prime 43691 := by norm_num
  have hp174763 : Nat.Prime 174763 := by norm_num
  have hd43691 : 43691 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 : 43691 ∣ 1 + 2 ^ 17 := by decide
    simpa [add_comm] using h1.trans (one_add_pow_dvd_of_odd_mul (e0 := 17) hmod17)
  have hd174763 : 174763 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 : 174763 ∣ 1 + 2 ^ 19 := by decide
    simpa [add_comm] using h1.trans (one_add_pow_dvd_of_odd_mul (e0 := 19) hmod19)
  have hmem : 174763 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    s2 174763 hp174763 (by decide) (by decide) hd174763
  exact s4 43691 hp43691 (by decide) (by decide) hd43691 174763 hmem (by decide)

/-- Bound the odd prime divisors of a surviving binary exponent a. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ,
    let e := n.factorization 3
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 4 = 2 →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → r % 120 = 29 → e % (r - 1) ≠ r / 2) →
    (∀ r : ℕ, r.Prime → r % 40 = 19 → a % (r - 1) ≠ r / 2) →
    (∀ q : ℕ, q.Prime → 3 < q → q ∣ a → ¬ q ∣ 2 ^ a + 1) →
    (∀ r : ℕ, r.Prime → r % 5 = 4 → Even (orderOf (2 : ZMod r)) →
      a % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) →
    (∀ r q : ℕ, r.Prime → 3 < r → q.Prime → 3 < q → q ^ 2 ∣ r + 1 →
      Even (orderOf (2 : ZMod r)) →
      a % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) →
    (∀ r w : ℕ, r.Prime → 3 < r → w.Prime → w % 5 = 4 → w ∣ r + 1 →
      Even (orderOf (2 : ZMod r)) →
      a % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) →
    a % 578 ≠ 289 →
    ¬ (a % 2 = 1 ∧ 323 ∣ a) →
    ∀ q : ℕ, q.Prime → Odd q → q ∣ a → q ≤ P

/-- Bound the odd prime-power exponents dividing a surviving binary exponent a. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ,
    let e := n.factorization 3
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < e →
    e % 4 = 2 →
    (∀ d ∈ ({502,503,508,509,512,514,521,523,524,526,538,541,542,547,548,554,556,557,562,563,566,569,571,586,587,593,596,599,601,604,607,613,614,617,619,622,626,628,631,634,641,643,647,652,653,659,661,662,668,673,674,677,683,691,692,694,698,701,706,709,716,718,719,724,727,733,734,739,743,746,751,757,758,761,766,769,772,773,778,787,788,794,796,797} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({31,40,41,43,44,47,49,53,58,61,71,73,79,88,89,92,93,101,103,104,107,109,113,127,128,129,136,137,139,148,151,159,161,163,164,166,167,172,173,174,176,178,179,181,183,184,187,188,191,193,194,197,199,200} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2,6,9,11,13,21,23,158,169,219,272,302,332,356,373} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → r % 120 = 29 → e % (r - 1) ≠ r / 2) →
    (∀ r : ℕ, r.Prime → r % 40 = 19 → a % (r - 1) ≠ r / 2) →
    (∀ q : ℕ, q.Prime → 3 < q → q ∣ a → ¬ q ∣ 2 ^ a + 1) →
    (∀ r : ℕ, r.Prime → r % 5 = 4 → Even (orderOf (2 : ZMod r)) →
      a % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) →
    (∀ r q : ℕ, r.Prime → 3 < r → q.Prime → 3 < q → q ^ 2 ∣ r + 1 →
      Even (orderOf (2 : ZMod r)) →
      a % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) →
    (∀ r w : ℕ, r.Prime → 3 < r → w.Prime → w % 5 = 4 → w ∣ r + 1 →
      Even (orderOf (2 : ZMod r)) →
      a % orderOf (2 : ZMod r) ≠ orderOf (2 : ZMod r) / 2) →
    a % 578 ≠ 289 →
    ¬ (a % 2 = 1 ∧ 323 ∣ a) →
    ∀ q k : ℕ, q.Prime → Odd q → q ^ k ∣ a → k ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hP hE
  obtain ⟨P, hP⟩ := hP
  obtain ⟨E, hE⟩ := hE
  refine ⟨(max P 1 ^ E) ^ (P + 1), ?_⟩
  intro n e a hn hS heLarge he se s₁ s₂ s₃ hEr hAr u hu hua
  have hcop : ∀ q : ℕ, q.Prime → 3 < q → q ∣ padicValNat 2 n → ¬ q ∣ 2 ^ padicValNat 2 n + 1 :=
    fun q hq hq3 hqa => coprime_exponent_seed hn hS hq hq3 hqa
  obtain ⟨hord1, hord2, hord3⟩ := order_sieves hn hS he
  have h289 := odd_a_not_dvd_289 hn hS he
  have h323 := odd_a_not_dvd_323 hn hS
  have hPq := hP n hn hS heLarge he se s₁ s₂ s₃ hEr hAr hcop hord1 hord2 hord3 h289 h323
  have hEk := hE n hn hS heLarge he se s₁ s₂ s₃ hEr hAr hcop hord1 hord2 hord3 h289 h323
  have ha_pos : 0 < padicValNat 2 n := two_val_pos hn
  have hu_ne : u ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hua ha_pos)
  have hfac := Nat.prod_factorization_pow_eq_self hu_ne
  rw [← hfac]
  have hsub : u.primeFactors ⊆ Finset.range (P + 1) := by
    intro q hqm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hqu := Nat.dvd_of_mem_primeFactors hqm
    have hqodd : Odd q := by
      rcases hq.eq_two_or_odd with rfl | hodd
      · obtain ⟨k, hk⟩ := hu
        have := Nat.dvd_trans hqu (dvd_refl u)
        omega
      · exact Nat.odd_iff.mpr hodd
    have hqle := hPq q hq hqodd (hqu.trans hua)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hqle)
  calc
    ∏ q ∈ u.primeFactors, q ^ u.factorization q
      ≤ ∏ _q ∈ u.primeFactors, max P 1 ^ E := by
        apply Finset.prod_le_prod'
        intro q hqm
        have hq := Nat.prime_of_mem_primeFactors hqm
        have hqu := Nat.dvd_of_mem_primeFactors hqm
        have hqodd : Odd q := by
          rcases hq.eq_two_or_odd with rfl | hodd
          · obtain ⟨k, hk⟩ := hu
            omega
          · exact Nat.odd_iff.mpr hodd
        have hqle : q ≤ max P 1 := le_trans (hPq q hq hqodd (hqu.trans hua)) (le_max_left P 1)
        have hkle : u.factorization q ≤ E :=
          hEk q (u.factorization q) hq hqodd ((Nat.ordProj_dvd u q).trans hua)
        exact le_trans (Nat.pow_le_pow_left hqle _) (Nat.pow_le_pow_right (le_max_right P 1) hkle)
    _ ≤ ∏ _q ∈ Finset.range (P + 1), max P 1 ^ E := by
        apply Finset.prod_le_prod_of_subset_of_one_le' hsub
        intro _ _ _
        exact one_le_pow₀ (le_max_right P 1)
    _ = (max P 1 ^ E) ^ (P + 1) := by
        rw [Finset.prod_const, Finset.card_range]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
