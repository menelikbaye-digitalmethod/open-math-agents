import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
For an odd binary exponent a, every divisor d > 1 congruent to 1 modulo 4
for which 2d+1 is prime forces both 2d+1 and d+1 to divide the unitary perfect
number. This applies also to d = a in the present branch, where a is 5 modulo 8.

When 2a+1 is composite, the first remaining bound incorporates the restrictions
from all proper divisors. When it is prime, the second bound concerns only
the odd primes greater than three dividing a+1. Each occurs simply and has only one source in the unitary divisor product,
namely (2a+1)+1. Its own successor also divides twice n. The known exponent of three then gives an explicit
factorial bound for a+1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R2

/-- Each prime-power term in the unitary divisor product divides twice the number. -/
private theorem term_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pr : r.Prime) (dr : r ∣ n) : 1 + r ^ n.factorization r ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨pr, dr, hn.2.ne'⟩)

private theorem two_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) : 2 ∣ n := by
  have h := (Nat.pow_dvd_iff_le_padicValNat (p := 2) (k := 1) (by decide) hn.2.ne').mpr ha.pos
  simpa using h

private theorem simple_exponent {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (pr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) (dr : r ∣ n) : n.factorization r = 1 := by
  have pos := pr.factorization_pos_of_dvd hn.2.ne' dr
  have lo : ¬ 2 ≤ n.factorization r := fun h => h3 ((hr r).mp
    ⟨pr, h2, (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

/-- Euler's criterion supplies the binary divisor for any prime 2d+1 congruent to 3 modulo 8. -/
private theorem binary_seed {d q : ℕ} (hq : q.Prime) (heq : q = 2*d+1) (h8 : q%8=3) :
    q ∣ 2^d+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have htwo : q ≠ 2 := by omega
  have hsym : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two htwo, ZMod.χ₈_nat_eq_if_mod_eight, h8, show q % 2 = 1 by omega]
    decide
  have hpow := legendreSym.eq_pow q 2
  rw [hsym, show q / 2 = d by omega] at hpow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h : (2 : ZMod q)^d = -1 := by simpa using hpow.symm
  rw [h]
  simp

theorem forced_divisors {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (ha : Odd (padicValNat 2 n))
    (hd : 1 < d) (hclass : d % 4 = 1) (hdiv : d ∣ padicValNat 2 n) (hq : (2*d+1).Prime) :
    2*d+1 ∣ n ∧ d+1 ∣ n := by
  let q := 2*d+1
  have q2 : q ≠ 2 := by dsimp [q]; omega
  have q3 : q ≠ 3 := by dsimp [q]; omega
  have qp : q.Prime := hq
  have hseed := binary_seed qp (d := d) rfl (by dsimp [q]; omega)
  have hqsource : q ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at ha ⊢
    have hodd := (Nat.odd_mul.mp ha).2
    rw [pow_mul]
    exact hseed.trans (by simpa using hodd.nat_add_dvd_pow_add_pow (x := 2^d) (y := 1))
  have src2 := term_dvd hn Nat.prime_two (two_dvd hn ha)
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1] at src2
  have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left (hqsource.trans src2)
  have srcq := term_dvd hn qp qn
  rw [simple_exponent hn hr qp q2 q3 qn, pow_one, show 1+q = 2*(d+1) by dsimp [q]; omega] at srcq
  exact ⟨qn, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) srcq⟩

/-- A prime greater than three which divides q+1 cannot occur in a second factor of the unitary divisor product. -/
theorem separate_sources {n q r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (qp : q.Prime) (ql : 3 < q) (qn : q ∣ n) (rp : r.Prime) (rl : 3 < r) (rd : r ∣ q+1)
    (tm : t ∈ n.primeFactors) (tq : t ≠ q) : ¬ r ∣ 1+t^n.factorization t := by
  intro rt
  have qm := Nat.mem_primeFactors.mpr ⟨qp, qn, hn.2.ne'⟩
  have sub : ({t,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact tm
    · exact qm
  have terms := Finset.prod_dvd_prod_of_subset {t,q} n.primeFactors
    (fun z : ℕ => 1+z^n.factorization z) sub
  rw [Finset.prod_pair tq, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at terms
  simp only [simple_exponent hn hr qp (by omega) (by omega) qn, pow_one] at terms
  have sq : r^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul rt (by simpa only [Nat.add_comm 1] using rd : r ∣ 1+q)).trans terms
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr (by omega)).pow_left 2
  exact (by omega : r ≠ 3) ((hr r).mp ⟨rp, by omega, cop.dvd_of_dvd_mul_left sq⟩)

/-- Since a+1 divides n, its prime exponents are at most eleven.
A bound on its prime divisors therefore bounds the whole successor. -/
theorem successor_dvd_factorial {n a B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (h11 : n.factorization 3 = 11)
    (h8 : a%8 = 5) (hs : a+1 ∣ n)
    (cap : ∀ p : ℕ, p.Prime → 3 < p → p ∣ a+1 → p ≤ B) :
    a+1 ∣ (max 3 B).factorial^11 := by
  apply (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero a) (pow_ne_zero _ (Nat.factorial_ne_zero _))).mp
  intro p
  change (a+1).factorization p ≤ ((max 3 B).factorial ^ 11).factorization p
  by_cases hz : (a+1).factorization p = 0
  · simp [hz]
  have pr : p.Prime := by
    by_contra h
    exact hz (Nat.factorization_eq_zero_of_not_prime _ h)
  have pd := Nat.dvd_of_factorization_pos hz
  have le : p ≤ max 3 B := by
    by_cases small : p ≤ 3
    · exact small.trans (le_max_left _ _)
    · exact (cap p pr (by omega) pd).trans (le_max_right _ _)
  have pos := pr.factorization_pos_of_dvd (Nat.factorial_ne_zero (max 3 B)) (Nat.dvd_factorial pr.pos le)
  have mono : (a+1).factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero a) hn.2.ne').mpr hs p
  have bound : (a+1).factorization p ≤ 11 := by
    by_cases h2 : p = 2
    · subst p
      have no : ¬ 2 ≤ (a+1).factorization 2 := by
        intro h
        have dv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero a)).mpr h
        change 4 ∣ a+1 at dv
        omega
      omega
    by_cases h3 : p = 3
    · subst p
      omega
    rw [simple_exponent hn hr pr h2 h3 (pd.trans hs)] at mono
    omega
  simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- Bound exponents with composite 2a+1 under the successor conditions from all their divisors. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → a % 2 = 1 → 262 ≤ a →
    (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7 →
    a.primeFactors.card ≤ 2 → a % 8 = 5 →
    ¬ (2*a+1).Prime →
    (∀ d : ℕ, 1 < d → d % 4 = 1 → d ∣ a → (2*d+1).Prime →
      2*d+1 ∣ n ∧ d+1 ∣ n ∧ (∀ r : ℕ, r.Prime → 3 < r → r ∣ d+1 →
        ∀ t ∈ n.primeFactors, t ≠ 2*d+1 → ¬ r ∣ 1+t^n.factorization t)) →
    a ≤ C

/-- In the prime case, bound the simple prime divisors of a+1 whose only source is (2a+1)+1. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → a % 2 = 1 → 262 ≤ a →
    (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7 →
    a.primeFactors.card ≤ 2 → a % 8 = 5 →
    (2*a+1).Prime → 2*a+1 ∣ n → a+1 ∣ n →
    ∀ r : ℕ, r.Prime → 3 < r → r ∣ a+1 → r ∣ n → n.factorization r = 1 →
      r+1 ∣ 2*n → (∀ t ∈ n.primeFactors, t ≠ 2*a+1 → ¬ r ∣ 1+t^n.factorization t) → r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1.H3 := by
  rintro ⟨C, comp⟩ ⟨B, primes⟩
  refine ⟨max C ((max 3 B).factorial ^ 11), ?_⟩
  intro n hn hr eleven odd large sieve modThree count modEight
  let a := padicValNat 2 n
  have ao : Odd (padicValNat 2 n) := Nat.odd_iff.mpr odd
  have force (d : ℕ) (hd : 1 < d) (hm : d%4 = 1) (dv : d ∣ a) (qp : (2*d+1).Prime) :
      2*d+1 ∣ n ∧ d+1 ∣ n ∧ (∀ r : ℕ, r.Prime → 3 < r → r ∣ d+1 →
        ∀ t ∈ n.primeFactors, t ≠ 2*d+1 → ¬ r ∣ 1+t^n.factorization t) := by
    obtain ⟨qn, sn⟩ := forced_divisors hn hr ao hd hm dv qp
    refine ⟨qn, sn, ?_⟩
    intro r rp rl rd t tm tq
    have divq : r ∣ (2*d+1)+1 := by
      rw [show (2*d+1)+1 = 2*(d+1) by omega]
      exact rd.trans (dvd_mul_left _ _)
    exact separate_sources hn hr qp (by omega) qn rp rl divq tm tq
  by_cases qp : (2*a+1).Prime
  · have m8 : a % 8 = 5 := modEight
    have big : 262 ≤ a := large
    have parts := force a (by omega) (by omega) (dvd_refl _) qp
    have cap (r : ℕ) (rp : r.Prime) (rl : 3 < r) (rd : r ∣ a+1) : r ≤ B := by
      have rn := rd.trans parts.2.1
      have one := simple_exponent hn hr rp (by omega) (by omega) rn
      have sr := term_dvd hn rp rn
      rw [one, pow_one, Nat.add_comm 1] at sr
      exact primes n hn hr eleven odd large sieve modThree count modEight qp
        parts.1 parts.2.1 r rp rl rd rn one sr (parts.2.2 r rp rl rd)
    have smooth := successor_dvd_factorial hn hr eleven m8 parts.2.1 cap
    have size := Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) smooth
    exact (Nat.le_succ a).trans (size.trans (le_max_right _ _))
  · exact (comp n hn hr eleven odd large sieve modThree count modEight qp force).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H3_R2
