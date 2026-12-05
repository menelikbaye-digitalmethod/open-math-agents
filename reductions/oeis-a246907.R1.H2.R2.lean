import OMAReductions.R_oeis_a246907_R1
import Mathlib

namespace EvenSigma

open Finset ArithmeticFunction

private theorem sigma_lower_of_two_divisors {m a b : ℕ}
    (ha : a ∈ m.divisors) (hb : b ∈ m.divisors) (hab : a ≠ b) :
    a + b ≤ sigma 1 m := by
  rw [sigma_one_apply]
  calc
    a + b = ∑ d ∈ ({a, b} : Finset ℕ), d := by simp [hab]
    _ ≤ ∑ d ∈ m.divisors, d := by
      apply Finset.sum_le_sum_of_subset
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ha
      · exact hb

theorem divisor_pair_bound (A M v n m p q : ℕ)
    (hv : 0 < v) (hM : M + 1 = 2 * A) (hn : n = A * v)
    (hm : m = n + M * sigma 1 v) (hsol : sigma 1 m = 3 * n)
    (hp : 1 < p) (hpv : p ∣ v) (hq : 1 < q) (hqm : q ∣ m)
    (hm0 : 0 < m) : (A + M) * p + M * (q + 1) ≤ p * q := by
  obtain ⟨t, hvt⟩ := hpv
  obtain ⟨k, hmk⟩ := hqm
  have ht : 0 < t := by
    by_contra! ht
    have ht0 : t = 0 := by omega
    simp [hvt, ht0] at hv
  have hk : 0 < k := by
    by_contra! hk
    have hk0 : k = 0 := by omega
    simp [hmk, hk0] at hm0
  have htv : t < v := by
    simpa [hvt] using Nat.mul_lt_mul_of_pos_right hp ht
  have hkm : k < m := by
    simpa [hmk] using Nat.mul_lt_mul_of_pos_right hq hk
  have hsigv : v + t ≤ sigma 1 v :=
    sigma_lower_of_two_divisors
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hv.ne'⟩)
      (Nat.mem_divisors.mpr ⟨⟨p, by simpa [Nat.mul_comm] using hvt⟩, hv.ne'⟩)
      htv.ne'
  have hsigm : m + k ≤ sigma 1 m :=
    sigma_lower_of_two_divisors
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hm0.ne'⟩)
      (Nat.mem_divisors.mpr ⟨⟨q, by simpa [Nat.mul_comm] using hmk⟩, hm0.ne'⟩)
      hkm.ne'
  have hsmall : n + M * (v + t) ≤ m := by
    rw [hm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left M hsigv) n
  have hlarge : m * (q + 1) ≤ 3 * n * q := calc
    m * (q + 1) = (m + k) * q := by rw [hmk]; ring
    _ ≤ sigma 1 m * q := Nat.mul_le_mul_right q hsigm
    _ = 3 * n * q := by rw [hsol]
  have hscaled : (((A + M) * p + M) * (q + 1)) * t ≤ (3 * A * p * q) * t := calc
    (((A + M) * p + M) * (q + 1)) * t = (n + M * (v + t)) * (q + 1) := by
      rw [hn, hvt]
      ring
    _ ≤ m * (q + 1) := Nat.mul_le_mul_right (q + 1) hsmall
    _ ≤ 3 * n * q := hlarge
    _ = (3 * A * p * q) * t := by rw [hn, hvt]; ring
  have hbound : ((A + M) * p + M) * (q + 1) ≤ 3 * A * p * q :=
    Nat.le_of_mul_le_mul_right hscaled ht
  have hcoeff := congrArg (fun x : ℕ => x * (p * q)) hM
  change (M + 1) * (p * q) = (2 * A) * (p * q) at hcoeff
  nlinarith only [hbound, hcoeff]

end EvenSigma



namespace EvenSigma

open Finset ArithmeticFunction

theorem prime_power_exclusion (k p e : ℕ) (hp : p.Prime) (hodd : Odd p)
    (he : 0 < e) (hprime : (2^k*p^e + sigma 1 (2^k*p^e)).Prime) :
    sigma 1 (2^k*p^e + sigma 1 (2^k*p^e)) ≠ 3*(2^k*p^e) := by
  intro heq
  let A : ℕ := 2^k
  let q : ℕ := p^e
  let a : ℕ := sigma 1 A
  let s : ℕ := ∑ i ∈ range e, p^i
  let m : ℕ := A*q + sigma 1 (A*q)
  have hm : sigma 1 m = m + 1 := by
    simpa [geom_sum_two] using (sigma_one_apply_prime_pow (i := 1) hprime)
  change sigma 1 m = 3*(A*q) at heq
  have hcoprime : A.Coprime q := (hodd.coprime_two_left.pow_left k).pow_right e
  have hfactor : sigma 1 (A*q) = a*(s+q) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcoprime]
    change a * sigma 1 (p^e) = a*(s+q)
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
  have ha : a + 1 = 2*A := by
    dsimp [a, A]
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    simpa [pow_succ, Nat.mul_comm] using (geom_sum_mul_add (1 : ℕ) (k+1))
  have hrelation : a*s + 1 = q := by
    have hsum : sigma 1 (A*q) + 1 = 2*(A*q) := by
      have htotal : A*q + sigma 1 (A*q) + 1 = 3*(A*q) := hm.symm.trans heq
      omega
    rw [hfactor, ← Nat.mul_assoc, ← ha, Nat.mul_add, Nat.add_mul, one_mul] at hsum
    omega
  have hgeom : p*s + 1 = s+q :=
    (geom_sum_succ (x := p) (n := e)).symm.trans (sum_range_succ _ _)
  have hmul : p*s = (a+1)*s := by
    rw [Nat.add_mul, one_mul]
    omega
  have hs : 0 < s := by
    have hle : p^0 ≤ s := Finset.single_le_sum (f := fun i => p^i)
      (fun i _ => Nat.zero_le _) (mem_range.mpr he)
    exact Nat.succ_le_iff.mp (by simpa using hle)
  have hp_even : p = 2*A := (mul_right_cancel₀ hs.ne' hmul).trans ha
  exact (Nat.not_even_iff_odd.mpr hodd) ⟨A, by omega⟩

end EvenSigma


namespace OMA.R_oeis_a246907_R1_H2_R2

open Finset ArithmeticFunction

/-- A prime outer argument forces the even input to be almost perfect. -/
def H1 : Prop := ∀ k v : ℕ, 0 < k → 1 < v → Odd v →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → v ≠ p^e) →
  let A := 2^k
  let M := 2*A-1
  M*sigma 1 v + 1 = 2*A*v → ¬ (3*A*v-1).Prime

/-- In the composite case the divisor sums determine the outer argument, and
every nontrivial divisor of the odd part restricts the divisors of the outer argument. -/
def H2 : Prop := ∀ k v : ℕ, 0 < k → 1 < v → Odd v →
  let A := 2^k
  let M := 2*A-1
  let m := A*v + M*sigma 1 v
  ¬ m.Prime →
  (∀ p q : ℕ, 1 < p → p ∣ v → 1 < q → q ∣ m → (A+M)*p + M*(q+1) ≤ p*q) →
  sigma 1 m ≠ 3*(A*v)

private theorem two_sigma (k : ℕ) : sigma 1 (2^k) + 1 = 2*2^k := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 2)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1.H2 := by
  intro multi composite n hn heven hnon hsol
  obtain ⟨k,v,ho,hnv⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hnv
    exact (Nat.not_even_iff_odd.mpr ho) (hnv ▸ heven)
  have hv : 1 < v := by
    have h1 := hnon k
    rcases ho with ⟨t,ht⟩
    by_contra! h
    have he : v = 1 := by omega
    simp [he] at hnv
    exact h1 hnv
  let A := 2^k
  let M := 2*A-1
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : M+1=2*A := by dsimp [M]; omega
  have hpow : sigma 1 (2^k) = M := by have h := two_sigma k; change _ = 2*2^k-1; omega
  have hfac : sigma 1 n = M*sigma 1 v := by
    rw [hnv, isMultiplicative_sigma.map_mul_of_coprime (ho.coprime_two_left.pow_left _), hpow]
  let m := n + sigma 1 n
  have hm : m=n+M*sigma 1 v := by simp only [m,hfac]
  have hm' : m=A*v+M*sigma 1 v := by rw [hm, hnv]
  have hm0 : 0 < m := by dsimp [m]; omega
  change sigma 1 m = 3*n at hsol
  by_cases prime : m.Prime
  · by_cases pp : ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ v = p^e
    · obtain ⟨p,e,hp,hpo,he,rfl⟩ := pp
      have h := EvenSigma.prime_power_exclusion k p e hp hpo he
      apply h
      · simpa only [← hnv] using prime
      · simpa only [← hnv] using hsol
    · have hnp : ∀ p e : ℕ, p.Prime → Odd p → 0 < e → v ≠ p^e :=
        fun p e hp hp' he hv' => pp ⟨p,e,hp,hp',he,hv'⟩
      have hprime : sigma 1 m = m+1 := by
        simpa [sum_range_succ, Nat.add_comm] using
          (sigma_one_apply_prime_pow (i := 1) prime)
      have ha : M*sigma 1 v + 1 = 2*A*v := by
        rw [mul_assoc, ← hnv]
        omega
      have hno := multi k v hk hv ho hnp ha
      change ¬ (3*A*v-1).Prime at hno
      apply hno
      have heq : 3*A*v-1 = m := by rw [mul_assoc, ← hnv]; omega
      rwa [heq]
  · have sieve (p q : ℕ) (hp : 1 < p) (hpv : p ∣ v) (hq : 1 < q) (hqm : q ∣ m) :=
      EvenSigma.divisor_pair_bound A M v n m p q (by omega) hM hnv hm hsol hp hpv hq hqm hm0
    have hh := composite k v hk hv ho
    change (¬ (A*v + M*sigma 1 v).Prime) → _ at hh
    rw [← hm'] at hh
    exact hh prime sieve (by simpa only [← hnv] using hsol)

end OMA.R_oeis_a246907_R1_H2_R2