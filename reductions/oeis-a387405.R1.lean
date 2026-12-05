import OMAStatements.S_oeis_a387405

-- Reduction oeis-a387405.R1 of OEIS A387405.
-- Credit: @masmt555

/-!
This reduction classifies the quasi-friendly divisor of the input following the problem studied
by C. A. Holdener and J. A. Holdener, *Characterizing Quasi-Friendly Divisors*, JIS 23 (2020),
Theorems 4, 15, 16, 18 and Proposition 22. The disjoint divisor-list argument gives both
the multiplier classification and the minimum on the output side.
https://cs.uwaterloo.ca/journals/JIS/VOL23/Holdener/holdener4.html
-/


open Finset ArithmeticFunction
namespace OMA.S_oeis_a387405

private theorem reduced_nat_fraction (a b : ℕ) (hb : 0 < b) (hp : a.Coprime b) :
    ((a:ℚ)/b).num=(a:ℤ) ∧ ((a:ℚ)/b).den=b := by
  have : Nat.Coprime (a:ℤ).natAbs (b:ℤ).natAbs := by simpa using hp
  constructor
  · simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb) this
  · have hden : (((a:ℚ)/b).den : ℤ)=(b:ℤ) := by
      simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb) this
    exact_mod_cast hden

theorem A240923_normalized (d : ℕ) (hd : 0 < d) (hA : A240923 d=1) :
    let m := d.gcd (sg d)
    let e := d/m
    sg d=m*(sg e+1) ∧ (sg e+1).Coprime e := by
  let m := d.gcd (sg d)
  let e := d/m
  let a := sg d/m
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hd
  have dm : m*e=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have am : m*a=sg d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ed : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at dm
    omega
  have cp : Nat.Coprime a e := (Nat.coprime_div_gcd_div_gcd (m:=d) (n:=sg d) hm).symm
  have ratio : (sg d:ℚ)/d = (a:ℚ)/e := by
    rw [← am,← dm,Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_left _ _ (by exact_mod_cast hm.ne' : (m:ℚ)≠0)
  obtain ⟨hn,hden⟩ := reduced_nat_fraction a e ed cp
  rw [A240923,ratio,hn,hden] at hA
  have ha : a=sg e+1 := by omega
  change sg d=m*(sg e+1) ∧ (sg e+1).Coprime e
  exact ⟨ha ▸ am.symm,ha ▸ cp⟩


private theorem threeSum_next (r : ℕ) : (fun j : ℕ => ∑ i ∈ range (j+1), 3^i) (r+1)=3*(fun j : ℕ => ∑ i ∈ range (j+1), 3^i) r+1 := by
  dsimp only
  exact geom_sum_succ

private theorem threeSum_even_index (k : ℕ) : (fun j : ℕ => ∑ i ∈ range (j+1), 3^i) (2*k)%2=1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,threeSum_next,threeSum_next]
    omega

private theorem sg_double_three (r : ℕ) : sg (2*3^r)=3*(fun j : ℕ => ∑ i ∈ range (j+1), 3^i) r := by
  have c : Nat.Coprime 2 (3^r) := (show Nat.Coprime 2 3 by decide).pow_right r
  change (∑ i ∈ (2*3^r).divisors,i)=_
  rw [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime c,sigma_one_apply_prime_pow Nat.prime_three]
  congr 1

private theorem double_three_member (k : ℕ) : A240923 (2*3^(2*k+2))=1 := by
  let r := 2*k+1
  let e := 2*3^r
  let a := (fun j : ℕ => ∑ i ∈ range (j+1), 3^i) (r+1)
  have ht (k : ℕ) : ((fun j : ℕ => ∑ i ∈ range (j+1), 3^i) (2*k)).Coprime 2 := by
    apply Nat.coprime_comm.mp
    rw [Nat.prime_two.coprime_iff_not_dvd]
    have h := threeSum_even_index k
    omega
  have h2 : a.Coprime 2 := by simpa [a,r,show 2*k+1+1=2*(k+1) by omega] using ht (k+1)
  have h3 : a.Coprime 3 := by
    apply Nat.coprime_comm.mp
    rw [Nat.prime_three.coprime_iff_not_dvd]
    change ¬3 ∣ (fun j : ℕ => ∑ i ∈ range (j+1), 3^i) (r+1)
    rw [threeSum_next r]
    omega
  have cp : a.Coprime e := h2.mul_right (h3.pow_right r)
  have ed : 0 < e := by dsimp [e]; positivity
  obtain ⟨hn,hden⟩ := reduced_nat_fraction a e ed cp
  have d : 2*3^(2*k+2)=3*e := by dsimp [e,r]; rw [pow_succ]; ring
  have sd : sg (2*3^(2*k+2))=3*a := sg_double_three _
  have ratio : (sg (2*3^(2*k+2)) : ℚ) / (2*3^(2*k+2):ℕ) = (a:ℚ)/e := by
    rw [sd,d,Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_left _ _ (by norm_num : ((3:ℕ):ℚ)≠0)
  have sa : a=sg e+1 := by rw [show sg e=3*(fun j : ℕ => ∑ i ∈ range (j+1), 3^i) r from sg_double_three _, show a=(fun j : ℕ => ∑ i ∈ range (j+1), 3^i) (r+1) from rfl,threeSum_next]
  unfold A240923
  rw [ratio,hn,hden]
  omega

theorem A240991_member (n : ℕ) : 0<A240991 n ∧ A240923 (A240991 n)=1 := by
  apply Nat.nth_mem_of_infinite (p:=fun m => 0 < m ∧ A240923 m = 1) _ (n-1)
  have mono : StrictMono (fun k : ℕ => 2*3^(2*k+2)) := by
    intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1<3) (by omega)) (by decide)
  apply (Set.infinite_range_of_injective mono.injective).mono
  rintro _ ⟨k,rfl⟩
  exact ⟨by positivity,double_three_member k⟩



end OMA.S_oeis_a387405


/-!
The Euclid–Euler factorization proof and the prime-power sum below are adapted
from Aaron Anderson's Archive/Wiedijk100Theorems/PerfectNumbers.lean in Mathlib,
Copyright (c) 2020 Aaron Anderson, released under Apache 2.0. They are included
locally because the contest checks Mathlib imports but does not build Archive.
-/

namespace OMA.PerfectNumerator

open OMA.S_oeis_a387405 ArithmeticFunction Finset
open scoped sigma

private theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : σ 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

/-- Euclid's theorem that Mersenne primes induce perfect numbers -/
private theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

/-- **Perfect Number Theorem**: Euler's theorem that even perfect numbers can be factored as a
  power of two times a Mersenne prime. -/
private theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]


theorem even_perfect_split (d : ℕ) (hd : 0<d) (he : Even d) (hs : sg d=2*d) :
    ∃ p a b : ℕ, p.Prime ∧ p∣d ∧ d=p^a*b ∧ p.Coprime b ∧ sg b=p := by
  have hp : Nat.Perfect d := (Nat.perfect_iff_sum_divisors_eq_two_mul hd).2 hs
  obtain ⟨k,prime,eq⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect he hp
  refine ⟨mersenne (k+1),1,2^k,prime,?_,?_,?_,?_⟩
  · rw [eq]; exact dvd_mul_left _ _
  · simpa [mul_comm] using eq
  · exact (Odd.coprime_two_right (by simp)).pow_right _
  · simpa [sg,sigma_one_apply] using sigma_two_pow_eq_mersenne_succ k

end OMA.PerfectNumerator


open OMA.S_oeis_a387405
namespace OMA.QuasiFriendly

/-- The scaled divisor list is a subset of the divisors of the product. -/
private theorem scaled_subset {m e : ℕ} (hm : m ≠ 0) (he : e ≠ 0) :
    e.divisors.image (m * ·) ⊆ (m * e).divisors := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left m (Nat.mem_divisors.mp hx).1,
    mul_ne_zero hm he⟩

private theorem scaled_sum {m e : ℕ} (hm : m ≠ 0) :
    ∑ x ∈ e.divisors.image (m * ·), x = m * sg e := by
  rw [Finset.sum_image (mul_right_injective₀ hm).injOn, sg, Finset.mul_sum]

private theorem sigma_mul {a b : ℕ} (h : a.Coprime b) : sg (a*b) = sg a * sg b := by
  simpa only [ArithmeticFunction.sigma_one_apply, sg] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private theorem lt_sigma {n : ℕ} (hn : 1 < n) : n<sg n := by
  have h : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h <;> subst i <;> simp [Nat.mem_divisors,show n ≠ 0 by omega]
  have := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) h
  simp [show (1:ℕ) ≠ n by omega] at this
  unfold sg
  omega

/-- A prime divisor which exceeds the multiplier is an extra divisor whose contribution forces
    the new abundancy ratio above the putative quasi-friendly value. -/
theorem small_multiplier {d m p : ℕ} (hd : 0 < d) (hm : 1 < m) (hp : p.Prime)
    (hpd : p ∣ d) (hmp : m < p) : m * (sg d + 1) < sg (m * d) := by
  let A := d.divisors.image (m * ·)
  have hpA : p ∉ A := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hm_dvd : m ∣ p := ⟨i, hi.symm⟩
    rcases (Nat.dvd_prime hp).mp hm_dvd with h | h <;> omega
  have hsub : insert p A ⊆ (m*d).divisors := Finset.insert_subset
    (Nat.mem_divisors.mpr ⟨hpd.trans (Nat.dvd_mul_left d m), by positivity⟩)
    (scaled_subset (by omega) hd.ne')
  have hle := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  rw [Finset.sum_insert hpA, show (∑ i ∈ A, i) = m*sg d from scaled_sum (by omega)] at hle
  change p + m*sg d ≤ sg (m*d) at hle
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Besides all `m`-multiples of divisors of `e`, there are `(m/p)`-multiples of the divisors
    of its prime-to-`p` part. If `m/p>1`, the divisor 1 belongs to neither list. -/
private theorem surplus_lists {p t e b : ℕ} (hp : p.Prime) (ht : 0 < t) (he : 0 < e)
    (hb : b ∣ e) (hc : p.Coprime b) :
    (t*p) * sg e + t * sg b ≤ sg ((t*p)*e) ∧
    (1 < t → (t*p) * sg e + t * sg b < sg ((t*p)*e)) := by
  have hp0 := hp.pos
  let A := e.divisors.image ((t*p) * ·)
  let B := b.divisors.image (t * ·)
  have hdis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hz'
    have hval : p*i=j := Nat.eq_of_mul_eq_mul_left ht (by simpa only [Nat.mul_assoc] using hi.trans hjz.symm)
    have hdiv : p ∣ b := (show p ∣ j from ⟨i, hval.symm⟩).trans (Nat.mem_divisors.mp hj).1
    exact (hp.coprime_iff_not_dvd.mp hc) hdiv
  have hsub : A ∪ B ⊆ ((t*p)*e).divisors := by
    refine Finset.union_subset (scaled_subset (by positivity) he.ne') ?_
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left t (((Nat.mem_divisors.mp hj).1.trans hb).trans (Nat.dvd_mul_left e p))
  have hsum : (∑ x ∈ A ∪ B, x) = (t*p)*sg e+t*sg b := by
    rw [Finset.sum_union hdis, show (∑ i ∈ A, i) = (t*p)*sg e from scaled_sum (by positivity),
      show (∑ i ∈ B, i) = t*sg b from scaled_sum ht.ne']
  refine ⟨hsum ▸ Finset.sum_le_sum_of_subset hsub, fun ht' => ?_⟩
  have hno : 1 ∉ A ∪ B := by
    intro h
    have htd : t ∣ 1 := by
      rcases Finset.mem_union.mp h with ha | hb
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
        exact ⟨p*i, by simpa only [Nat.mul_assoc] using hi.symm⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hb
        exact ⟨i,hi.symm⟩
    have := Nat.dvd_one.mp htd
    omega
  have hmore := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i)
    (Finset.insert_subset (a:=1) (Nat.one_mem_divisors.mpr (by positivity)) hsub)
  rw [Finset.sum_insert hno, hsum] at hmore
  change 1 + _ ≤ sg _ at hmore
  omega

/-- A quasi-friendly divisor with a nontrivial prime-to-`p` factor, where `p` is the smallest
    prime of the multiplier, forces the multiplier to equal the divisor sum of that factor. -/
theorem standard_when_cofactor {m e a b : ℕ} (hm : 1 < m) (he : 0 < e)
    (heb : e=m.minFac^a*b) (hc : m.minFac.Coprime b) (hb : 1 < b)
    (heq : sg (m*e)=m*(sg e+1)) : m=m.minFac ∧ sg b=m.minFac := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨t, ht_eq⟩ := Nat.minFac_dvd m
  change m=p*t at ht_eq
  have hmrep : m=t*p := ht_eq.trans (Nat.mul_comm p t)
  have ht : 0 < t := by by_contra! h; simp [show t=0 by omega] at ht_eq; omega
  have hbe : b ∣ e := heb ▸ Nat.dvd_mul_left b (p^a)
  have hL := surplus_lists hp ht he hbe hc
  rw [← hmrep, heq, Nat.mul_add, Nat.mul_one] at hL
  have hbound : sg b ≤ p := by
    have hmul : t * sg b ≤ t * p := by omega
    exact Nat.le_of_mul_le_mul_left hmul ht
  have hbsm : b < p := lt_of_lt_of_le (lt_sigma hb) hbound
  have hmb : m.Coprime b := Nat.coprime_of_lt_minFac (by omega) hbsm
  have heval : sg e = sg (p^a)*sg b := heb ▸ sigma_mul (hc.pow_left a)
  have hdval : sg (m*e) = sg (m*p^a)*sg b := by
    rw [heb, ← mul_assoc, sigma_mul (hmb.mul_left (hc.pow_left a))]
  have hdvd : sg b ∣ m := by
    apply (Nat.dvd_add_iff_right (show sg b ∣ m * sg e by rw [heval]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mpr
    rw [← Nat.mul_succ, ← heq, hdval]
    exact Nat.dvd_mul_left _ _
  have hbp : sg b=p := le_antisymm hbound (Nat.minFac_le_of_dvd (by have := lt_sigma hb; omega) hdvd)
  have ht1 : t=1 := by
    by_contra hn
    have hstrict := hL.2 (by omega)
    rw [hbp, ← hmrep] at hstrict
    omega
  exact ⟨by simpa [ht1] using hmrep, hbp⟩

end OMA.QuasiFriendly


open OMA.S_oeis_a387405
namespace OMA.QuasiFriendly

/-- Holdener and Holdener, Proposition 22: every new prime in the multiplier exceeds or
    equals the divisor sum of the reduced denominator. The same bound works for arbitrary e. -/
theorem foreign_prime_bound {m e q : ℕ} (hm : 0 < m) (he : 0 < e) (hq : q.Prime)
    (hqm : q ∣ m) (hc : q.Coprime e) (hs : sg (m*e)=m*(sg e+1)) : sg e ≤ q := by
  obtain ⟨r,hr⟩ := hqm
  have hr0 : 0 < r := by by_contra! h; simp [show r=0 by omega] at hr; omega
  have hrq : m = r*q := hr.trans (Nat.mul_comm _ _)
  have hqe : 0 < q*e := Nat.mul_pos hq.pos he
  have hl := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i)
    (scaled_subset (m:=r) (e:=q*e) hr0.ne' hqe.ne')
  rw [scaled_sum hr0.ne'] at hl
  change r*sg (q*e) ≤ sg (r*(q*e)) at hl
  rw [← Nat.mul_assoc, ← hrq, hs, hrq, Nat.mul_assoc] at hl
  have h := Nat.le_of_mul_le_mul_left hl hr0
  have hqsum : sg q = q + 1 := by simp [sg,hq.divisors,Ne.symm hq.ne_one,Nat.add_comm]
  rw [sigma_mul hc, hqsum, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at h
  omega

theorem prime_power_gap {p : ℕ} (hp : p.Prime) (a j : ℕ) :
    sg (p ^ j * p ^ a) < p^j*(sg (p^a)+1) := by
  have hval (n : ℕ) : sg (p^n) = ∑ i ∈ Finset.range (n+1), p^i :=
    (ArithmeticFunction.sigma_one_apply _).symm.trans (ArithmeticFunction.sigma_one_apply_prime_pow hp)
  have step (n : ℕ) : sg (p^(n+1))=p * sg (p^n)+1 := by rw [hval,hval]; exact geom_sum_succ
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show p^(j+1)*p^a=p^(j+a+1) by rw [← pow_add]; congr 1; omega, step,
      pow_add p j a, pow_succ]
    have ht := (Nat.mul_le_mul_left p (show sg (p^j*p^a)+1 ≤ p^j*(sg (p^a)+1) from ih))
    rw [Nat.mul_add,Nat.mul_one] at ht
    have hp2 := hp.two_le
    calc
      p * sg (p^j*p^a)+1 < p * sg (p^j*p^a)+p := by omega
      _ ≤ p*(p^j*(sg (p^a)+1)) := ht
      _ = p^j*p*(sg (p^a)+1) := by ring

end OMA.QuasiFriendly


open OMA.S_oeis_a387405 ArithmeticFunction Finset
open scoped sigma
namespace OMA.QuasiFriendly

private theorem standard_sg_pow {p a : ℕ} (hp : p.Prime) :
    sg (p^(a+1))=p*sg (p^a)+1 := by
  simp only [sg,← sigma_one_apply,sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ']
  simp_rw [pow_succ',← Finset.mul_sum]
  simp

theorem standard_least {d p a b : ℕ} (hp : p.Prime) (hpd : p∣d)
    (hd : 0<d) (he : d=p^a*b) (hc : p.Coprime b) (hs : sg b=p)
    (hsmall : ∀ {m : ℕ}, 1 < m → m < p → m*(sg d+1) < sg (m*d)) :
    (S d).Nonempty ∧ sInf (S d)=lpf d*d := by
  have hb : b≠0 := by rintro rfl; simp [he] at hd
  have hbp : b≤p := by
    rw [← hs]
    exact Finset.single_le_sum (f:=fun i : ℕ => i) (fun i _ => Nat.zero_le i)
      (Nat.mem_divisors.mpr ⟨dvd_rfl,hb⟩)
  have lpf_eq : lpf d=p := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨hqprime,hqd,_⟩ := Nat.mem_primeFactors.mp hq
      rw [he] at hqd
      rcases hqprime.dvd_mul.mp hqd with h|h
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp (hqprime.dvd_of_dvd_pow h))
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) h).trans hbp
    · exact Finset.le_sup (f:=id) (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne'⟩)
  have rel : sg (p*d)=p*(sg d+1) := by
    rw [he,← mul_assoc,← pow_succ',sigma_mul (hc.pow_left _),
      sigma_mul (hc.pow_left _),hs,standard_sg_pow hp]
    ring
  have mem : p*d∈S d := by
    exact ⟨Nat.mul_pos hp.pos hd,dvd_mul_left _ _,by rw [rel]; ring⟩
  refine ⟨⟨_,mem⟩,?_⟩
  rw [lpf_eq]
  apply le_antisymm (Nat.sInf_le mem)
  apply le_csInf ⟨_,mem⟩
  intro x hx
  obtain ⟨hxpos,hdiv,hbalance⟩ := hx
  obtain ⟨m,rfl⟩ := hdiv
  have e : sg (m*d)=m*(sg d+1) := by
    apply Nat.eq_of_mul_eq_mul_right hd
    simpa [mul_comm,mul_assoc,mul_left_comm] using hbalance
  have hm1 : 1 < m := by
    by_contra! hh
    interval_cases m <;> simp_all
  have hpm : p ≤ m := by
    by_contra! hn
    exact (Nat.ne_of_gt (hsmall hm1 hn)) e
  simpa [mul_comm] using Nat.mul_le_mul_right d hpm

end OMA.QuasiFriendly


namespace OMA.R_oeis_a387405_R1
open OMA.S_oeis_a387405 OMA.QuasiFriendly

/-- No odd integer is perfect. Perfect numbers have reduced abundancy denominator one. -/
def H1 : Prop := ∀ d : ℕ, Odd d → sg d ≠ 2*d

/-- The remaining odd prime-power denominators in the quasi-friendly divisor problem.
    The least prime of the multiplier already divides the denominator, its other primes are
    at least the divisor sum of the denominator, and it is not a power of the least prime. -/
def H2 : Prop := ∀ p a m : ℕ, p.Prime → 3 ≤ p → 0 < a → 1 < m → m.minFac = p →
  (∀ j : ℕ, m ≠ p^j) → (∀ q : ℕ, q.Prime → q ∣ m → q ≠ p → sg (p^a) ≤ q) →
  sg (m*p^a) ≠ m*(sg (p^a)+1)

theorem standard_structure (d : ℕ) (hd : 0 < d) (hA : A240923 d=1)
    (h1 : Odd d → sg d ≠ 2*d) (h2 : Odd d → H2) :
    ∃ p a b : ℕ, p.Prime ∧ p∣d ∧ d=p^a*b ∧ p.Coprime b ∧ sg b=p := by
  let m := d.gcd (sg d)
  let e := d/m
  have hme : m*e=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hd
  have he : 0 < e := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hme; omega
  obtain ⟨hu, hc⟩ := A240923_normalized d hd hA
  change sg d=m*(sg e+1) at hu
  change (sg e+1).Coprime e at hc
  have hmd : 1 < m := by
    by_contra! h
    have hm1 : m=1 := by omega
    rw [hm1,one_mul] at hme hu
    rw [hme] at hu
    omega
  have hbal : sg (m*e)=m*(sg e+1) := hme ▸ hu
  by_cases he1 : e=1
  · have hperfect : sg d=2*d := by
      rw [he1,mul_one] at hme
      simpa [he1,sg,Nat.mul_comm,hme] using hu
    by_cases hdE : Even d
    · exact OMA.PerfectNumerator.even_perfect_split d hd hdE hperfect
    · exact (h1 (Nat.not_even_iff_odd.mp hdE) hperfect).elim
  let p := m.minFac
  let a := e.factorization p
  let b := e/p^a
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpa : e=p^a*b := (Nat.ordProj_mul_ordCompl_eq_self e p).symm
  have hpb : p.Coprime b := Nat.coprime_ordCompl hp he.ne'
  have hb : 0 < b := Nat.ordCompl_pos p he.ne'
  by_cases hb1 : b=1
  · have hep : e=p^a := by simpa [hb1] using hpa
    have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hep; contradiction
    have heq : sg (m*p^a)=m*(sg (p^a)+1) := hep ▸ hbal
    have hp3 : 3 ≤ p := by
      by_contra! h
      have hp2 : p=2 := by have := hp.two_le; omega
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      have st : sg (2^(i+1))=2*sg (2^i)+1 := by
        simpa only [ArithmeticFunction.sigma_one_apply, sg] using
          (show ArithmeticFunction.sigma 1 (2^(i+1))=2*ArithmeticFunction.sigma 1 (2^i)+1 by
            rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
              ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]; exact geom_sum_succ)
      rw [hep,hp2,hi,st] at hc
      have heven : 2 ∣ 2*sg (2^i)+1+1 := ⟨sg (2^i)+1,by omega⟩
      have hcommon := Nat.dvd_gcd heven (show 2 ∣ 2^(i+1) by simp [pow_succ])
      rw [hc.gcd_eq_one] at hcommon
      exact (by decide : ¬ 2 ∣ 1) hcommon
    have hm_odd : Odd m := by
      apply Nat.not_even_iff_odd.mp
      intro hev
      have hm2 := (Nat.minFac_eq_two_iff m).mpr hev.two_dvd
      change p=2 at hm2
      omega
    have hd_odd : Odd d := by
      rw [← hme,hep]
      exact hm_odd.mul (hp.odd_of_ne_two (by omega)).pow
    apply False.elim
    refine h2 hd_odd p a m hp hp3 ha hmd rfl ?_ ?_ heq
    · intro j hj
      have hgap := OMA.QuasiFriendly.prime_power_gap hp a j
      rw [hj] at heq
      omega
    · intro q hq hqm hqp
      have hqp' : q.Coprime p := (Nat.coprime_primes hq hp).mpr hqp
      exact foreign_prime_bound hm (pow_pos hp.pos _) hq hqm (hqp'.pow_right a) heq
  · obtain ⟨hmprime,hbprime⟩ := standard_when_cofactor hmd he hpa hpb (by omega) hbal
    change m=p at hmprime
    refine ⟨p,a+1,b,hp,?_,?_,hpb,hbprime⟩
    · exact hme ▸ dvd_mul_of_dvd_left (hmprime ▸ dvd_refl p) e
    · rw [← hme,hmprime,hpa,pow_succ]; ring


private theorem minimum_at (n : ℕ)
    (h1 : Odd (A240991 n) → sg (A240991 n) ≠ 2 * A240991 n)
    (h2 : Odd (A240991 n) → H2) :
    a n = ((lpf (A240991 n) * A240991 n : ℕ) : ℤ) := by
  obtain ⟨hd,hA⟩ := A240991_member n
  obtain ⟨p,a',b,hp,hpd,he,hc,hs⟩ := standard_structure _ hd hA h1 h2
  obtain ⟨hmem,hmin⟩ := standard_least hp hpd hd he hc hs
    (fun hm hmp => small_multiplier hd hm hp hpd hmp)
  unfold a
  rw [if_pos hmem,hmin]

/-- Every even input of A240991 satisfies the asserted minimum unconditionally. -/
theorem even_input (n : ℕ) (heven : Even (A240991 n)) :
    a n = ((lpf (A240991 n) * A240991 n : ℕ) : ℤ) := by
  have hn : ¬ Odd (A240991 n) := Nat.not_odd_iff_even.mpr heven
  exact minimum_at n (fun h => (hn h).elim) (fun h => (hn h).elim)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387405.main := by
  intro h1 h2 n _
  exact minimum_at n (h1 _) (fun _ => h2)

end OMA.R_oeis_a387405_R1
