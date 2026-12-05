import OMAReductions.R_oeis_a074386_R1

/-!
# Equal prime divisor sums of two distinct prime powers

For the three-digit repunit in base q, primality of q forces q ≤ p ^ k + 1,
where 2k is the other exponent. Comparing sums gives equality for k ≥ 2.
Thus p = 2 by parity, and the geometric sum gives p ^ k = 4.
-/

namespace OMA.R_oeis_a074386_R1_H2_R1

open Finset

/-- The larger prime base has a five-digit repunit. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → p < q → 3 ≤ k →
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1).Prime →
    (∑ i ∈ range (k + k + 1), p ^ i) ≠ q ^ 4 + q ^ 3 + q ^ 2 + q + 1

/-- The shorter repunit has at least seven digits. -/
def H2 : Prop :=
  ∀ p q k l : ℕ, p.Prime → q.Prime → p < q → 3 ≤ l → l < k →
    (∑ i ∈ range (l + l + 1), q ^ i).Prime →
    (∑ i ∈ range (k + k + 1), p ^ i) ≠ (∑ i ∈ range (l + l + 1), q ^ i)

theorem repunit_succ (p n : ℕ) : (∑ i ∈ range (n + 1), p ^ i) = p * (∑ i ∈ range n, p ^ i) + 1 := by
  exact geom_sum_succ

theorem repunit_double (p n : ℕ) : (∑ i ∈ range (n + n), p ^ i) = (p ^ n + 1) * (∑ i ∈ range n, p ^ i) := by
  simp only [sum_range_add, pow_add, ← mul_sum]
  ring

theorem two_le_repunit {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) : 2 ≤ (∑ i ∈ range n, p ^ i) := by
  have sub : range 2 ⊆ range n := range_mono hn
  have le := sum_le_sum_of_subset (f := fun i => p ^ i) sub
  change 2 ≤ ∑ i ∈ range n, p ^ i
  norm_num [sum_range_succ] at le
  omega

theorem even_exponent {p v : ℕ} (hp : 2 ≤ p) (hv : 2 ≤ v)
    (hr : (∑ i ∈ range (v + 1), p ^ i).Prime) : Even v := by
  by_contra hn
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hn
  have : v + 1 = (k + 1) + (k + 1) := by omega
  rw [this, repunit_double] at hr
  have hk2 : 2 ≤ k + 1 := by omega
  have hl := two_le_repunit hp hk2
  have hp0 : 0 < p := by omega
  have hpw : 0 < p ^ (k + 1) := pow_pos hp0 _
  rcases Nat.prime_mul_iff.mp hr with ⟨_,h⟩ | ⟨_,h⟩ <;> omega

theorem prime_base_bound {p q k : ℕ} (hp : 2 ≤ p) (hq : q.Prime)
    (hpq : ¬ q ∣ p) (hk : 1 ≤ k)
    (h : (∑ i ∈ range (k + k + 1), p ^ i) = (∑ i ∈ range 3, q ^ i)) :
    q ≤ p ^ k + 1 := by
  have hh : p * (∑ i ∈ range (k + k), p ^ i) = q * (q + 1) := by
    rw [repunit_succ] at h
    norm_num [sum_range_succ] at h ⊢
    nlinarith only [h]
  have hd : q ∣ (∑ i ∈ range (k + k), p ^ i) := by
    apply (hq.dvd_mul.mp _).resolve_left hpq
    rw [hh]
    exact dvd_mul_right _ _
  rw [repunit_double] at hd
  rcases hq.dvd_mul.mp hd with hd | hd
  · exact Nat.le_of_dvd (by positivity) hd
  · have hg := geom_sum_mul_of_one_le (by omega : 1 ≤ p) k
    change (∑ i ∈ range k, p ^ i) * (p - 1) = p ^ k - 1 at hg
    have hl := Nat.mul_le_mul_left (∑ i ∈ range k, p ^ i) (by omega : 1 ≤ p - 1)
    simp only [Nat.mul_one] at hl
    have hr : 0 < (∑ i ∈ range k, p ^ i) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm, repunit_succ]; omega
    have hqle := Nat.le_of_dvd hr hd
    omega

theorem prime_base_eq {p q k : ℕ} (hp : 2 ≤ p) (hq : q.Prime)
    (hpq : ¬ q ∣ p) (hk : 2 ≤ k)
    (h : (∑ i ∈ range (k + k + 1), p ^ i) = (∑ i ∈ range 3, q ^ i)) :
    q = p ^ k + 1 := by
  have upper := prime_base_bound hp hq hpq (by omega) h
  have hr := two_le_repunit hp hk
  have eq : (p ^ k + 1) * (∑ i ∈ range k, p ^ i) + (p ^ k) ^ 2 = q ^ 2 + q + 1 := by
    change (∑ i ∈ range (k + k + 1), p ^ i) = (∑ i ∈ range 3, q ^ i) at h
    rw [sum_range_succ] at h
    change (∑ i ∈ range (k + k), p ^ i) + p ^ (k + k) = (∑ i ∈ range 3, q ^ i) at h
    rw [repunit_double, pow_add] at h
    norm_num [sum_range_succ] at h ⊢
    nlinarith only [h]
  by_contra hn
  have le : q ≤ p ^ k := by omega
  have hs := Nat.pow_le_pow_left le 2
  nlinarith only [hs,le,eq,Nat.mul_le_mul_left (p ^ k + 1) hr]

theorem prime_repunit_length_two {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hs : (∑ i ∈ range 2, p ^ i) = r) : p = 2 ∧ r = 3 := by
  have e : p + 1 = r := by simpa using hs
  by_cases hh : p = 2
  · omega
  · have ho := hp.odd_of_ne_two hh
    have he : Even r := by obtain ⟨k,hk⟩ := ho; exact ⟨k + 1,by omega⟩
    have he2 := hr.eq_two_or_odd
    rcases he2 with h | h
    · have := hp.two_le; omega
    · obtain ⟨i,hi⟩ := he
      omega

/-- Prime bases with an equal prime divisor sum, one exponent two. -/
theorem quadratic_collision {p q v r : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hv : 1 ≤ v) (hr : r.Prime)
    (ha : (∑ i ∈ range (v + 1), p ^ i) = r) (hb : (∑ i ∈ range 3, q ^ i) = r) :
    p = 2 ∧ q = 5 ∧ v = 4 := by
  have h := ha.trans hb.symm
  have hq2 := hq.two_le
  have hp2 := hp.two_le
  have hv2 : 2 ≤ v := by
    by_contra hn
    have hv1 : v = 1 := by omega
    subst v
    obtain ⟨_,rfl⟩ := prime_repunit_length_two hp hr ha
    norm_num [sum_range_succ] at hb
    nlinarith
  obtain ⟨k,hk⟩ := even_exponent hp2 hv2 (ha ▸ hr)
  subst v
  have hkk : 2 ≤ k := by
    by_contra hn
    have he : k = 1 := by omega
    subst k
    norm_num [sum_range_succ] at h
    rcases lt_or_gt_of_ne hne with hh | hh
    · nlinarith only [h,hh,Nat.pow_le_pow_left hh.le 2]
    · nlinarith only [h,hh,Nat.pow_le_pow_left hh.le 2]
  have he := prime_base_eq hp2 hq (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm) hkk h
  have hpEq : p = 2 := by
    by_contra h2
    have ho := (hp.odd_of_ne_two h2).pow (n := k)
    have heven : Even q := by obtain ⟨j,hj⟩ := ho; exact ⟨j + 1,by omega⟩
    obtain ⟨j,hj⟩ := heven
    have hqEq := hq.eq_two_or_odd.resolve_right (by omega)
    have hkpos : 1 ≤ k := by omega
    have boundp := Nat.pow_le_pow_right hp.pos hkpos
    rw [pow_one] at boundp
    omega
  subst p
  have geom : (∑ i ∈ range (k + k + 1), 2 ^ i) + 1 = 2 ^ (k + k + 1) := by
    simpa using geom_sum_mul_add (1:ℕ) (k + k + 1)
  rw [h] at geom
  norm_num [sum_range_succ, pow_add] at geom
  have hA : 2 ^ k = 4 := by
    have hl : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hkk
    by_contra hn
    have hd : 5 ≤ 2 ^ k := by omega
    rw [he] at geom
    nlinarith only [geom,hd,Nat.mul_le_mul_right (2 ^ k) hd]
  have k2 : k = 2 := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) (by simpa using hA)
  subst k
  norm_num at he ⊢
  exact he

theorem order_lengths {p q v w : ℕ} (hpq : p < q) (hv : 1 ≤ v)
    (h : (∑ i ∈ range (v + 1), p ^ i) = (∑ i ∈ range (w + 1), q ^ i)) : w < v := by
  by_contra hn
  have hw : v + 1 ≤ w + 1 := by omega
  have ha : (∑ i ∈ range (v + 1), p ^ i) < (∑ i ∈ range (v + 1), q ^ i) := by
    apply sum_lt_sum (fun i _ => Nat.pow_le_pow_left hpq.le i)
    exact ⟨1,mem_range.mpr (by omega),by simpa using hpq⟩
  have hb : (∑ i ∈ range (v + 1), q ^ i) ≤ (∑ i ∈ range (w + 1), q ^ i) :=
    sum_le_sum_of_subset (range_mono hw)
  omega

theorem ordered (h1 : H1) (h2 : H2) {p q v w r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hr : r.Prime)
    (ha : (∑ i ∈ range (v + 1), p ^ i) = r) (hb : (∑ i ∈ range (w + 1), q ^ i) = r) :
    p ^ v * q ^ w = 400 := by
  have he := ha.trans hb.symm
  have hlt := order_lengths hpq hv he
  have hq2 := hq.two_le
  have hp2 := hp.two_le
  have hw2 : 2 ≤ w := by
    by_contra hh
    have hw1 : w = 1 := by omega
    subst w
    obtain ⟨rfl,_⟩ := prime_repunit_length_two hq hr hb
    omega
  by_cases hwq : w = 2
  · subst w
    obtain ⟨rfl,rfl,rfl⟩ := quadratic_collision hp hq hpq.ne hv hr ha hb
    decide
  obtain ⟨k,rfl⟩ := even_exponent hp2 (by omega : 2 ≤ v) (ha ▸ hr)
  obtain ⟨l,rfl⟩ := even_exponent hq2 hw2 (hb ▸ hr)
  by_cases hl : l = 2
  · subst l
    have hb' : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = r := by
      norm_num [sum_range_succ] at hb
      linarith
    exact (h1 p q k hp hq hpq (by omega) (hb' ▸ hr) (ha.trans hb'.symm)).elim
  · exact (h2 p q k l hp hq hpq (by omega) (by omega) (hb ▸ hr) he).elim

theorem main : H1 → H2 → OMA.R_oeis_a074386_R1.H2 := by
  intro h1 h2 p q v w r hp hq hne hv hw hr ha hb
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at ha
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq] at hb
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ordered h1 h2 hp hq hlt hv hw hr ha hb
  · rw [Nat.mul_comm]
    exact ordered h1 h2 hq hp hlt hw hv hr hb ha

end OMA.R_oeis_a074386_R1_H2_R1
