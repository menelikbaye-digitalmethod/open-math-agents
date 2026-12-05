import OMAReductions.R_oeis_a237588_R1_H2_R1

/-!
# Eliminate the power of two from the even almost-perfect test

Write s(u) for the sum of the proper divisors. For odd u the deficiency D
at 2^k u satisfies σ(2^k u) + D = 2(2^k u) iff
(2^(k+1)-1)s(u) + D = u. The theorem below allows any natural D, including
zero (perfect numbers). For D=1 and u>1, first test exact divisibility,
then compute the unique quotient. It must lie below every divisor of u
greater than one. The remaining tests concern quotient 3 or a quotient at
least 7 whose successor is a power of two. Both are tests on u alone.

The underlying identity and uniqueness for almost-perfect numbers occur in
Antalan and Dris, https://arxiv.org/abs/1602.04248. No nonexistence of
nontrivial even almost-perfect numbers is assumed here.
-/

namespace OMA.R_oeis_a237588_R1_H2_R1_H2_R1
open ArithmeticFunction

/-- The one-doubling case: the odd part would satisfy a linear aliquot equation. -/
def H1 : Prop :=
  ∀ u : ℕ, Odd u → 1 < u → (¬ ∃ p j : ℕ, p.Prime ∧ u = p^j) →
    3 < u.minFac → 3 * (∑ d ∈ u.properDivisors, d) + 1 ≠ u

/-- For two or more doublings the successor of the exact aliquot quotient
must fail the binary power test. No search over exponents occurs here. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → 1 < u → (¬ ∃ p j : ℕ, p.Prime ∧ u = p^j) →
    let s := ∑ d ∈ u.properDivisors, d
    let q := (u-1)/s
    s ∣ u-1 → 7 ≤ q → q < u.minFac → 2 ^ Nat.log 2 (q+1) ≠ q+1

theorem deficiency_iff (k u D : ℕ) (hu : Odd u) :
    sigma 1 (2^k*u) + D = 2*(2^k*u) ↔
      (2^(k+1)-1)*(∑ d ∈ u.properDivisors, d) + D = u := by
  have h := OMA.R_oeis_a237588_R1.sigma_two_pow k
  rw [isMultiplicative_sigma.map_mul_of_coprime (hu.coprime_two_left.pow_left k)]
  have hs : sigma 1 u = (∑ d ∈ u.properDivisors, d) + u := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rw [hs, pow_succ]
  have he : 2^k*2-1 = sigma 1 (2^k) := by omega
  rw [he, Nat.mul_add]
  have hc := congrArg (· * u) h
  simp only [Nat.add_mul, one_mul] at hc
  constructor <;> intro h' <;> nlinarith only [hc, h']

/-- Recover an even representative from its odd part and a prescribed
nonnegative deficiency. The divisibility guard prevents floor division from
manufacturing a witness. The lower bound excludes exponent zero. -/
theorem recover_even {u D : ℕ} (hu : Odd u) (hu2 : 1 < u) (hD : D ≤ u) :
    (∃ k : ℕ, 0 < k ∧ sigma 1 (2^k*u) + D = 2*(2^k*u)) ↔
      let s := ∑ i ∈ u.properDivisors, i
      let t := (u-D)/s + 1
      s ∣ u-D ∧ 4 ≤ t ∧ 2 ^ Nat.log 2 t = t := by
  let s := ∑ i ∈ u.properDivisors, i
  let q := (u-D)/s
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_one
    (Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hu2))
  change _ ↔ s ∣ u-D ∧ 4 ≤ q+1 ∧ 2 ^ Nat.log 2 (q+1) = q+1
  constructor
  · rintro ⟨k,hk,he⟩
    have hh := (deficiency_iff k u D hu).mp he
    change (2^(k+1)-1)*s+D=u at hh
    have hx : u-D=(2^(k+1)-1)*s := by omega
    have hq : q+1=2^(k+1) := by
      dsimp [q]; rw [hx, Nat.mul_div_cancel _ hs]
      have := Nat.two_pow_pos (k+1); omega
    refine ⟨⟨_, by simpa [Nat.mul_comm] using hx⟩, ?_, ?_⟩
    · rw [hq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+1)
    · rw [hq, Nat.log_pow (by decide)]
  · rintro ⟨hd,h4,hlog⟩
    let L := Nat.log 2 (q+1)
    have hL : 2 ≤ L := by
      by_contra! h
      change 2^L = q+1 at hlog
      interval_cases L <;> omega
    refine ⟨L-1, by omega, (deficiency_iff _ _ _ hu).mpr ?_⟩
    change (2^(L-1+1)-1)*s+D=u
    rw [show L-1+1=L by omega, show 2^L=q+1 from hlog]
    have hx : q*s=u-D := Nat.div_mul_cancel hd
    simpa only [Nat.add_sub_cancel, hx, Nat.sub_add_cancel hD]

/-- One complementary divisor bounds the entire quotient. -/
theorem quotient_lt_divisor {u q d : ℕ} (hd : 1 < d) (hdvd : d ∣ u)
    (hu : 0 < u) (he : q * (∑ i ∈ u.properDivisors, i) + 1 = u) : q < d := by
  obtain ⟨v, hv⟩ := hdvd
  have hvpos : 0 < v := by by_contra! hz; simp_all
  have hvlt : v < u := by nlinarith
  have hm : v ∈ u.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨d, by simpa [Nat.mul_comm] using hv⟩, hvlt⟩
  have hle : v ≤ ∑ i ∈ u.properDivisors, i :=
    Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hm
  by_contra! hbad
  have hl := Nat.mul_le_mul hbad hle
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H2_R1.H2 := by
  intro hsmall hlarge n hEven hn hpow hsingle hz
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hupos : 0 < u := by rcases hu with ⟨t,ht⟩; omega
  have hu2 : 1 < u := by
    by_contra! h
    exact hpow k (by rw [show u = 1 by omega, mul_one])
  have hnop : ¬ ∃ p j : ℕ, p.Prime ∧ u = p^j := by
    rintro ⟨p,j,hp,h⟩
    exact hsingle ⟨k,p,j,hp,by rw [h]⟩
  have hk : k ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hu) (by simpa using hEven)
  have hz' : sigma 1 (2^k*u) + 1 = 2*(2^k*u) := by
    unfold OMA.S_oeis_a237588.a at hz
    omega
  have he := (deficiency_iff k u 1 hu).mp hz'
  let s := ∑ i ∈ u.properDivisors, i
  let q := 2^(k+1)-1
  change q*s+1=u at he
  have hb := quotient_lt_divisor (Nat.minFac_prime (by omega : u ≠ 1)).one_lt
    (Nat.minFac_dvd u) hupos he
  by_cases h : k = 1
  · subst k; exact hsmall u hu hu2 hnop hb he
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_one
    (Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hu2))
  have heq : u-1=q*s := by omega
  have hd : s ∣ u-1 := ⟨q, by simpa [Nat.mul_comm] using heq⟩
  have hq : (u-1)/s=q := by rw [heq, Nat.mul_div_cancel _ hs]
  have h7 : 7 ≤ q := by
    have hl : 2^3 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [q]; omega
  have ht := hlarge u hu hu2 hnop hd
  change 7 ≤ (u-1)/s → (u-1)/s < u.minFac →
    2 ^ Nat.log 2 ((u-1)/s+1) ≠ (u-1)/s+1 at ht
  rw [hq] at ht
  apply ht h7 hb
  have hplus : q+1=2^(k+1) := by
    dsimp [q]; have := Nat.two_pow_pos (k+1); omega
  rw [hplus, Nat.log_pow (by decide)]

end OMA.R_oeis_a237588_R1_H2_R1_H2_R1
