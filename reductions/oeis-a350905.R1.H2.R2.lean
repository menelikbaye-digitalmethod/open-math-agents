import OMAReductions.R_oeis_a350905_R1
import Mathlib

/-!
# A quadratic nonresidue obstruction for A350905 at k = 3j

Credit: @ECqwq. The conversion from binomial divisibility to a modular product
uses the argument of @ijohanne in the first reduction of this step. The evaluation
of the character of 3 uses quadratic reciprocity, as in @davidiach's Erdős 1052
reduction. For j = 1 modulo 4, the modular product excludes every prime congruent
to 5 modulo 12 from three consecutive integers. This includes the prime factors
of the entire denominator, even those not dividing j.
-/

namespace OMA.R_oeis_a350905_R1_H2_R2

open OMA.R_oeis_a350905_R1

def H1 : Prop := ∀ j : ℕ, 2 ≤ j → j % 4 = 3 → ¬ 3 ∣ j →
    ¬ ((3*j).choose 3 ∣ (3^(3*j)-3).choose 2 ∧ (3*j).choose 3 ∣ (3^(3*j)-2).choose 3)

def H2 : Prop := ∀ j : ℕ, 2 ≤ j → j % 4 = 1 → ¬ 3 ∣ j →
    (∀ p : ℕ, p.Prime → p % 12 = 5 → ¬ p ∣ (3*j)*(3*j-1)*(3*j-2)) →
    ¬ ((3*j).choose 3 ∣ (3^(3*j)-3).choose 2 ∧ (3*j).choose 3 ∣ (3^(3*j)-2).choose 3)

lemma euler_three {p : ℕ} (hp : p.Prime) (hr : p % 12 = 5) :
    (3 : ZMod p) ^ (p/2) = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h4 : p % 4 = 1 := by omega
  have h3 : (p : ℤ) % 3 = 2 := by omega
  have chi : legendreSym p 3 = -1 := by
    have swap := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by decide)
    simp only [Nat.cast_ofNat] at swap
    rw [← swap, legendreSym.mod 3 p]
    simp only [Nat.cast_ofNat, h3]
    rw [legendreSym.at_two (by decide)]
    decide
  have cast := congrArg (fun z : ℤ => (z : ZMod p)) chi
  rw [legendreSym.eq_pow] at cast
  simpa using cast

lemma sieve {p k : ℕ} (hp : p.Prime) (hr : p % 12 = 5) (hk : k % 4 = 3)
    (hd : p ∣ k*(k-1)*(k-2)) : ¬ k.choose 3 ∣ (3^k-3).choose 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  have nz (a : ℕ) (h₁ : 0 < a) (h₂ : a < p) : (a : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.not_le_of_gt h₂) (Nat.le_of_dvd h₁ ((ZMod.natCast_eq_zero_iff a p).mp h))
  have n2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz 2 (by decide) (by omega)
  have n3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast nz 3 (by decide) (by omega)
  have sign : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply n2
    linear_combination -h
  have euler := euler_three hp hr
  let w := (k-1)/2
  have kw : k = 2*w+1 := by dsimp [w]; omega
  have ow : Odd w := ⟨(k-3)/4, by dsimp [w]; omega⟩
  have ok : Odd k := ⟨w, by omega⟩
  have half : p/2 = 2*(p/4) := by omega
  have not3 : (3 : ZMod p)^k ≠ 3 := by
    intro he
    rw [kw, pow_succ] at he
    have eq : (3 : ZMod p)^(2*w) = 1 := by
      apply mul_right_cancel₀ n3
      simpa using he
    apply sign
    calc
      (-1 : ZMod p) = ((3 : ZMod p)^(p/2))^w := by rw [euler, ow.neg_one_pow]
      _ = ((3 : ZMod p)^(2*w))^(p/4) := by
        rw [← pow_mul, ← pow_mul, half, show 2*(p/4)*w = 2*w*(p/4) by ring]
      _ = 1 := by rw [eq, one_pow]
  have not4 : (3 : ZMod p)^k ≠ 4 := by
    intro he
    apply sign
    calc
      (-1 : ZMod p) = ((3 : ZMod p)^(p/2))^k := by rw [euler, ok.neg_one_pow]
      _ = ((3 : ZMod p)^k)^(p/2) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = ((2 : ZMod p)^2)^(p/2) := by rw [he]; norm_num
      _ = (2 : ZMod p)^(p-1) := by rw [← pow_mul, show 2*(p/2) = p-1 by omega]
      _ = 1 := ZMod.pow_card_sub_one_eq_one n2
  intro h
  have hden : p ∣ 6 * k.choose 3 := by rwa [six_mul_choose_three]
  have hnum := hden.trans (Nat.mul_dvd_mul_left 6 h)
  have hbase : 4 ≤ 3^k := calc
    4 ≤ 3^3 := by decide
    _ ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 6 * (3^k-3).choose 2 = 3 * (3^k-3) * (3^k-4) := by
    calc
      _ = 3 * (2 * (3^k-3).choose 2) := by ring
      _ = _ := by rw [two_mul_choose_two, show 3^k-3-1 = 3^k-4 by omega]; ring
  rw [hn] at hnum
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hnum
  push_cast [Nat.cast_sub (by omega : 3 ≤ 3^k), Nat.cast_sub hbase] at zero
  rcases mul_eq_zero.mp zero with left | right
  · exact not3 (sub_eq_zero.mp ((mul_eq_zero.mp left).resolve_left n3))
  · exact not4 (sub_eq_zero.mp right)

theorem main : H1 → H2 → OMA.R_oeis_a350905_R1.H2 := by
  intro three one j hj odd h3 tests
  have cases : j % 4 = 3 ∨ j % 4 = 1 := by obtain ⟨u, hu⟩ := odd; omega
  rcases cases with h | h
  · exact three j hj h h3 tests
  · refine one j hj h h3 ?_ tests
    intro p hp hr hd
    exact sieve hp hr (by omega : (3*j)%4 = 3) hd tests.1

end OMA.R_oeis_a350905_R1_H2_R2
