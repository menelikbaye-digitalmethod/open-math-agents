import OMAReductions.R_oeis_a350905_R1
import Mathlib

/-!
# Prime-power obstructions for the odd multiples of three in A350905

The first binomial divisibility forces 3^k to be a root of
3(X-3)(X-4) modulo every divisor of k or k-2. If j or 3j-2 is a
prime power, Frobenius forces its prime base to divide 3(27-3)(27-4).
The only possible base is 23. Lifting the congruence modulo 23² or 23³
excludes higher powers. The residual tests separate a single multiplicative
congruence from a split of the denominator between consecutive integers.

Source: https://oeis.org/A350905
Credit: @ijohanne
-/

namespace OMA.R_oeis_a350905_R1_H2_R1

open OMA.R_oeis_a350905_R1


private theorem necessary {k m : ℕ} (hk : 3 ≤ k)
    (hm : m ∣ k ∨ m ∣ k - 2)
    (h : k.choose 3 ∣ (3 ^ k - 3).choose 2) :
    (3 : ZMod m) * (3^k - 3) * (3^k - 4) = 0 := by
  have hx : 4 ≤ 3 ^ k := calc
    4 ≤ 3^3 := by decide
    _ ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
  have hden : m ∣ 6 * k.choose 3 := by
    rw [six_mul_choose_three]
    rcases hm with h | h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_right h _
  have hnum := hden.trans (Nat.mul_dvd_mul_left 6 h)
  have hn : 6 * (3 ^ k - 3).choose 2 = 3 * (3^k - 3) * (3^k - 4) := by
    calc
      _ = 3 * (2 * (3^k - 3).choose 2) := by ring
      _ = _ := by rw [two_mul_choose_two]; rw [show 3^k-3-1 = 3^k-4 by omega]; ring
  rw [hn] at hnum
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hnum
  push_cast [Nat.cast_sub (by omega : 3 ≤ 3^k), Nat.cast_sub hx] at hz
  exact hz

private theorem prime_power_frob {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (3 : ZMod p) ^ (p^e) = 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

private theorem only_base {p : ℕ} (hp : p.Prime)
    (h : (3 : ZMod p) * (27-3) * (27-4) = 0) :
    p = 2 ∨ p = 3 ∨ p = 23 := by
  have hd : p ∣ 1656 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at h ⊢; exact h)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, by decide⟩
  have hset : (1656:ℕ).primeFactors = {2,3,23} := by decide +kernel
  simpa [hset] using hmem

private theorem stable_pow {M : Type*} [Monoid M] (x : M) (q b e : ℕ)
    (stable : (x^(q^b))^q = x^(q^b)) (he : b ≤ e) :
    x^(q^e) = x^(q^b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  clear he
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ, pow_succ, pow_mul, ih, stable]

private theorem not_power_left {j : ℕ} (hj : 2 ≤ j) (ho : Odd j) (h3 : ¬ 3 ∣ j)
    (h : (3*j).choose 3 ∣ (3^(3*j)-3).choose 2) : ¬ IsPrimePow j := by
  rintro hpp
  obtain ⟨p,e,hp,he,hpe⟩ := (isPrimePow_nat_iff _).mp hpp
  have hpd : p ∣ j := hpe ▸ dvd_pow_self p (by omega)
  have hfact := necessary (m := p) (by omega : 3 ≤ 3*j) (Or.inl (dvd_mul_of_dvd_right hpd 3)) h
  have hred : (3 : ZMod p) ^ (3*j) = 27 := by
    rw [mul_comm 3 j, ← hpe, pow_mul, prime_power_frob hp]
    norm_num
  rw [hred] at hfact
  rcases only_base hp hfact with rfl | rfl | rfl
  · exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
  · exact h3 hpd
  by_cases he2 : 2 ≤ e
  · have hd : 529 ∣ j := hpe ▸ (pow_dvd_pow 23 he2)
    have hf := necessary (m := 529) (by omega : 3 ≤ 3*j) (Or.inl (dvd_mul_of_dvd_right hd 3)) h
    rw [mul_comm 3 j, ← hpe, pow_mul, stable_pow (3 : ZMod 529) 23 1 e (by decide +kernel) (by omega)] at hf
    exact (by decide +kernel : ¬ ((3 : ZMod 529) * ((3^(23^1))^3 - 3) * ((3^(23^1))^3 - 4) = 0)) hf
  · have he1 : e = 1 := by omega
    have hj23 : j = 23 := by simpa [he1] using hpe.symm
    have hm : 67 ∣ 3*j-2 := by rw [hj23]
    have hf := necessary (k := 3*j) (m := 67) (by omega) (Or.inr hm) h
    rw [hj23] at hf
    exact (by decide +kernel : ¬ ((3 : ZMod 67) * (3^69 - 3) * (3^69 - 4) = 0)) hf

private theorem not_power_right {j : ℕ} (hj : 2 ≤ j) (ho : Odd j) (h3 : ¬ 3 ∣ j)
    (h : (3*j).choose 3 ∣ (3^(3*j)-3).choose 2) : ¬ IsPrimePow (3*j-2) := by
  rintro hpp
  obtain ⟨p,e,hp,he,hpe⟩ := (isPrimePow_nat_iff _).mp hpp
  have hpd : p ∣ 3*j-2 := hpe ▸ dvd_pow_self p (by omega)
  have hk : 3*j = p^e+2 := by omega
  have hfact := necessary (m := p) (by omega : 3 ≤ 3*j) (Or.inr hpd) h
  have hred : (3 : ZMod p) ^ (3*j) = 27 := by
    rw [hk, pow_add, prime_power_frob hp]
    norm_num
  rw [hred] at hfact
  rcases only_base hp hfact with rfl | rfl | rfl
  · obtain ⟨t,ht⟩ := ho; omega
  · omega
  by_cases he3 : 3 ≤ e
  · have hd : 12167 ∣ 3*j-2 := hpe ▸ (pow_dvd_pow 23 he3)
    have hf := necessary (m := 12167) (by omega : 3 ≤ 3*j) (Or.inr hd) h
    rw [hk, pow_add, stable_pow (3 : ZMod 12167) 23 2 e (by decide +kernel) (by omega)] at hf
    exact (by decide +kernel : ¬ ((3 : ZMod 12167) * (3^(23^2)*3^2 - 3) * (3^(23^2)*3^2 - 4) = 0)) hf
  · interval_cases e <;> norm_num at hk <;> omega

/-- The two binomial tests are equivalent to a single product divisibility. -/
theorem tests_iff (j : ℕ) (hj : 2 ≤ j) (h3 : ¬ 3 ∣ j) :
    ((3*j).choose 3 ∣ (3^(3*j)-3).choose 2 ∧
      (3*j).choose 3 ∣ (3^(3*j)-2).choose 3) ↔
    j*(3*j-1)*(3*j-2) ∣ (3^(3*j)-3)*(3^(3*j)-4) := by
  have hx : 4 ≤ 3^(3*j) := calc
    4 ≤ 3^3 := by decide
    _ ≤ 3^(3*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 2 * (3*j).choose 3 = j*(3*j-1)*(3*j-2) := by
    have h := six_mul_choose_three (3*j)
    nlinarith only [h]
  have hp : 2 * (3^(3*j)-3).choose 2 = (3^(3*j)-3)*(3^(3*j)-4) := by
    rw [two_mul_choose_two, show 3^(3*j)-3-1 = 3^(3*j)-4 by omega]
  rw [← hc, ← hp, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  have hcop : ((3*j).choose 3).Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hden
    have hprod := dvd_mul_of_dvd_right hden 2
    rw [hc] at hprod
    rcases Nat.prime_three.dvd_mul.mp hprod with h1 | h2
    · rcases Nat.prime_three.dvd_mul.mp h1 with h1 | h1 <;> omega
    · omega
  have hi := Nat.add_one_mul_choose_eq (3^(3*j)-3) 2
  rw [show 3^(3*j)-3+1 = 3^(3*j)-2 by omega] at hi
  apply hcop.dvd_of_dvd_mul_left
  exact (dvd_mul_of_dvd_right h (3^(3*j)-2)).trans (dvd_of_eq (hi.trans (Nat.mul_comm _ _)))

/-- All prime-power factors go to the same side: an order obstruction modulo
the full denominator. The other side is odd and cannot contain it. -/
def H1 : Prop := ∀ j : ℕ, 2 ≤ j → Odd j → ¬ 3 ∣ j →
    ¬ IsPrimePow j → ¬ IsPrimePow (3*j-2) →
    ¬ j*(3*j-1)*(3*j-2) ∣ 3^(3*j)-3

/-- The prime-power factors split between consecutive integers. Both
coprime parts are nontrivial, leaving a pair of simultaneous congruences. -/
def H2 : Prop := ∀ j u v : ℕ, 2 ≤ j → Odd j → ¬ 3 ∣ j →
    ¬ IsPrimePow j → ¬ IsPrimePow (3*j-2) →
    1 < u → 1 < v → u.Coprime v → u*v = j*(3*j-1)*(3*j-2) →
    ¬ (u ∣ 3^(3*j)-3 ∧ v ∣ 3^(3*j)-4)

theorem main : H1 → H2 → OMA.R_oeis_a350905_R1.H2 := by
  intro same mixed j hj ho h3 tests
  have left := not_power_left hj ho h3 tests.1
  have right := not_power_right hj ho h3 tests.1
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul ((tests_iff j hj h3).mp tests)
  have hx : 4 ≤ 3^(3*j) := calc
    4 ≤ 3^3 := by decide
    _ ≤ 3^(3*j) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcop : u.Coprime v := by
    apply Nat.Coprime.of_dvd hu hv
    rw [show 3^(3*j)-3 = (3^(3*j)-4)+1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have d2 : 2 ∣ j*(3*j-1)*(3*j-2) := by
    obtain ⟨z,hz⟩ := ho
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2 ∣ 3*j-1) _) _
  have nod2 : ¬ 2 ∣ 3^(3*j)-4 := by
    obtain ⟨z,hz⟩ : Odd (3^(3*j) : ℕ) := (show Odd (3:ℕ) by decide).pow
    omega
  have pos : 0 < j*(3*j-1)*(3*j-2) := by
    have : 0 < 3*j-1 := by omega
    have : 0 < 3*j-2 := by omega
    positivity
  rw [huv] at d2 pos
  have upl : 0 < u := Nat.pos_of_mul_pos_right pos
  have vpl : 0 < v := Nat.pos_of_mul_pos_left pos
  by_cases eu : u = 1
  · subst u; rw [one_mul] at d2; exact nod2 (d2.trans hv)
  by_cases ev : v = 1
  · subst v; rw [mul_one] at huv; exact same j hj ho h3 left right (huv ▸ hu)
  exact mixed j u v hj ho h3 left right (by omega) (by omega) hcop huv.symm ⟨hu,hv⟩

end OMA.R_oeis_a350905_R1_H2_R1
