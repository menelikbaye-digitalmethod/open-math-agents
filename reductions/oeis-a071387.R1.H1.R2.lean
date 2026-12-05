import OMAReductions.R_oeis_a071387_R1
import Mathlib

/-!
A reduction of the valuation-two branch of Carmichael's totient conjecture.
The exchanges below specialize the method of Carmichael and Klee, as described
in Kevin Ford, The distribution of totients, Lemma 7.2. A unique preimage
forces the squares of 7 and 43. The exponent of 3 then forces a different
additional prime square in each of the two remaining cases.
-/

namespace OMA.R_oeis_a071387_R1_H1_R2

def H1 : Prop := ∀ x : ℕ, 0 < x → 252 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x →
    7 ^ 2 ∣ x → 43 ^ 2 ∣ x → 13 ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop := ∀ x : ℕ, 0 < x → 252 ∣ x → ¬ 8 ∣ x → 27 ∣ x →
    7 ^ 2 ∣ x → 43 ^ 2 ∣ x → 19 ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

lemma scale_of_dvd {a m : ℕ} (ha : 0 < a) (h : a ∣ m) :
    (a * m).totient = a * m.totient := by
  have e := Nat.totient_gcd_mul_totient_mul a m
  rw [Nat.gcd_eq_left h] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr ha)
  calc
    _ = a.totient * m.totient * a := e
    _ = _ := by ring

/-- If replacing a factor by a new prime preserves the totient, the prime
must already divide any unique preimage. -/
lemma force_prime {x a p : ℕ} (hx : 0 < x) (hp : p.Prime) (hne : p ≠ a)
    (unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (ha : a ∣ x)
    (scale : ∀ m, x = a * m → x.totient = (p - 1) * m.totient) : p ∣ x := by
  obtain ⟨m, hm⟩ := ha
  by_contra missing
  have hmpos : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at hm; omega
  have hpm : ¬ p ∣ m := by
    intro h
    apply missing
    rw [hm]
    exact dvd_mul_of_dvd_right h a
  have e := unique (p * m) (Nat.mul_pos hp.pos hmpos)
    ((Nat.totient_mul_of_prime_of_not_dvd hp hpm).trans (scale m hm).symm)
  rw [hm] at e
  exact hne (Nat.eq_of_mul_eq_mul_right hmpos e)

/-- A single occurrence of p can be replaced by p - 1 when that predecessor
divides the cofactor. -/
lemma force_square {x p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x)
    (occurs : p ∣ x) (pred : p - 1 ∣ x) (cop : (p - 1).Coprime p) : p ^ 2 ∣ x := by
  obtain ⟨m, hm⟩ := occurs
  by_cases hpm : p ∣ m
  · obtain ⟨s, hs⟩ := hpm
    exact ⟨s, by rw [hm, hs]; ring⟩
  have hmpos : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at hm; omega
  have hp2 := hp.two_le
  have hp1 : 0 < p - 1 := by omega
  have equal : ((p - 1) * m).totient = x.totient := by
    rw [scale_of_dvd hp1 (cop.dvd_of_dvd_mul_left (hm ▸ pred)), hm, Nat.totient_mul_of_prime_of_not_dvd hp hpm]
  have e := unique _ (Nat.mul_pos hp1 hmpos) equal
  rw [hm] at e
  have := Nat.eq_of_mul_eq_mul_right hmpos e
  omega

lemma common_squares {x : ℕ} (hx : 0 < x) (hd : 252 ∣ x)
    (unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 7 ^ 2 ∣ x ∧ 43 ^ 2 ∣ x := by
  have s7 : 7 ^ 2 ∣ x :=
    force_square hx (by decide) unique ((by decide : 7 ∣ 252).trans hd)
      ((by decide : 6 ∣ 252).trans hd) (by decide)
  have factor : Nat.lcm 252 49 = 1764 := by decide
  have h42sq := Nat.lcm_dvd hd s7
  change Nat.lcm 252 49 ∣ x at h42sq
  rw [factor] at h42sq
  have h43 : 43 ∣ x := by
    apply force_prime (a := 42) hx (by decide) (by decide) unique ((by decide : 42 ∣ 252).trans hd)
    intro m hm
    have hdvd : 42 * 42 ∣ 42 * m := hm ▸ h42sq
    rw [hm]
    exact scale_of_dvd (by decide) (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 42) hdvd)
  have s43 : 43 ^ 2 ∣ x :=
    force_square hx (by decide) unique h43 ((by decide : 42 ∣ 252).trans hd) (by decide)
  exact ⟨s7, s43⟩

lemma high_square {x : ℕ} (hx : 0 < x) (hd : 252 ∣ x)
    (unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) (h27 : 27 ∣ x) : 19 ^ 2 ∣ x := by
  have h108 : 108 ∣ x := dvd_trans (by decide : 108 ∣ Nat.lcm 252 27) (Nat.lcm_dvd hd h27)
  have h19 : 19 ∣ x := by
    apply force_prime (a := 18) hx (by decide) (by decide) unique ((by decide : 18 ∣ 252).trans hd)
    intro m hm
    have hdvd : 18 * 6 ∣ 18 * m := hm ▸ h108
    have h6 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 18) hdvd
    rw [hm, show 18 * m = 3 * (6 * m) by ring,
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3)
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) m),
      scale_of_dvd (by decide : 0 < 6) h6]
    omega
  have s19 : 19 ^ 2 ∣ x :=
    force_square hx (by decide) unique h19 ((by decide : 18 ∣ 252).trans hd) (by decide)
  exact s19

lemma low_square {x : ℕ} (hx : 0 < x) (hd : 252 ∣ x)
    (unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) (h27 : ¬ 27 ∣ x) : 13 ^ 2 ∣ x := by
  have h13 : 13 ∣ x := by
    apply force_prime (a := 18) hx (by decide) (by decide) unique ((by decide : 18 ∣ 252).trans hd)
    intro m hm
    have hdvd : 18 * 2 ∣ 18 * m := hm ▸ (by decide : 36 ∣ 252).trans hd
    have h2 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 18) hdvd
    have hc : Nat.Coprime 9 (2 * m) := by
      have h3 : ¬ 3 ∣ 2 * m := by
        rintro ⟨k, hk⟩
        apply h27
        exact ⟨k, by rw [hm]; omega⟩
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
    rw [hm, show 18 * m = 9 * (2 * m) by ring, Nat.totient_mul hc,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2]
    rw [show Nat.totient 9 = 6 by decide]
    omega
  have s13 : 13 ^ 2 ∣ x :=
    force_square hx (by decide) unique h13 ((by decide : 12 ∣ 252).trans hd) (by decide)
  exact s13

theorem main : H1 → H2 → OMA.R_oeis_a071387_R1.H1 := by
  intro low high x hx hd h8
  by_contra missing
  have unique (y : ℕ) (hy : 0 < y) (same : y.totient = x.totient) : y = x := by
    by_contra ne
    exact missing ⟨y, hy, ne, same⟩
  obtain ⟨s7, s43⟩ := common_squares hx hd unique
  by_cases h27 : 27 ∣ x
  · exact missing (high x hx hd h8 h27 s7 s43 (high_square hx hd unique h27))
  · exact missing (low x hx hd h8 h27 s7 s43 (low_square hx hd unique h27))

end OMA.R_oeis_a071387_R1_H1_R2
