import OMAReductions.R_mo_490792_R1
import Mathlib.Algebra.Ring.GeomSum

/-!
For F(n) = n^6 + 6^n in the n = 7 mod 42 branch, the elementary
modulo-five observation in the linked Math StackExchange discussion
(question 5052321, comment by Bill Dubuque) disposes of n = ±2 mod 5.
There is also a proper algebraic factor whenever n = b^p and p is a
prime divisor of b: write F(n) as the sum of two odd p-th powers.
This second exclusion is relevant after the sieve, for example for
n = (49 + 210t)^7. The residual steps distinguish ordinary bases from
perfect powers whose prime exponent is coprime to the base.

Credit: @YouXiangyu
-/
namespace OMA.R_mo_490792_R1_H1_R1

/-- Residual indices that are not perfect powers. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 42 = 7 → (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) →
    (∀ b p : ℕ, p.Prime → n ≠ b^p) → ¬ (n^6 + 6^n).Prime

/-- Residual prime-power exponents coprime to the integer base. -/
def H2 : Prop :=
  ∀ b p : ℕ, 1 < b → p.Prime → p.Coprime b → b^p % 42 = 7 →
    (b^p % 5 = 0 ∨ b^p % 5 = 1 ∨ b^p % 5 = 4) →
    ¬ ((b^6)^p + 6^(b^p)).Prime

private lemma factor_five (n : ℕ) (hn : n % 42 = 7)
    (hr : n % 5 = 2 ∨ n % 5 = 3) : ¬ (n^6 + 6^n).Prime := by
  have he : 6^n % 5 = 1 := by
    rw [Nat.pow_mod]; simp
  have hs : n^6 % 5 = 4 := by
    rw [Nat.pow_mod]
    rcases hr with h | h <;> rw [h]
  have hn' : 7 ≤ n := by omega
  have hlarge : 7^6 ≤ n^6 := Nat.pow_le_pow_left hn' 6
  have hbound : 5 < n^6 + 6^n :=
    lt_of_lt_of_le (show 5 < 7^6 by decide) (hlarge.trans (Nat.le_add_right _ _))
  apply Nat.not_prime_of_dvd_of_lt (m := 5) _ (by decide) hbound
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,hs,he]

private lemma algebraic_factor (b p : ℕ) (hb : 1 < b) (hp : p.Prime)
    (hn : b^p % 42 = 7) (hpb : p ∣ b) : ¬ ((b^p)^6 + 6^(b^p)).Prime := by
  have hpn : p ∣ b^p := dvd_pow hpb hp.ne_zero
  have hodd : Odd p := hp.odd_of_ne_two (by rintro rfl; omega)
  obtain ⟨e, he⟩ := hpn
  have hepos : 0 < e := by
    have hpos := pow_pos (by omega : 0 < b) p
    by_contra! h
    have : e = 0 := by omega
    simp [this] at he
    omega
  have ha : 1 < b^6 := Nat.one_lt_pow (by decide) hb
  have hc : 1 < 6^e := Nat.one_lt_pow hepos.ne' (by decide)
  have hltA : b^6 < (b^6)^p := by
    simpa using (Nat.pow_lt_pow_right ha hp.one_lt)
  have hltC : 6^e < (6^e)^p := by
    simpa using (Nat.pow_lt_pow_right hc hp.one_lt)
  have hsum : (b^p)^6 + 6^(b^p) = (b^6)^p + (6^e)^p := by
    calc
      (b^p)^6 + 6^(b^p) = (b^6)^p + 6^(b^p) := by rw [←pow_mul, Nat.mul_comm p 6,pow_mul]
      _ = (b^6)^p + (6^e)^p := by rw [he,Nat.mul_comm p e,pow_mul]
  rw [hsum]
  exact Nat.not_prime_of_dvd_of_lt (hodd.nat_add_dvd_pow_add_pow (b^6) (6^e))
    (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_mo_490792_R1.H1 := by
  intro primitive powers n hn
  by_cases hs : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4
  · by_cases hpow : ∃ b p : ℕ, p.Prime ∧ n = b^p
    · obtain ⟨b,p,hp,rfl⟩ := hpow
      have hb : 1 < b := by
        by_contra! h
        have hb0 : b = 0 ∨ b = 1 := by omega
        rcases hb0 with rfl | rfl <;> simp [hp.ne_zero] at hn
      by_cases hd : p ∣ b
      · exact algebraic_factor b p hb hp hn hd
      · have h := powers b p hb hp (hp.coprime_iff_not_dvd.mpr hd) hn hs
        rwa [← pow_mul,Nat.mul_comm 6 p,pow_mul] at h
    · exact primitive n hn hs (fun b p hp he => hpow ⟨b,p,hp,he⟩)
  · exact factor_five n hn (by omega)

end OMA.R_mo_490792_R1_H1_R1
