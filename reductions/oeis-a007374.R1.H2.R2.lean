import OMAReductions.R_oeis_a007374_R1
import Mathlib

/-!
A unique totient preimage in this branch must absorb more prime squares.
When 3 occurs exactly twice, replacing 36 by 13 or 36·301 by 3613
preserves the totient if the new prime is absent. When 27 divides the input,
the replacements are 18 by 19 and 126 by 127. If one of the new primes
occurs exactly once, the reverse switch replaces it by its predecessor.
-/

namespace OMA.R_oeis_a007374_R1_H2_R2

private theorem phi_mul_dvd {b t : ℕ} (hb : 0 < b) (h : b ∣ t) :
    (b*t).totient = b*t.totient := by
  have he := Nat.totient_gcd_mul_totient_mul b t
  rw [Nat.gcd_eq_left h] at he
  have ht := Nat.totient_pos.mpr hb
  exact Nat.eq_of_mul_eq_mul_left ht (he.trans (by ring))

private theorem switch_square {x a p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (ha : a ∣ x) (hne : a ≠ p)
    (hf : ∀ t, x = a*t → (a*t).totient = (p-1)*t.totient)
    (hr : ∀ t, x = p*t → p-1 ∣ t)
    (hu : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : p^2 ∣ x := by
  by_contra hsq
  have hpos := hp.two_le
  by_cases hpx : p ∣ x
  · obtain ⟨t, he⟩ := hpx
    have ht : 0 < t := by
      by_contra! hz
      rw [show t = 0 by omega, Nat.mul_zero] at he
      omega
    have hpt : ¬ p ∣ t := by
      intro hd
      exact hsq (he ▸ (by simpa [pow_two] using Nat.mul_dvd_mul_left p hd))
    have hphi : ((p-1)*t).totient = x.totient := by
      rw [phi_mul_dvd (by omega) (hr t he), he, Nat.totient_mul_of_prime_of_not_dvd hp hpt]
    have hh := (hu _ (Nat.mul_pos (by omega) ht) hphi).trans he
    have := Nat.eq_of_mul_eq_mul_right ht hh
    omega
  · obtain ⟨t, he⟩ := ha
    have ht : 0 < t := by
      by_contra! hz
      rw [show t = 0 by omega, Nat.mul_zero] at he
      omega
    have hpt : ¬ p ∣ t := fun hd => hpx (he ▸ dvd_mul_of_dvd_right hd a)
    have hphi : (p*t).totient = x.totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpt, he, hf t he]
    exact hne (Nat.eq_of_mul_eq_mul_right ht ((hu _ (Nat.mul_pos hp.pos ht) hphi).trans he)).symm

private theorem phi36 {z : ℕ} (h2 : ¬ 2 ∣ z) (h3 : ¬ 3 ∣ z) :
    (36*z).totient = 12*z.totient := by
  have h : Nat.Coprime 36 z := by
    rw [show 36 = 2^2*3^2 by decide, Nat.coprime_mul_iff_left]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 2,
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2⟩
  rw [Nat.totient_mul h, show Nat.totient 36 = 12 by decide]

private theorem phi_triple {b t : ℕ} (hb : 0 < b) (h3 : 3 ∣ b) (hd : b ∣ t) :
    (3*(b*t)).totient = 3*b*t.totient := by
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_of_dvd_left h3 t),
    phi_mul_dvd hb hd, mul_assoc]

private theorem quotient_dvd {a b c x t : ℕ} (ha : 0 < a) (hc : c ∣ x)
    (hh : a*b ∣ c) (he : x = a*t) : b ∣ t := by
  exact (Nat.mul_dvd_mul_iff_left ha).mp (he ▸ hh.trans hc)

private theorem odd_and_three_free {x z : ℕ} (he : x = 36*z)
    (h8 : ¬ 8 ∣ x) (h27 : ¬ 27 ∣ x) : ¬ 2 ∣ z ∧ ¬ 3 ∣ z := by
  constructor
  · rintro ⟨u, rfl⟩
    exact h8 ⟨9*u, by rw [he]; ring⟩
  · rintro ⟨u, rfl⟩
    exact h27 ⟨4*u, by rw [he]; ring⟩

def H1 : Prop := ∀ x : ℕ, 0 < x → 1806^2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x →
    13^2 ∣ x → 3613^2 ∣ x → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop := ∀ x : ℕ, 0 < x → 1806^2 ∣ x → ¬ 8 ∣ x → 27 ∣ x →
    19^2 ∣ x → 127^2 ∣ x → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a007374_R1.H2 := by
  intro low high x hx hbase h8
  by_contra! hu
  have unique : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hf
    by_contra hne
    exact hu y hy hne hf
  by_cases h27 : 27 ∣ x
  · have s19 : 19^2 ∣ x := by
      apply switch_square (a := 18) hx (by decide) ((by decide : 18 ∣ 1806^2).trans hbase) (by decide) _ _ unique
      · intro t he
        have hd : 6 ∣ t := quotient_dvd (by decide) (Nat.lcm_dvd hbase h27) (by decide) he
        simpa [← mul_assoc] using phi_triple (by decide : 0 < 6) (by decide) hd
      · intro t he
        exact (show Nat.Coprime (19-1) 19 by decide).dvd_of_dvd_mul_left
          (he ▸ (show 19-1 ∣ 1806^2 by decide).trans hbase)
    have s127 : 127^2 ∣ x := by
      apply switch_square (a := 126) hx (by decide) ((by decide : 126 ∣ 1806^2).trans hbase) (by decide) _ _ unique
      · intro t he
        have hd : 42 ∣ t := quotient_dvd (by decide) (Nat.lcm_dvd hbase h27) (by decide) he
        simpa [← mul_assoc] using phi_triple (by decide : 0 < 42) (by decide) hd
      · intro t he
        exact (show Nat.Coprime (127-1) 127 by decide).dvd_of_dvd_mul_left
          (he ▸ (show 127-1 ∣ 1806^2 by decide).trans hbase)
    exact (high x hx hbase h8 h27 s19 s127).elim (fun y ⟨hy, hn, he⟩ => hn (unique y hy he))
  · have s13 : 13^2 ∣ x := by
      apply switch_square (a := 36) hx (by decide) ((by decide : 36 ∣ 1806^2).trans hbase) (by decide) _ _ unique
      · intro t he
        exact phi36 (odd_and_three_free he h8 h27).1 (odd_and_three_free he h8 h27).2
      · intro t he
        exact (show Nat.Coprime (13-1) 13 by decide).dvd_of_dvd_mul_left
          (he ▸ (show 13-1 ∣ 1806^2 by decide).trans hbase)
    have s3613 : 3613^2 ∣ x := by
      apply switch_square (a := 10836) hx (by norm_num1) ((by decide : 10836 ∣ 1806^2).trans hbase) (by decide) _ _ unique
      · intro t he
        have he' : x = 36*(301*t) := he.trans (by ring)
        obtain ⟨h2,h3⟩ := odd_and_three_free he' h8 h27
        have hd : 301 ∣ t := quotient_dvd (by decide) hbase (by decide) he
        rw [show 10836*t = 36*(301*t) by ring, phi36 h2 h3, phi_mul_dvd (by decide) hd]
        ring
      · intro t he
        exact (show Nat.Coprime (3613-1) 3613 by decide).dvd_of_dvd_mul_left
          (he ▸ (show 3613-1 ∣ 1806^2 by decide).trans hbase)
    exact (low x hx hbase h8 h27 s13 s3613).elim (fun y ⟨hy, hn, he⟩ => hn (unique y hy he))

end OMA.R_oeis_a007374_R1_H2_R2
