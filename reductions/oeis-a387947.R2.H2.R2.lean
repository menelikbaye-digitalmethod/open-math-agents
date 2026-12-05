import OMAReductions.R_oeis_a387947_R2
import Mathlib

/-!
For an even modulus twice an odd prime, a collision between distinct odd
primes forces their sum to be the modulus plus two. The fallback split
witness in the parent step therefore cannot replace a Goldbach pair for
these moduli. The other even moduli retain the split-witness question.
-/

namespace OMA.R_oeis_a387947_R2_H2_R2

private theorem twice_dvd_of_even_of_prime_dvd {p m : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hm : Even m) (hd : p ∣ m) : 2 * p ∣ m := by
  obtain ⟨j, hj⟩ := hm
  have hnot : ¬ p ∣ 2 := fun h => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hj' : p ∣ 2 * j := by simpa only [hj, two_mul] using hd
  obtain ⟨k, hk⟩ := (hp.dvd_mul.mp hj').resolve_left hnot
  exact ⟨k, by rw [hj, ← two_mul, hk, mul_assoc]⟩

private theorem center_of_twice_prime_collision {p r s : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hr : r.Prime) (hs : s.Prime)
    (hs2 : 2 < s) (hsr : s < r) (hrp : r ≤ 2 * p)
    (hd : p ∣ (r-s) * (r+s-2)) : r+s = 2*p+2 := by
  have hro := hr.odd_of_ne_two (by omega)
  have hso := hs.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := hro
  obtain ⟨b, hb⟩ := hso
  rcases hp.dvd_mul.mp hd with hg | ht
  · have he : Even (r-s) := ⟨a-b, by omega⟩
    have hbound := Nat.le_of_dvd (show 0 < r-s by omega)
      (twice_dvd_of_even_of_prime_dvd hp hp2 he hg)
    omega
  · have he : Even (r+s-2) := ⟨a+b, by omega⟩
    obtain ⟨k, hk⟩ := twice_dvd_of_even_of_prime_dvd hp hp2 he ht
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      omega
    have hk2 : k < 2 := by
      by_contra! hh
      have hlarge := Nat.mul_le_mul_left (2 * p) hh
      rw [← hk] at hlarge
      omega
    have hk1 : k = 1 := by omega
    simp [hk1] at hk
    omega

/-- A distinct-prime Goldbach representation at twice a prime plus two. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 100 < 2 * p →
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 2 * p + 2

/-- The split witness for even moduli whose half is composite. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → Even n → ¬ (n / 2).Prime →
  (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) →
  ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
    2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

theorem twice_prime_goldbach_necessary (h : OMA.R_oeis_a387947_R2.H2) : H1 := by
  intro p hp hlarge
  by_contra hcenter
  have heven : Even (2 * p) := ⟨p, two_mul p⟩
  obtain ⟨d, e, r, s, _, _, hde, hr, hs, hs2, hsr, hrp, hd, he⟩ :=
    h (2 * p) hlarge heven hcenter
  have hproduct : p ∣ (r-s) * (r+s-2) := by
    exact (dvd_mul_left p 2).trans (hde ▸ Nat.mul_dvd_mul hd he)
  exact hcenter ⟨r, s, hr, hs, hsr,
    center_of_twice_prime_collision hp (by omega) hr hs hs2 hsr hrp hproduct⟩

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2.H2 := by
  intro hprime hother n hn heven hcenter
  by_cases hp : (n / 2).Prime
  · have hn' : 2 * (n / 2) = n := by
      obtain ⟨k, hk⟩ := heven
      omega
    exact (hcenter (by simpa only [hn'] using hprime (n / 2) hp (by omega))).elim
  · exact hother n hn heven hp hcenter

end OMA.R_oeis_a387947_R2_H2_R2
