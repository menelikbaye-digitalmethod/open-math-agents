import OMAReductions.R_OeisA2326_conjecture2_R1

-- Reduction OeisA2326.conjecture2.R1.H2.R2 of step OeisA2326.conjecture2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA2326_conjecture2_R1_H2_R2

/-- The minus factor for the primes where 2 is a quadratic residue. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ 2 ^ (p / 2) - 1 → ¬ p ^ 3 ∣ 2 ^ (p / 2) - 1

/-- The plus factor for the primes where 2 is a quadratic nonresidue. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) →
    p ^ 2 ∣ 2 ^ (p / 2) + 1 → ¬ p ^ 3 ∣ 2 ^ (p / 2) + 1

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1.H2 := by
  intro h1 h2 p hp hSquare hCube
  by_cases hp2 : p = 2
  · subst p
    norm_num at hSquare
  · have : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr hp2
    have hexp : (p / 2) * 2 = p - 1 := by omega
    have hfactor :
        2 ^ (p - 1) - 1 = (2 ^ (p / 2) + 1) * (2 ^ (p / 2) - 1) := by
      calc
        _ = (2 ^ (p / 2)) ^ 2 - 1 ^ 2 := by rw [← pow_mul, hexp]
        _ = _ := Nat.sq_sub_sq _ _
    rw [hfactor] at hSquare hCube
    have hgap : (2 ^ (p / 2) + 1) - (2 ^ (p / 2) - 1) = 2 := by
      have hpositive : 1 ≤ 2 ^ (p / 2) := Nat.one_le_two_pow
      omega
    have hdisjoint (hplus : p ∣ 2 ^ (p / 2) + 1) (hminus : p ∣ 2 ^ (p / 2) - 1) :
        False := by
      have hd := Nat.dvd_sub hplus hminus
      rw [hgap] at hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    have heuler := (legendreSym.eq_pow p 2).symm
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight, hodd] at heuler
    by_cases hres : p % 8 = 1 ∨ p % 8 = 7
    · have hsign : (2 : ZMod p) ^ (p / 2) = 1 := by simpa [hres] using heuler
      have hminus := (OMA.R_OeisA2326_conjecture2_R1.two_pow_eq_one_iff p (p / 2)).mp hsign
      have hplus : ¬ p ∣ 2 ^ (p / 2) + 1 := fun h => hdisjoint h hminus
      exact h1 p hp hres (hp.prime.pow_dvd_of_dvd_mul_left 2 hplus hSquare)
        (hp.prime.pow_dvd_of_dvd_mul_left 3 hplus hCube)
    · have hsign : (2 : ZMod p) ^ (p / 2) = -1 := by simpa [hres] using heuler
      have hplus : p ∣ 2 ^ (p / 2) + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [hsign, neg_add_cancel]
      have hminus : ¬ p ∣ 2 ^ (p / 2) - 1 := fun h => hdisjoint hplus h
      have hnonres : p % 8 = 3 ∨ p % 8 = 5 := by omega
      exact h2 p hp hnonres (hp.prime.pow_dvd_of_dvd_mul_right 2 hminus hSquare)
        (hp.prime.pow_dvd_of_dvd_mul_right 3 hminus hCube)

end OMA.R_OeisA2326_conjecture2_R1_H2_R2
