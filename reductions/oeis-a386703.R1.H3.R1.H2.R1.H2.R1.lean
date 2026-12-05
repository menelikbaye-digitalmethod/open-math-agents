import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R1

-- Reduction oeis-a386703.R1.H3.R1.H2.R1.H2.R1 of step oeis-a386703.R1.H3.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a386703

/-- When the odd part of the modulus is squarefree, a prime residue
 detects failure after the full power of two has been checked. -/
def H1 : Prop :=
  ∀ n : ℕ, 4096 < n → 8 ∣ q n → (p n).Coprime (q n) →
    p n ≡ 1 [MOD 2 ^ (q n).factorization 2] →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ¬ ℓ ^ 2 ∣ q n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ∣ q n ∧ ¬ (p n ≡ 1 [MOD ℓ])

/-- If the congruences at the odd prime divisors hold and the odd part
 has a repeated factor, some prime congruence fails to lift. -/
def H2 : Prop :=
  ∀ n : ℕ, 4096 < n → 8 ∣ q n → (p n).Coprime (q n) →
    p n ≡ 1 [MOD 2 ^ (q n).factorization 2] →
    (∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n) →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → ℓ ∣ q n → p n ≡ 1 [MOD ℓ]) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n ∧
      ¬ (p n ≡ 1 [MOD ℓ ^ (q n).factorization ℓ])

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1_H2_R1.H2 := by
  intro squarefreeCase liftingCase n hn _ hp hq hdiv
  have hfull : q n ∣ p n - 1 := by
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    calc
      p n - 1 = 8 * ((p n - 1) / 8) := by omega
      _ = (8 * (q n / 8)) * k := by rw [hk, Nat.mul_assoc]
      _ = q n * k := by rw [Nat.mul_div_cancel' hq]
  have hcoprime : (p n).Coprime (q n) := by
    obtain ⟨k, hk⟩ := hfull
    rw [show p n = 1 + q n * k by omega]
    exact ((Nat.coprime_add_mul_left_right (q n) 1 k).mpr
      (Nat.coprime_one_right (q n))).symm
  have hres (m : ℕ) (hm : m ∣ q n) : p n ≡ 1 [MOD m] :=
    ((Nat.modEq_iff_dvd' (show 1 ≤ p n by omega)).mpr (hm.trans hfull)).symm
  have htwo : p n ≡ 1 [MOD 2 ^ (q n).factorization 2] :=
    hres _ (Nat.ordProj_dvd (q n) 2)
  by_cases hrepeat : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ^ 2 ∣ q n
  · obtain ⟨ℓ, _, _, _, hfail⟩ :=
      liftingCase n hn hq hcoprime htwo hrepeat (fun ℓ _ _ hd => hres ℓ hd)
    exact hfail (hres _ (Nat.ordProj_dvd (q n) ℓ))
  · obtain ⟨ℓ, _, _, hd, hfail⟩ :=
      squarefreeCase n hn hq hcoprime htwo (fun ℓ hprime hodd hd =>
        hrepeat ⟨ℓ, hprime, hodd, hd⟩)
    exact hfail (hres ℓ hd)

end OMA.R_oeis_a386703_R1_H3_R1_H2_R1_H2_R1
