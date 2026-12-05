import OMAReductions.R_OeisA1146_conjecture_R3

-- Reduction OeisA1146.conjecture.R3.H2.R1 of step OeisA1146.conjecture.R3.H2
-- Credit: @Alewawa

/-! Reduce the odd-part step to prime divisors of the two quadratic factors. -/

namespace OMA.R_OeisA1146_conjecture_R3_H2_R1

/-- Prime divisors of the difference of squares with a possible odd contribution. -/
def H1 : Prop :=
  ∀ k q : ℕ, 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → q.Prime →
    q ∣ k ^ 2 - 1 → ¬ Nat.Coprime (ordCompl[2] k) (q - 1) →
    q ∣ 2 ^ (ordProj[2] k) - 1

/-- Prime divisors of the sum of squares with a possible odd contribution. -/
def H2 : Prop :=
  ∀ k q : ℕ, 1 < k → k ^ 4 - 1 ∣ 2 ^ k - 1 → q.Prime →
    q ∣ k ^ 2 + 1 → ¬ Nat.Coprime (ordCompl[2] k) (q - 1) →
    q ∣ 2 ^ (ordProj[2] k) - 1

private theorem prime_not_dvd_of_dvd_pred {q x : ℕ} (hq : q.Prime)
    (hx : 1 ≤ x) (hd : q ∣ x - 1) : ¬ q ∣ x := by
  intro h
  have he : x - (x - 1) = 1 := by omega
  exact hq.not_dvd_one (he ▸ Nat.dvd_sub h hd)

private theorem prime_dvd_at_dyadic_exponent {k q : ℕ} (hq : q.Prime)
    (hq2 : ¬ q ∣ 2) (hk : q ∣ 2 ^ k - 1)
    (hc : Nat.Coprime (ordCompl[2] k) (q - 1)) :
    q ∣ 2 ^ (ordProj[2] k) - 1 := by
  have htwo : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr hq2).symm
  have hFermat : q ∣ 2 ^ (q - 1) - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hq htwo).symm
  have he : Nat.gcd (q - 1) k = Nat.gcd (q - 1) (ordProj[2] k) := by
    calc
      Nat.gcd (q - 1) k = Nat.gcd (q - 1) ((ordProj[2] k) * (ordCompl[2] k)) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]
      _ = Nat.gcd (q - 1) (ordProj[2] k) := hc.gcd_mul_right_cancel_right _
  have hgcd := Nat.dvd_gcd hFermat hk
  rw [Nat.pow_sub_one_gcd_pow_sub_one, he, ← Nat.pow_sub_one_gcd_pow_sub_one] at hgcd
  exact hgcd.trans (Nat.gcd_dvd_right _ _)

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R3.H2 := by
  intro h1 h2 k hk hdiv
  refine ⟨k.factorization 2, Nat.ordProj_dvd k 2, ?_⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q a hq hqa
  by_cases ha : a = 0
  · simp [ha]
  have hqFactor := (dvd_pow_self q ha).trans hqa
  have hqAtK := hqFactor.trans hdiv
  have hqNotTwo : ¬ q ∣ 2 := by
    intro hd
    have h := prime_not_dvd_of_dvd_pred hq (Nat.one_le_pow k 2 (by decide)) hqAtK
    exact h (hd.trans (dvd_pow_self 2 (by omega : k ≠ 0)))
  have hqNotK : ¬ q ∣ k := by
    intro hd
    have h := prime_not_dvd_of_dvd_pred hq (Nat.one_le_pow 4 k (by omega)) hqFactor
    exact h (hd.trans (dvd_pow_self k (by decide : (4 : ℕ) ≠ 0)))
  have hqDyadic : q ∣ 2 ^ (ordProj[2] k) - 1 := by
    by_cases hc : Nat.Coprime (ordCompl[2] k) (q - 1)
    · exact prime_dvd_at_dyadic_exponent hq hqNotTwo hqAtK hc
    · have hfactor : k ^ 4 - 1 = (k ^ 2 + 1) * (k ^ 2 - 1) := by
        have hpow : (k ^ 2) ^ 2 = k ^ 4 := by rw [← pow_mul]
        rw [← hpow]
        simpa only [one_pow] using Nat.pow_two_sub_pow_two (k ^ 2) 1
      rw [hfactor, hq.dvd_mul] at hqFactor
      exact hqFactor.elim (fun h => h2 k q hk hdiv hq h hc)
        (fun h => h1 k q hk hdiv hq h hc)
  have hqNotBase : ¬ q ∣ 2 ^ (ordProj[2] k) :=
    fun hd => hqNotTwo (hq.dvd_of_dvd_pow hd)
  have hqNotOddPart : ¬ q ∣ ordCompl[2] k :=
    fun hd => hqNotK (hd.trans (Nat.ordCompl_dvd k 2))
  have hLift := Nat.emultiplicity_pow_sub_pow hq
    (hq.odd_of_ne_two (fun he => hqNotTwo (he ▸ dvd_rfl))) (y := 1)
    hqDyadic hqNotBase (ordCompl[2] k)
  rw [one_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self,
    emultiplicity_eq_zero.mpr hqNotOddPart, add_zero] at hLift
  rw [pow_dvd_iff_le_emultiplicity, ← hLift]
  exact pow_dvd_iff_le_emultiplicity.mp (hqa.trans hdiv)

end OMA.R_OeisA1146_conjecture_R3_H2_R1
