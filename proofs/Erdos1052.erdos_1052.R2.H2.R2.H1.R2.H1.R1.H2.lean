import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A source prime whose successor has odd part dividing the core is at most four times the core. -/

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R1
-- Credit: @asieke
-- H2 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2^a*c       let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)       5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →       (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →       u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →       ∀ p ∈ S, c < p → (∃ r ∈ S, p < r) → (∀ q ∈ S, ¬ p ∣ 1+q) →       ordCompl[2] (1+p) ∣ c → p ≤ B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1.H2 := by
  intro c hc _
  refine ⟨4 * c, ?_⟩
  intro a S b u _ _ _ support balance p hp _ _ source hodd
  have prime := (support p hp).1
  have hprod : p ∣ u * (∏ q ∈ S, (1 + q)) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) _
  have hu : p ∣ u := by
    rcases prime.dvd_mul.mp hprod with h | h
    · exact h
    · obtain ⟨q, hq, hd⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
      exact (source q hq hd).elim
  obtain ⟨q, _, hq⟩ := (prime.prime.dvd_finsetProd_iff
    (fun q : ℕ => 1 + q ^ b.factorization q)).mp hu
  have hval : b.factorization q = (2 ^ a).factorization q + c.factorization q := by
    rw [show b = 2 ^ a * c from rfl, Nat.factorization_mul (by positivity) hc.pos.ne',
      Finsupp.add_apply]
  by_cases htwo : q = 2
  · subst q
    have hc2 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
    rw [hval, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hc2, Nat.add_zero] at hq
    have : Fact p.Prime := ⟨prime⟩
    have hmod : p % 8 ≠ 7 := by
      intro hseven
      have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr hseven)
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 hq
      push_cast at hz
      have he : (2 : ZMod p) ^ a = -1 := by linear_combination hz
      have hs' := hs.pow a
      rw [he] at hs'
      have := ZMod.exists_sq_eq_neg_one_iff.mp hs'
      omega
    have hv : (1 + p).factorization 2 ≤ 2 := by
      by_contra! h
      have hd : 2 ^ 3 ∣ 1 + p :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).2 h
      change 8 ∣ 1 + p at hd
      omega
    have hpow : (2 : ℕ) ^ (1 + p).factorization 2 ≤ 4 :=
      Nat.pow_le_pow_right (by decide) hv
    have hle := Nat.mul_le_mul hpow (Nat.le_of_dvd hc.pos hodd)
    rw [Nat.ordProj_mul_ordCompl_eq_self] at hle
    omega
  · rw [hval, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne htwo,
      Nat.zero_add] at hq
    have hle := Nat.le_of_dvd (by positivity) hq
    have hcore := Nat.ordProj_le q hc.pos.ne'
    change q ^ c.factorization q ≤ c at hcore
    have := hc.pos
    omega

