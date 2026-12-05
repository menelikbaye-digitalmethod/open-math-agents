import OMAReductions.R_oeis_a110073_R1_H2_R1
import Mathlib

/-- The totient equation forces squarefreeness and incompatible residues modulo three. -/
private theorem totient_contradiction {m : ℕ} (h3 : ¬ 3 ∣ 2 * m + 1)
    (heq : 8 * m.totient + 43 = 7 * m) : False := by
  have hm0 : m ≠ 0 := by omega
  have primeThree : Nat.Prime 3 := by decide
  have hphi : ¬ 3 ∣ m.totient := by omega
  have no_one {q : ℕ} (hq : q.Prime) (hd : q ∣ m) : q % 3 ≠ 1 := by
    intro h
    have hpred : 3 ∣ q.totient := by
      rw [Nat.totient_prime hq]
      omega
    exact hphi (hpred.trans (Nat.totient_dvd_of_dvd hd))
  -- A repeated prime factor would divide both sides except for the constant 43.
  have hsq : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hqq
    have hqm : q ∣ m := (dvd_mul_right q q).trans hqq
    have hqphi : q ∣ m.totient := by
      apply dvd_trans _ (Nat.totient_dvd_of_dvd hqq)
      rw [← pow_two, Nat.totient_prime_pow_succ hq 1, pow_one]
      exact dvd_mul_right _ _
    have h43 : q ∣ 43 := by
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hqphi 8)).mpr
      rw [heq]
      exact dvd_mul_of_dvd_right hqm 7
    have hq43 : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h43
    exact no_one hq hqm (by rw [hq43])
  -- The factor q - 1 is 1 modulo 3 for every prime factor except q = 3.
  have hres : (m.totient : ZMod 3) = if 3 ∣ m then 2 else 1 := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (Nat.pos_of_ne_zero hm0), one_mul, Nat.cast_prod]
    calc
      _ = ∏ q ∈ m.primeFactors, (if q = 3 then (2 : ZMod 3) else 1) := by
        apply Finset.prod_congr rfl
        intro q hq
        obtain ⟨hqprime, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
        by_cases h : q = 3
        · subst q
          rfl
        · rw [if_neg h]
          have hq0 : ¬ 3 ∣ q := fun hd =>
            h ((Nat.prime_dvd_prime_iff_eq primeThree hqprime).mp hd).symm
          have hq1 := no_one hqprime hqdvd
          have hmod : q - 1 ≡ 1 [MOD 3] := by
            have := hqprime.two_le
            unfold Nat.ModEq
            omega
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      _ = _ := by
        rw [Finset.prod_ite_eq']
        simp [Nat.mem_primeFactors, primeThree, hm0]
  by_cases hm3 : 3 ∣ m
  · rw [if_pos hm3] at hres
    have hmod := (ZMod.natCast_eq_natCast_iff m.totient 2 3).mp hres
    unfold Nat.ModEq at hmod
    omega
  · rw [if_neg hm3] at hres
    have hmod := (ZMod.natCast_eq_natCast_iff m.totient 1 3).mp hres
    unfold Nat.ModEq at hmod
    omega

theorem OMA.solution : OMA.R_oeis_a110073_R1_H2_R1.H1 := by
  intro p hp hc h5 heq
  have hc50 : Nat.Coprime 50 p := by
    have hc2 : Nat.Coprime 2 p := (hc.coprime_dvd_right (by decide : 2 ∣ 30030)).symm
    have hc5 : Nat.Coprime 5 p := (hc.coprime_dvd_right (by decide : 5 ∣ 30030)).symm
    exact hc2.mul_left (hc5.pow_left 2)
  have primeFive : Nat.Prime 5 := by decide
  have hc5 : Nat.Coprime 5 (4 * (p - 1)) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨by decide, primeFive.coprime_iff_not_dvd.mpr h5⟩
  have hs : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc50,
    show ArithmeticFunction.sigma 1 50 = 93 by decide, hs,
    Nat.totient_mul hc50, show Nat.totient 50 = 20 by decide, Nat.totient_prime hp,
    show 20 * (p - 1) = 5 * (4 * (p - 1)) by ring, Nat.totient_mul hc5,
    show Nat.totient 5 = 4 by decide] at heq
  push_cast at heq
  -- Reduction modulo four gives p = 2m + 1 with m odd.
  let m := p / 2
  have hp' : p = 2 * m + 1 := by dsimp [m]; omega
  have hm : Odd m := by rw [Nat.odd_iff]; dsimp [m]; omega
  have harg : 4 * (p - 1) = 8 * m := by omega
  have hc8 : Nat.Coprime 8 m := hm.coprime_two_left.pow_left 3
  rw [harg, Nat.totient_mul hc8, show Nat.totient 8 = 4 by decide] at heq
  push_cast at heq
  have hp3 : ¬ 3 ∣ p :=
    (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp
      (hc.coprime_dvd_right (by decide : 3 ∣ 30030)).symm
  rw [hp'] at hp3
  exact totient_contradiction hp3 (by omega)
