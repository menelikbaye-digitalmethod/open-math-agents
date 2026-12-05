import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H4.R1 of step Erdos936.erdos_936.variants.two_pow_add_one.R2.H4
-- Credit: @Alewawa

/-!
Reduce the multiples-of-eight case to a prime congruence and a negative Pell equation.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1

open Filter

/-- The base-two primes satisfying the Wieferich congruence modulo their cube
all divide a fixed positive integer. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ p : ℕ, p.Prime → p ^ 3 ∣ 2 ^ (p - 1) - 1 → p ∣ C

/-- The negative Pell equation with first coordinate `2 ^ (4 * m)` eventually
has no solution with squarefree discriminant dividing `C * (8 * m)`. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∃ M : ℕ, ∀ m ≥ M, ∀ d y : ℕ,
    Squarefree d → d ∣ C * (8 * m) → (2 ^ (4 * m)) ^ 2 + 1 ≠ d * y ^ 2

private lemma cube_dvd_fermat_of_cube_dvd_add_one {p n : ℕ}
    (hp : p.Prime) (hn : n ≠ 0) (hpn : ¬ p ∣ n)
    (hd : p ^ 3 ∣ 2 ^ n + 1) : p ^ 3 ∣ 2 ^ (p - 1) - 1 := by
  have hpd : p ∣ 2 ^ n + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hd
  have hp2 : ¬ p ∣ 2 := by
    intro h
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hpd (dvd_pow h hn))
  have hpodd : Odd p := hp.odd_of_ne_two (fun h => hp2 (h ▸ dvd_rfl))
  let _ : Fact p.Prime := ⟨hp⟩
  have hk : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  have hbase : 1 < (2 : ℕ) ^ (p - 1) := one_lt_pow₀ (by decide) hk
  have hf : p ∣ (2 : ℕ) ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' hbase.le).mp
      (Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hp2).symm).symm
  have ht : 2 * n ≠ 0 := mul_ne_zero (by decide) hn
  have hpt : ¬ p ∣ 2 * n := fun h => (hp.dvd_mul.mp h).elim hp2 hpn
  have hbig : p ^ 3 ∣ (2 : ℕ) ^ (2 * n) - 1 := by
    rw [mul_comm 2 n, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two]
    exact dvd_mul_of_dvd_left hd _
  have hpow : p ^ 3 ∣ ((2 : ℕ) ^ (p - 1)) ^ (2 * n) - 1 := by
    rw [← pow_mul, mul_comm (p - 1), pow_mul]
    simpa only [one_pow] using hbig.trans (Nat.sub_dvd_pow_sub_pow (2 ^ (2 * n)) 1 (p - 1))
  have hval := padicValNat.pow_sub_pow (p := p) (y := 1) hpodd hbase hf
    (fun h => hp2 (hp.dvd_of_dvd_pow h)) ht
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hpt, add_zero] at hval
  have hpos : 1 < ((2 : ℕ) ^ (p - 1)) ^ (2 * n) := one_lt_pow₀ hbase ht
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.sub_ne_zero_of_lt hbase)]
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.sub_ne_zero_of_lt hpos)] at hpow
  exact hval ▸ hpow

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H4 := by
  rintro ⟨C, hC, hprimes⟩ hPell
  obtain ⟨M, hM⟩ := hPell C hC
  unfold OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H4
  refine eventually_atTop.2 ⟨8 * (M + 1), ?_⟩
  intro n hn h8 hpower
  have hn0 : n ≠ 0 := by omega
  have hN : (2 : ℕ) ^ n + 1 ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨d, y, hdy, hfree⟩ := Nat.sq_mul_squarefree (2 ^ n + 1)
  have hy : y ≠ 0 := by
    intro hy
    apply hN
    rw [← hdy, hy]
    simp
  have hCn : C * n ≠ 0 := mul_ne_zero hC.ne' hn0
  have hd : d ∣ C * n := by
    refine (Nat.factorization_prime_le_iff_dvd hfree.ne_zero hCn).mp ?_
    intro p hp
    by_cases hpd : p ∣ d
    · have hval := Nat.factorization_eq_one_of_squarefree hfree hp hpd
      rw [hval, ← hp.dvd_iff_one_le_factorization hCn]
      by_cases hpn : p ∣ n
      · exact dvd_mul_of_dvd_right hpn C
      · have hpN : p ∣ 2 ^ n + 1 := by
          rw [← hdy]
          exact dvd_mul_of_dvd_right hpd _
        have htwo := (hp.pow_dvd_iff_le_factorization hN).mp
          (hpower p (hp.mem_primeFactors hpN hN))
        have hsum : (2 ^ n + 1 : ℕ).factorization p = 2 * y.factorization p + 1 := by
          rw [← hdy, Nat.factorization_mul (pow_ne_zero _ hy) hfree.ne_zero,
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hval]
        have hcube : p ^ 3 ∣ 2 ^ n + 1 :=
          (hp.pow_dvd_iff_le_factorization hN).mpr (by omega)
        exact dvd_mul_of_dvd_left
          (hprimes p hp (cube_dvd_fermat_of_cube_dvd_add_one hp hn0 hpn hcube)) n
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  obtain ⟨m, rfl⟩ := h8
  apply hM m (by omega) d y hfree hd
  have he : (2 ^ (4 * m) : ℕ) ^ 2 = 2 ^ (8 * m) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [he, ← hdy, mul_comm]

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R1
