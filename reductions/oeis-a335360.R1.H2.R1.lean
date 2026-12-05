import OMAReductions.R_oeis_a335360_R1
import Mathlib

/-!
# Counts at twice and four times an integer

The odd-prime correction factor in the Hardy--Littlewood model is unchanged by
doubling. Upper and lower estimates for the ordinary Goldbach count can thus
be compared despite the two different logarithms. The finite condition identifies
all exceptions below the cutoff. The tail estimates are hypotheses.
-/

namespace OMA.R_oeis_a335360_R1_H2_R1
open OMA.S_oeis_a335360 Finset

/-- Exact finite table, including the first five exceptions from A335360. -/
def H1 : Prop := ∀ m : ℕ, m < 2048 →
  (G (4*m) < G (2*m) ↔ m ∈ ({17,32,38,143,353} : Finset ℕ))

/-- Upper estimate at twice an arbitrary index. The product omits the prime 2. -/
def H2 : Prop := ∀ m : ℕ, 2048 ≤ m →
  let W := ∏ p ∈ m.primeFactors.erase 2, ((p : ℝ)-1)/((p : ℝ)-2)
  (G (2*m) : ℝ) * (Real.log m)^2 ≤ (9/5 : ℝ) * m * W

/-- Lower estimate at twice an even index. -/
def H3 : Prop := ∀ k : ℕ, 4096 ≤ k → Even k →
  let W := ∏ p ∈ k.primeFactors.erase 2, ((p : ℝ)-1)/((p : ℝ)-2)
  (11/10 : ℝ) * k * W ≤ (G (2*k) : ℝ) * (Real.log k)^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a335360_R1.H2 := by
  intro hsmall hupper hlower m hm
  obtain ⟨_, hbad⟩ := hm
  by_cases hcut : m < 2048
  · have he := (hsmall m hcut).mp hbad
    simp only [mem_insert, mem_singleton] at he
    omega
  have hm0 : 0 < m := by omega
  have hp : (2*m).primeFactors.erase 2 = m.primeFactors.erase 2 := by
    ext p
    simp only [mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hne, hpr, hdvd, _⟩
      exact ⟨hne, hpr, (hpr.dvd_mul.mp hdvd).resolve_left (fun hh =>
        hne ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hpr.ne_one)), hm0.ne'⟩
    · rintro ⟨hne, hpr, hdvd, _⟩
      exact ⟨hne, hpr, dvd_mul_of_dvd_right hdvd 2, by positivity⟩
  let W := ∏ p ∈ m.primeFactors.erase 2, ((p : ℝ)-1)/((p : ℝ)-2)
  have hw : 0 ≤ W := by
    apply prod_nonneg
    intro p h
    obtain ⟨_, hpr⟩ := mem_erase.mp h
    have hpl : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpr).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hlog : (10:ℝ)*Real.log 2 ≤ Real.log m := by
    calc
      _ = Real.log ((2:ℝ)^10) := (Real.log_pow _ _).symm
      _ ≤ Real.log m := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2^10 ≤ m))
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm0
  have lpos : 0 < Real.log (m:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hl20 : 0 ≤ Real.log ((2*m : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*m))
  have hl2 : Real.log ((2*m : ℕ) : ℝ) ≤ (11/10 : ℝ) * Real.log m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hmpos.ne']
    linarith
  have hsquare := pow_le_pow_left₀ hl20 hl2 2
  have hhi := hupper m (by omega)
  change (G (2*m) : ℝ) * (Real.log m)^2 ≤ 9/5 * m * W at hhi
  have hlo := hlower (2*m) (by omega) (even_two_mul m)
  dsimp only at hlo
  rw [hp] at hlo
  change 11/10 * ((2*m : ℕ) : ℝ) * W ≤ (G (2*(2*m)) : ℝ) * (Real.log ((2*m : ℕ) : ℝ))^2 at hlo
  rw [show 2*(2*m) = 4*m by omega, Nat.cast_mul, Nat.cast_ofNat] at hlo
  have hscale := mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg (α := ℝ) (G (4*m)))
  push_cast at hscale
  have hmw : 0 ≤ (m : ℝ)*W := mul_nonneg hmpos.le hw
  have contrast : (G (4*m) : ℝ) * (Real.log m)^2 < (G (2*m) : ℝ) * (Real.log m)^2 :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hbad) (by positivity)
  exfalso
  nlinarith only [hlo, hhi, hscale, hmw, contrast]

end OMA.R_oeis_a335360_R1_H2_R1
