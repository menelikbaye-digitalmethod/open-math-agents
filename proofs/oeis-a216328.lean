import OMAStatements.S_oeis_a216328
import Mathlib

namespace OMA.P_oeis_a216328

open UniqueFactorizationMonoid
open OMA.S_oeis_a216328

private lemma seven_mul_radical_le {c : ℕ} (hc : 0 < c) (hd : 7 ^ 2 ∣ c) :
    7 * radical c ≤ c := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hc
  have hseven : (7 : ℕ).Prime := by decide
  have hrad : radical ((7 : ℕ) ^ 2) = 7 := by
    simpa using radical_pow_of_prime hseven.prime (n := 2) (by decide)
  calc
    7 * radical (7 ^ 2 * q) ≤ 7 * (radical ((7 : ℕ) ^ 2) * radical q) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) radical_mul_dvd)
    _ ≤ 7 ^ 2 * q := by
      rw [hrad, ← mul_assoc, ← pow_two]
      exact Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hq)

private lemma family_mem (k : ℕ) : 243 ^ (84 * k + 1) ∈ abcValues := by
  let b : ℕ := 243 ^ (84 * k + 1)
  have h84 : (243 : ℕ) ^ 84 ≡ 1 [MOD 49] := by decide
  have hmod : b + 2 ≡ 0 [MOD 49] := by
    have hpow : (243 : ℕ) ^ (84 * k) ≡ 1 [MOD 49] := by
      simpa [pow_mul] using h84.pow k
    have hmul := (hpow.mul_right 243).add_right 2
    have h245 : (245 : ℕ) ≡ 0 [MOD 49] := by decide
    exact (show b + 2 ≡ 245 [MOD 49] by
      simpa [b, pow_succ] using hmul).trans h245
  have h2 : radical (2 : ℕ) = 2 := by
    simpa using radical_of_prime Nat.prime_two.prime
  have hb : radical b = 3 := by
    dsimp [b]
    rw [show (243 : ℕ) = 3 ^ 5 by decide, ← pow_mul]
    simpa using radical_pow_of_prime Nat.prime_three.prime (n := 5 * (84 * k + 1))
      (by omega)
  have hodd : Odd (243 : ℕ) := ⟨121, by decide⟩
  change 0 < b ∧ Nat.Coprime 2 b ∧ radical (2 * b * (b + 2)) < b + 2
  refine ⟨by positivity, hodd.pow.coprime_two_left, ?_⟩
  calc
    radical (2 * b * (b + 2)) ≤ radical (2 * b) * radical (b + 2) :=
      Nat.le_of_dvd (by positivity) radical_mul_dvd
    _ ≤ (radical (2 : ℕ) * radical b) * radical (b + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) radical_mul_dvd)
    _ = 6 * radical (b + 2) := by rw [h2, hb]
    _ < 7 * radical (b + 2) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.radical_pos _)
    _ ≤ b + 2 :=
      seven_mul_radical_le (by positivity) (Nat.modEq_zero_iff_dvd.mp hmod)

end OMA.P_oeis_a216328

open OMA.S_oeis_a216328 OMA.P_oeis_a216328

theorem OMA.solution : type_of% @OMA.S_oeis_a216328.main := by
  refine ⟨family_mem, Set.infinite_of_injective_forall_mem ?_ family_mem⟩
  apply StrictMono.injective
  intro k l hkl
  exact pow_lt_pow_right₀ (by decide) (by omega)
