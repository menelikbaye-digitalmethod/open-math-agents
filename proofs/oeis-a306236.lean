import OMAStatements.S_oeis_a306236
import Mathlib

namespace OMA.A306236Proof

open OMA.S_oeis_a306236

private theorem a306236_mem {k : ℕ} (hk : 1 ≤ k) :
    k < a306236 k ∧ ∃ j : ℕ, a306236 k < j ∧ k ^ 2 + j ^ 2 = 2 * a306236 k ^ 2 :=
  Nat.sInf_mem (s := {m : ℕ | k < m ∧ ∃ j : ℕ, m < j ∧ k ^ 2 + j ^ 2 = 2 * m ^ 2})
    ⟨5 * k, by omega, 7 * k, by omega, by ring⟩

theorem solve : ∀ k : ℕ, 1 ≤ k → Nat.gcd k (a306236 k) = 1 → IsInA058529 k := by
  intro k hk hgcd
  refine ⟨by omega, fun p hp hpk => ?_⟩
  obtain ⟨_, j, _, heq⟩ := a306236_mem hk
  set m := a306236 k
  have hp_ndvd_m : ¬ p ∣ m := fun hpm =>
    hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd hpk hpm)
  by_cases hp2 : p = 2
  · subst hp2
    exfalso
    obtain ⟨k', rfl⟩ := hpk
    have h4 : (2 * k') ^ 2 = 4 * k' ^ 2 := by ring
    have hj_even : 2 ∣ j := by
      have h2j2 : 2 ∣ j ^ 2 := ⟨m ^ 2 - 2 * k' ^ 2, by omega⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2j2
    obtain ⟨j', rfl⟩ := hj_even
    have hm2 : 2 ∣ m ^ 2 := ⟨k' ^ 2 + j' ^ 2, by nlinarith⟩
    exact hp_ndvd_m (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hm2)
  · have : Fact p.Prime := ⟨hp⟩
    have hm0 : (m : ZMod p) ≠ 0 := fun h =>
      hp_ndvd_m ((ZMod.natCast_eq_zero_iff m p).mp h)
    have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hpk
    have hcast : ((k ^ 2 + j ^ 2 : ℕ) : ZMod p) = ((2 * m ^ 2 : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) heq
    push_cast at hcast
    rw [hk0, zero_pow two_ne_zero, zero_add] at hcast
    have hsq : IsSquare (2 : ZMod p) := by
      refine ⟨(j : ZMod p) * (m : ZMod p)⁻¹, ?_⟩
      have hdiv : ((j : ZMod p) * (m : ZMod p)⁻¹) * ((j : ZMod p) * (m : ZMod p)⁻¹) =
          (j : ZMod p) ^ 2 * ((m : ZMod p) ^ 2)⁻¹ := by
        rw [sq, sq, mul_inv]; ring
      rw [hdiv, hcast, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hm0), mul_one]
    have hmod := (ZMod.exists_sq_eq_two_iff hp2).mp hsq
    omega

end OMA.A306236Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306236.main :=
  OMA.A306236Proof.solve
