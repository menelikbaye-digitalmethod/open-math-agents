import OMAStatements.S_oeis_a338633
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic

/-! The first continued-fraction step gives a quadratic over ZMod 2.
Frobenius turns its positive coefficients into a recurrence by halving even indices. -/

namespace OMA.P_oeis_a338633

open PowerSeries

private theorem coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f ^ 2) = if Even n then coeff (n / 2) f else 0 := by
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfrob : frobenius (ZMod 2) 2 = RingHom.id _ := RingHom.ext hsq
  have hs : f ^ 2 = f.expand 2 (by decide) := by
    simpa only [hfrob, MvPowerSeries.map_id, RingHom.id_apply, PowerSeries.expand] using
      (MvPowerSeries.map_frobenius_expand 2 (by decide) (f := f)).symm
  simp only [hs, PowerSeries.coeff_expand, even_iff_two_dvd]

private theorem pow_two_iff {n : ℕ} (hn : n ≠ 1) :
    (∃ k : ℕ, n = 2 ^ k) ↔ Even n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
  constructor
  · rintro ⟨_ | k, rfl⟩
    · exact (hn rfl).elim
    · rw [pow_succ']
      exact ⟨⟨2 ^ k, by omega⟩, k, by omega⟩
  · rintro ⟨⟨m, rfl⟩, k, hk⟩
    exact ⟨k + 1, by rw [pow_succ']; omega⟩

private theorem coeff_from_quad (v : PowerSeries (ZMod 2)) (hv : v + v ^ 2 = X)
    (n : ℕ) (hn : 0 < n) : coeff n v = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (coeff n) hv
    rw [map_add, coeff_sq_zmod2, coeff_X] at hc
    by_cases h1 : n = 1
    · subst n
      simp [show ¬ Even (1 : ℕ) by decide] at hc
      exact iff_of_true hc ⟨0, rfl⟩
    rw [if_neg h1] at hc
    rw [pow_two_iff h1]
    by_cases he : Even n
    · rw [if_pos he] at hc
      have hval := (show ∀ x y : ZMod 2, x + y = 0 → x = y by decide) _ _ hc
      rw [hval, ih _ (by omega) (by omega)]
      simp [he]
    · rw [if_neg he, add_zero] at hc
      simp [hc, he]

private theorem odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  · intro h
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | hodd
    · grind
    · exact hodd

end OMA.P_oeis_a338633

open PowerSeries OMA.P_oeis_a338633 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338633.main := by
  intro A _ ⟨R, hR0, hRk⟩ n hn
  let φ := map (Int.castRingHom (ZMod 2))
  let a₂ := φ A
  let v := a₂ - 1
  have hunit : φ (R 0) * a₂ = 1 := by
    have h := congrArg φ (hRk 0)
    have h8 : φ (((0 + 2) ^ 3 : ℕ) : PowerSeries ℤ) = 0 := by
      have hc : (((0 + 2) ^ 3 : ℕ) : PowerSeries ℤ) = C (8 : ℤ) := by norm_num
      rw [hc, map_C, show (Int.castRingHom (ZMod 2)) 8 = 0 by decide, map_zero]
    rwa [map_mul, map_sub, map_mul, map_mul, h8, zero_mul, zero_mul, sub_zero, map_one] at h
  have hv : v = X * φ (R 0) := by
    have h := congrArg φ hR0
    rwa [map_sub, map_one, map_mul, map_X] at h
  have hvq : v + v ^ 2 = X := calc
    v + v ^ 2 = v * a₂ := by dsimp [v]; ring
    _ = X := by rw [hv, mul_assoc, hunit, mul_one]
  have hc : coeff n v = ((coeff n A : ℤ) : ZMod 2) := by
    dsimp [v, a₂, φ]
    rw [map_sub, coeff_one, if_neg hn.ne', sub_zero, coeff_map]
    rfl
  rw [odd_iff_zmod2_eq_one, ← hc]
  exact coeff_from_quad v hvq n hn
