import OMAStatements.S_oeis_a158119
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination

/-!
# The continued fraction for A158119 in characteristic two

Modulo two, the second numerator vanishes. The finite denominator and the
full series therefore agree through the required degree, as do their inverses.
The first level gives F = 1 + X/F. Squaring in characteristic two doubles
the indices, so F² = F + X determines the support by repeated halving.

Source: https://oeis.org/A158119. Credit: @Solitude1312
-/

open PowerSeries OMA.S_oeis_a158119

namespace OMA.A158119

-- The identity U - V = -U * (A - B) * V transfers the divisibility to the inverses.
private lemma inverse_congruence {R : Type*} [CommRing R] {A B U V D : R}
    (hU : U * A = 1) (hV : V * B = 1) (hd : D ∣ A - B) : D ∣ U - V := by
  obtain ⟨H, hH⟩ := hd
  refine ⟨-(U * H * V), ?_⟩
  linear_combination V * hU - U * hV - (U * V) * hH

private lemma initial : a 0 = 1 := by rw [a]; simp

private abbrev φ := Int.castRingHom (ZMod 2)
private noncomputable def F := (PowerSeries.mk a).map φ

private lemma f0 : F.constantCoeff=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [F,coeff_map,initial,φ]

private lemma shifted (n : ℕ) : F.coeff (n+1) = (F.invOfUnit 1).coeff n := by
  let P : PowerSeries ℤ := PowerSeries.mk fun k => if _h : k<n+1 then a k else 0
  let T := convergent P 1 2 (n+1)
  have hcP : P.constantCoeff=1 := by simp [P,initial]
  have hcT : T.constantCoeff=1 := by simp [T, convergent, hcP]
  have recval : a (n + 1) = (T.invOfUnit 1).coeff n := by
    conv_lhs => rw [a]
    simp [P, T, convergent, coeff_succ_X_mul]
  have hT : T.map φ = P.map φ := by
    simp only [T, convergent, map_sub, map_mul, map_C,
      show φ (((2 : ℕ) : ℤ)^2) = 0 by decide, map_zero, zero_mul, sub_zero]
  have hdiv : (X : PowerSeries (ZMod 2))^(n+1) ∣ F-P.map φ := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    simp [F,P,coeff_map,show k ≤ n by omega]
  rw [← hT] at hdiv
  have hU := invOfUnit_mul F 1 (by simpa using f0)
  have hV := map_mul_eq_one (PowerSeries.map φ) (invOfUnit_mul T 1 (by simpa using hcT))
  have hi := X_pow_dvd_iff.mp (inverse_congruence hU hV hdiv) n (by omega)
  rw [map_sub,sub_eq_zero] at hi
  change ((PowerSeries.mk a).map φ).coeff (n+1) = _
  rw [coeff_map,coeff_mk,recval,← coeff_map,hi]

private lemma quadratic : F^2 = F + X := by
  have h : F = 1 + X * F.invOfUnit 1 := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, f0]
    | succ n => simpa [coeff_one] using shifted n
  rw [pow_two]
  calc
    F * F = (1 + X * F.invOfUnit 1) * F := congrArg (· * F) h
    _ = F + X := by rw [add_mul, one_mul, mul_assoc, invOfUnit_mul F 1 (by simpa using f0), mul_one]

private lemma square_expands (F : PowerSeries (ZMod 2)) :
    F ^ 2 = PowerSeries.expand 2 (by decide) F := by
  have h := MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)
  simpa [PowerSeries.expand] using h.symm

private lemma parity_indices (F : PowerSeries (ZMod 2)) (hF : F ^ 2 = F + X) :
    ∀ n : ℕ, 1 ≤ n → (F.coeff n ≠ 0 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  rw [square_expands] at hF
  have recur (n : ℕ) : F.coeff n = (if 2 ∣ n then F.coeff (n / 2) else 0) -
      (if n = 1 then 1 else 0) := by
    have hc := congrArg (PowerSeries.coeff (R := ZMod 2) n) hF
    rw [coeff_expand, map_add, coeff_X] at hc
    linear_combination -hc
  -- Above index one, halving an even index preserves both coefficient support
  -- and membership in the powers of two.
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [recur 1, show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, rfl⟩]
    have powers : (∃ k : ℕ, n = 2 ^ k) ↔ 2 ∣ n ∧ ∃ k : ℕ, n / 2 = 2 ^ k := by
      constructor
      · rintro ⟨_ | k, hk⟩
        · exact (h1 hk).elim
        · rw [hk, pow_succ]
          exact ⟨dvd_mul_left _ _, k, by omega⟩
      · rintro ⟨hd, k, hk⟩
        exact ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩
    rw [powers, recur n, if_neg h1, sub_zero]
    by_cases hd : 2 ∣ n
    · simpa [hd] using ih (n / 2) (by omega) (by omega)
    · simp [hd]

lemma parity (n : ℕ) : Odd (a n) ↔ n=0 ∨ ∃ k : ℕ, n = 2^k := by
  by_cases hz : n=0
  · subst n
    simp [initial]
  have hp := parity_indices F quadratic n (by omega)
  change ((PowerSeries.mk a).map φ).coeff n ≠ 0 ↔ _ at hp
  rw [coeff_map,coeff_mk] at hp
  change (a n : ZMod 2) ≠ 0 ↔ _ at hp
  rw [ne_eq, ZMod.intCast_eq_zero_iff_even, Int.not_even_iff_odd] at hp
  simpa [hz] using hp

end OMA.A158119

theorem OMA.solution : type_of% @OMA.S_oeis_a158119.main := by
  exact OMA.A158119.parity

