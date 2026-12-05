import OMAStatements.S_oeis_a377106
import Mathlib



open OMA.S_oeis_a377106

namespace OMA.A377106Proof
open PowerSeries

abbrev K := ZMod 2
abbrev P := PowerSeries K

instance : CharP P 2 where
  cast_eq_zero_iff n := by
    constructor
    · intro h
      apply (CharP.cast_eq_zero_iff K 2 n).mp
      simpa using congrArg (constantCoeff (R := K)) h
    · intro hn
      have h := (CharP.cast_eq_zero_iff K 2 n).mpr hn
      simpa using congrArg (C (R := K)) h

lemma candidate_eq : subst (X ^ 3 : P) (X + X ^ 2 : P) =
    (X + X ^ 2 : P) ^ 3 + X ^ 3 * (X + X ^ 2 : P) := by
  rw [subst_add (HasSubst.X_pow (by decide)),
    subst_pow (HasSubst.X_pow (by decide)), subst_X (HasSubst.X_pow (by decide))]
  ring_nf
  have h4 : (4 : P) = 0 := (CharP.cast_eq_zero_iff P 2 4).mpr (by decide)
  simp [h4]

lemma factor_order (B : P) (hB0 : constantCoeff B = 0) (hB1 : coeff 1 B = 1) :
    order (B ^ 2 + B * (X + X ^ 2) + (X + X ^ 2) ^ 2 + X ^ 3) = 2 := by
  have ha : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  have hb : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  apply order_eq_nat.mpr
  constructor
  · norm_num [pow_succ, coeff_mul, ha, hb,
      coeff_zero_eq_constantCoeff, hB0, hB1]
    decide
  · intro i hi
    interval_cases i <;>
      norm_num [pow_succ, coeff_mul, ha, hb,
        coeff_zero_eq_constantCoeff, hB0, hB1]

lemma inverse_unique (B : P) (hB0 : constantCoeff B = 0) (hB1 : coeff 1 B = 1)
    (heq : subst (X ^ 3 : P) B = B ^ 3 + X ^ 3 * B) :
    B = X + X ^ 2 := by
  let D := B - (X + X ^ 2)
  have hd : subst (X ^ 3 : P) D =
      D * (B ^ 2 + B * (X + X ^ 2) + (X + X ^ 2) ^ 2 + X ^ 3) := by
    rw [subst_sub (HasSubst.X_pow (by decide)), heq, candidate_eq]
    ring
  by_contra hne
  have hD : D ≠ 0 := sub_ne_zero.mpr hne
  have hd2 : (2 : ℕ∞) ≤ order D := by
    apply nat_le_order D 2
    intro i hi
    interval_cases i <;> simp [D, coeff_zero_eq_constantCoeff, hB0, hB1]
  have hbound := le_order_subst (X ^ 3 : P) (HasSubst.X_pow (by decide)) D
  rw [← order_eq_order, ← order_eq_order, order_X_pow, hd, order_mul,
    factor_order B hB0 hB1] at hbound
  have hn := coe_toNat_order hD
  rw [← hn] at hbound hd2
  norm_cast at hbound hd2
  omega

lemma quadratic (F : P) (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = 1)
    (heq : F ^ 3 = subst (X ^ 3 + X * F ^ 3) F) :
    F + F ^ 2 = X := by
  have hu : IsUnit (coeff 1 F) := hF1 ▸ isUnit_one
  let B := F.substInvOfIsUnit hu
  have hB0 : constantCoeff B = 0 := F.constantCoeff_substInvOfIsUnit hu
  have hB1 : coeff 1 B = 1 := by
    rw [coeff_one_substInvOfIsUnit]
    have : hu.unit = 1 := Units.ext hF1
    simp [this]
  have hBF : subst F B = X := F.subst_substInvOfIsUnit_left hF0 hu
  have hFB : subst B F = X := F.subst_substInvOfIsUnit_right hF0 hu
  have hsF := HasSubst.of_constantCoeff_zero' hF0
  have hsB := HasSubst.of_constantCoeff_zero' hB0
  let H : P := X ^ 3 + X * F ^ 3
  have hH0 : constantCoeff H = 0 := by simp [H]
  have hsH := HasSubst.of_constantCoeff_zero' hH0
  have hh : subst B H = B ^ 3 + X ^ 3 * B := by
    simp only [H, subst_add hsB, subst_pow hsB, subst_mul hsB, subst_X hsB, hFB]
    ring
  have hc : X ^ 3 = subst (subst B H) F := by
    have ht := congrArg (fun T : P => subst B T) heq
    rw [subst_pow hsB, hFB, subst_comp_subst_apply hsH hsB] at ht
    exact ht
  have hsBH : HasSubst (subst B H) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_subst_eq_zero hB0 H hH0)
  have heB : subst (X ^ 3 : P) B = B ^ 3 + X ^ 3 * B := by
    calc
      subst (X ^ 3 : P) B = subst (subst (subst B H) F) B := by rw [hc]
      _ = subst (subst B H) (subst F B) :=
        (subst_comp_subst_apply hsF hsBH B).symm
      _ = subst B H := by rw [hBF, subst_X hsBH]
      _ = B ^ 3 + X ^ 3 * B := hh
  have hB := inverse_unique B hB0 hB1 heB
  rw [hB, subst_add hsF, subst_pow hsF, subst_X hsF] at hBF
  exact hBF

lemma square_expand (F : P) : F ^ 2 = expand 2 (by decide) F := by
  have hf : frobenius K 2 = RingHom.id K := by
    ext a
    fin_cases a <;> decide
  have h := MvPowerSeries.map_frobenius_expand (R := K) 2 (by decide) (f := F)
  rw [hf] at h
  exact h.symm

lemma coeff_pattern (F : P) (hF0 : constantCoeff F = 0) (hF1 : coeff 1 F = 1)
    (hq : F + F ^ 2 = X) :
    ∀ n : ℕ, coeff n F = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  have recur (n : ℕ) (hn : n ≠ 1) :
      coeff n F = if 2 ∣ n then coeff (n / 2) F else 0 := by
    have h := congrArg (coeff n) hq
    rw [map_add, square_expand, coeff_expand, coeff_X, if_neg hn] at h
    exact CharTwo.add_eq_zero.mp h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp only [coeff_zero_eq_constantCoeff, hF0, zero_ne_one, false_iff, not_exists]
      intro k
      exact (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0)).symm
    by_cases hn1 : n = 1
    · subst n
      simp [hF1]
      exact ⟨0, rfl⟩
    rw [recur n hn1]
    by_cases hd : 2 ∣ n
    · rw [if_pos hd, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [pow_succ, ← hk, Nat.div_mul_cancel hd]
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact (hn1 hk).elim
        | succ k =>
          refine ⟨k, ?_⟩
          rw [hk, pow_succ, Nat.mul_div_left _ (by decide)]
    · rw [if_neg hd]
      constructor
      · intro h
        exact (zero_ne_one h).elim
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; exact (hn1 hk).elim
        | succ k =>
          exfalso
          apply hd
          rw [hk, pow_succ]
          exact dvd_mul_left 2 (2 ^ k)

end OMA.A377106Proof

open PowerSeries OMA.A377106Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a377106.main := by
  intro A hA0 hA1 heq n
  let r := Int.castRingHom K
  let F : P := map r A
  have hF0 : constantCoeff F = 0 := by
    change r (constantCoeff A) = 0
    rw [hA0, map_zero]
  have hF1 : coeff 1 F = 1 := by
    change r (coeff 1 A) = 1
    rw [hA1, map_one]
  have hs : HasSubst (X ^ 3 + 9 * X * A ^ 3) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hFE : F ^ 3 = subst (X ^ 3 + X * F ^ 3) F := by
    have h := congrArg (map r) heq
    have hm := map_subst (h := r) hs A
    change map r (subst
      (X ^ 3 + 9 * X * A ^ 3) A) =
      subst (map r
        (X ^ 3 + 9 * X * A ^ 3)) F at hm
    rw [hm] at h
    have h9 : (9 : P) = 1 := by
      exact CharTwo.ofNat_eq_mod 9
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_X, h9, one_mul] using h
  rw [← ZMod.intCast_eq_one_iff_odd]
  exact coeff_pattern F hF0 hF1
    (quadratic F hF0 hF1 hFE) n
