import OMAStatements.S_oeis_a157308
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a157308

open PowerSeries Finset
open scoped Classical

private lemma coeff_subst_range {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hg : g.constantCoeff = 0) (n : ℕ) :
    coeff n (f.subst g) = ∑ k ∈ range (n + 1), coeff k f * coeff n (g ^ k) := by
  have hgX : g = X * mk (fun p => coeff (p + 1) g) := by
    ext k; rw [← pow_one X, coeff_X_pow_mul']
    rcases k with _ | p
    · rw [if_neg (by omega), coeff_zero_eq_constantCoeff, hg]
    · rw [if_pos (by omega), Nat.add_sub_cancel, coeff_mk]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Function.mem_support, ne_eq, coe_range, Set.mem_Iio] at hk ⊢
  by_contra hge
  exact hk (by rw [hgX, mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero])

theorem prove_main : type_of% @OMA.S_oeis_a157308.main := by
  intro A F hA0 hA1 hF0 hF1 hAodd hFodd hEq m
  let φ := Int.castRingHom (ZMod 2)
  let A2 : PowerSeries (ZMod 2) := map φ A
  let F2 : PowerSeries (ZMod 2) := map φ F
  have hsq : ∀ f : PowerSeries (ZMod 2), f ^ 2 = f.expand 2 (by decide) := fun f => by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)).symm
  have h2z : (2 : PowerSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat (C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]
  have hEq2 : F2 = A2.subst (X * F2) := by
    have h := congrArg (map φ) hEq
    have hmap : map φ (A.subst (X * F)) = A2.subst (X * F2) := by
      ext n; rw [coeff_map, coeff_subst_range (by simp), coeff_subst_range (by simp), map_sum]
      refine sum_congr rfl fun k _ => by
        rw [show (X * F2) ^ k = map φ ((X * F) ^ k) by simp [F2, map_pow, map_mul, map_X], map_mul, coeff_map, coeff_map]
    simpa [F2, hmap] using h
  have hF2_eq : F2 = (1 + X : PowerSeries (ZMod 2)) := by
    have hF2_ev : ∀ k, 1 ≤ k → coeff (2 * k) F2 = 0 := fun k hk => by
      have hc := congrArg (coeff (2 * k + 1)) hEq2
      rw [show coeff (2 * k + 1) F2 = 0 by simp [F2, φ, hFodd k hk], coeff_subst_range (by simp),
        sum_eq_single 1] at hc
      · rw [show coeff 1 A2 = 1 by simp [A2, φ, hA1], one_mul, pow_one, coeff_succ_X_mul] at hc
        exact hc.symm
      · intro j _ hj1
        rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
        · rw [mul_comm 2 t, pow_mul, hsq, coeff_expand_of_not_dvd (h := by omega), mul_zero]
        · rw [show coeff (2 * t + 1) A2 = 0 by simp [A2, φ, hAodd t (by omega)], zero_mul]
      · intro h; exact absurd (mem_range.mpr (by omega)) h
    ext n; rcases n with _ | _ | r
    · simp [F2, φ, hF0]
    · simp [F2, φ, hF1]
    · rw [map_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega), add_zero]
      rcases Nat.even_or_odd' (r + 2) with ⟨t, ht | ht⟩
      · rw [ht]; exact hF2_ev t (by omega)
      · rw [ht]; simp [F2, φ, hFodd t (by omega)]
  let G : PowerSeries (ZMod 2) := X + X ^ 2
  have hG0 : G.constantCoeff = 0 := by simp [G]
  have hGs : HasSubst G := HasSubst.of_constantCoeff_zero hG0
  have hA2_subst : A2.subst G = 1 + X := by
    rw [hF2_eq, show X * (1 + X : PowerSeries (ZMod 2)) = G by dsimp [G]; ring] at hEq2
    exact hEq2.symm
  let B : PowerSeries (ZMod 2) := mk fun k => if ∃ j : ℕ, k = 2 ^ j then 1 else 0
  have hB0_not : ¬ ∃ j : ℕ, (0 : ℕ) = 2 ^ j := by rintro ⟨j, hj⟩; have := Nat.one_le_pow j 2 (by decide); omega
  have hB : B = X + B ^ 2 := by
    ext k; rw [map_add, coeff_X, hsq, coeff_expand]
    simp only [B, coeff_mk]
    rcases k with _ | _ | r
    · simp [hB0_not]
    · simp; exact ⟨0, rfl⟩
    · rw [if_neg (by omega : r + 2 ≠ 1), zero_add]
      by_cases h2 : 2 ∣ r + 2
      · rw [if_pos h2]
        have hiff : (∃ j, r + 2 = 2 ^ j) ↔ ∃ j, (r + 2) / 2 = 2 ^ j := by
          refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ⟨j + 1, by rw [pow_succ']; omega⟩⟩
          rcases j with _ | j
          · simp at hj
          · rw [pow_succ'] at hj; exact ⟨j, by omega⟩
        simp only [hiff]
      · rw [if_neg h2, if_neg]; rintro ⟨j, hj⟩
        rcases j with _ | j
        · simp at hj
        · rw [pow_succ'] at hj; omega
  have hB_subst : B.subst G = X := by
    let H : PowerSeries (ZMod 2) := B.subst G
    have hHeq : H = G + H ^ 2 := by
      dsimp [H]; conv_lhs => rw [hB]
      rw [subst_add hGs, subst_X hGs, subst_pow hGs]
    have hD : (H - X) * (1 - (H - X)) = 0 := by
      linear_combination hHeq + (H * X) * h2z
    have hH0 : H.constantCoeff = 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_subst_range hG0]; simp [B, hB0_not]
    have hu : IsUnit (1 - (H - X)) := isUnit_iff_constantCoeff.mpr (by simp [hH0])
    exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp hD)
  let T2 : PowerSeries (ZMod 2) := 1 + B
  have hT2_subst : T2.subst G = 1 + X := by
    have h1s : (1 : PowerSeries (ZMod 2)).subst G = 1 := by
      ext n; rw [coeff_subst_range hG0, Finset.sum_eq_single 0]
      · simp [coeff_one]
      · intro b _ hb; simp [coeff_one, hb]
      · intro h; simp at h
    dsimp [T2]; rw [subst_add hGs, h1s, hB_subst]
  have hA2_eq : A2 = T2 := by
    have hsub := hA2_subst.trans hT2_subst.symm
    ext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hc := congrArg (coeff n) hsub
      rw [coeff_subst_range hG0, coeff_subst_range hG0, sum_range_succ, sum_range_succ] at hc
      have hpre : ∑ k ∈ range n, coeff k A2 * coeff n (G ^ k) =
          ∑ k ∈ range n, coeff k T2 * coeff n (G ^ k) :=
        sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk)]
      have hGn : coeff n (G ^ n) = 1 := by
        rw [show G = X * (1 + X) by dsimp [G]; ring, mul_pow, coeff_X_pow_mul', if_pos le_rfl,
          Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow]; simp
      rw [hpre, hGn, mul_one, mul_one] at hc
      exact add_left_cancel hc
  have hc := congrArg (coeff m) hA2_eq
  rw [← Int.odd_iff, ← ZMod.intCast_eq_one_iff_odd]
  change coeff m A2 = 1 ↔ _
  rw [hc, map_add, coeff_one]
  simp only [B, coeff_mk]
  rcases m with _ | r
  · simp [show ¬ ∃ j : ℕ, 0 = 2 ^ j by rintro ⟨j, hj⟩; have := Nat.one_le_pow j 2 (by decide); omega]
  · simp

end OMA.P_oeis_a157308

theorem OMA.solution : type_of% @OMA.S_oeis_a157308.main := OMA.P_oeis_a157308.prove_main
