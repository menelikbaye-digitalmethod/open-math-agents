import OMAStatements.S_mo_453695
import Mathlib

namespace OMA.S_mo_453695

open Finset PowerSeries

lemma cI_coeff (n : ℕ) : coeff n catalanInt = (catalan n : ℤ) := by
  simp [catalanInt, coeff_map, catalanSeries_coeff]

lemma cI_eq : catalanInt = 1 + X * catalanInt ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X] at h
  change catalanInt ^ 2 * X + 1 = catalanInt at h
  linear_combination -h

lemma lemA (j e : ℕ) :
    coeff e (catalanInt ^ (j + 1)) =
      ∑ d ∈ range (e + 1), (Nat.choose (j + d) j : ℤ) * coeff (e - d) (catalanInt ^ d) := by
  set C := catalanInt with hCdef
  set y : PowerSeries ℤ := X * C with hydef
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [hydef])
  have hval : (mk fun n => Nat.choose (j + n) j : PowerSeries ℤ) * (1 - X) ^ (j + 1) = 1 := by
    rw [← mk_one_pow_eq_mk_choose_add, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow]
  have h1 := congrArg (PowerSeries.substAlgHom (R := ℤ) hy) hval
  simp only [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h1
  have hCy : C * (1 - y) = 1 := by
    rw [hydef]
    have := cI_eq
    calc C * (1 - X * C) = C - X * C ^ 2 := by ring
      _ = 1 := by
        have : C = 1 + X * C ^ 2 := cI_eq
        linear_combination this
  have h2 : C ^ (j + 1) * (1 - y) ^ (j + 1) = 1 := by rw [← mul_pow, hCy, one_pow]
  have h3 : (subst y (mk fun n => Nat.choose (j + n) j : PowerSeries ℤ) : PowerSeries ℤ) = C ^ (j + 1) := by
    have h1' : subst y (mk fun n => Nat.choose (j + n) j : PowerSeries ℤ) * (1 - y) ^ (j + 1) = 1 := by
      simpa [hydef] using h1
    calc _ = subst y (mk fun n => Nat.choose (j + n) j : PowerSeries ℤ) * (C ^ (j + 1) * (1 - y) ^ (j + 1)) := by
            rw [h2, mul_one]
      _ = C ^ (j + 1) * (subst y (mk fun n => Nat.choose (j + n) j : PowerSeries ℤ) * (1 - y) ^ (j + 1)) := by ring
      _ = C ^ (j + 1) := by rw [h1', mul_one]
  rw [← h3, coeff_subst' hy]
  rw [finsum_eq_sum_of_support_subset _ (s := range (e + 1))]
  · apply Finset.sum_congr rfl
    intro d hd
    have hde : d ≤ e := by simpa [Nat.lt_succ_iff] using hd
    simp only [coeff_mk, smul_eq_mul, hydef, mul_pow, coeff_X_pow_mul', if_pos hde]
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hd
    have : e < d := by omega
    simp only [hydef, mul_pow, coeff_X_pow_mul']
    rw [if_neg (by omega)]
    simp

end OMA.S_mo_453695

theorem OMA.solution : type_of% @OMA.S_mo_453695.main := by
  intro L ⟨hd, hr⟩
  have c0 : ∀ k : ℕ, PowerSeries.coeff 0 (OMA.S_mo_453695.catalanInt ^ k) = 1 := by
    intro k
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    have := OMA.S_mo_453695.cI_coeff 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    rw [this]; simp
  have key : ∀ m j, j ≤ m → (L m j : ℤ) = PowerSeries.coeff (m - j) (OMA.S_mo_453695.catalanInt ^ (j + 1)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with h | h
      · subst h
        rw [Nat.sub_self, c0, hd]; simp
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + j + 1 := ⟨m - j - 1, by omega⟩
        rw [hr n j]
        push_cast
        have e1 : n + j + 1 - j = n + 1 := by omega
        rw [e1, OMA.S_mo_453695.lemA j (n + 1)]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, pow_zero, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), mul_zero, add_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.zero_add]
        rw [if_neg (by omega), add_zero]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p ≤ n := by simpa [Nat.lt_succ_iff] using hp
        rw [ih n (by omega) p hp']
        have e2 : n + 1 - (p + 1) = n - p := by omega
        rw [e2]
        have e3 : Nat.choose (j + (p + 1)) j = Nat.choose (j + p + 1) (p + 1) := by
          rw [← add_assoc, add_assoc j p 1]; exact Nat.choose_symm_add
        rw [e3]
  have part1 : ∀ n j : ℕ, (L (n + j) j : ℤ) = PowerSeries.coeff n (OMA.S_mo_453695.catalanInt ^ (j + 1)) := by
    intro n j
    rw [key _ _ (by omega)]
    congr 2
    omega
  refine ⟨part1, ?_⟩
  intro n
  have h0 := OMA.S_mo_453695.lemA 0 (n + 1)
  rw [pow_one, OMA.S_mo_453695.cI_coeff, Finset.sum_range_succ'] at h0
  simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, PowerSeries.coeff_one,
    if_neg (Nat.succ_ne_zero n), add_zero, Nat.add_sub_add_right] at h0
  have : ((∑ j ∈ Finset.range (n + 1), L n j : ℕ) : ℤ) = (catalan (n + 1) : ℤ) := by
    rw [h0]
    push_cast
    rw [add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    rw [key n j hj']
  exact_mod_cast this
