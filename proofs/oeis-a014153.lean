import OMAStatements.S_oeis_a014153
import Mathlib

open OMA.S_oeis_a014153 PowerSeries PowerSeries.WithPiTopology

/-- Partitions into parts `≤ k`: the generating function is the inverse of the finite product. -/
theorem OMA.a014153_G (k : ℕ) :
    PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun i => i ≤ k)).card : ℚ)) *
      ∏ i ∈ Finset.range k, (1 - X ^ (i + 1) : ℚ⟦X⟧) = 1 := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℚ (fun i => i ≤ k)
  have h2 : HasProd (fun i => if i + 1 ≤ k then ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * j) else 1)
      (∏ i ∈ Finset.range k, (if i + 1 ≤ k then ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * j) else 1)) :=
    hasProd_prod_of_ne_finset_one (fun b hb => by
      rw [if_neg]
      have := Finset.mem_range.not.mp hb
      omega)
  rw [h.unique h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
  simp_rw [pow_mul]
  exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

theorem OMA.a014153_D : PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) * (1 - X) ^ 2 = (1 : ℚ⟦X⟧) := by
  have e : PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) * (1 - X) ^ 2 =
      PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) - PowerSeries.C (2 : ℚ) * (PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) * X ^ 1)
        + PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) * X ^ 2 := by
    rw [show (PowerSeries.C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat PowerSeries.C 2]
    ring
  rw [e]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
  match n with
  | 0 => simp
  | 1 => simp; norm_num
  | (m + 2) =>
    have c1 : (1 : ℕ) ≤ m + 2 := by omega
    have c2 : (2 : ℕ) ≤ m + 2 := by omega
    have t0 : ¬ (m + 2 = 0) := by omega
    simp only [c1, c2, t0, if_true, if_false]
    have s1 : ((m + 2 - 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by
      rw [show m + 2 - 1 = m + 1 by omega]; push_cast; ring
    have s2 : ((m + 2 - 2 : ℕ) : ℚ) = (m : ℚ) := by
      rw [show m + 2 - 2 = m by omega]
    rw [s1, s2]
    push_cast
    ring

theorem OMA.a014153_a (k : ℕ) : a k =
    ∑ i ∈ Finset.range (k + 1), ((i : ℚ) + 1) * (Fintype.card (Nat.Partition (k - i)) : ℚ) := by
  have hG := OMA.a014153_G k
  have hD := OMA.a014153_D
  have hP : (PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) *
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun i => i ≤ k)).card : ℚ))) *
        ((1 - X) ^ 2 * ∏ i ∈ Finset.range k, (1 - X ^ (i + 1) : ℚ⟦X⟧)) = 1 := by
    calc _ = (PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1)) * (1 - X) ^ 2) *
        (PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun i => i ≤ k)).card : ℚ)) *
          ∏ i ∈ Finset.range k, (1 - X ^ (i + 1) : ℚ⟦X⟧)) := by ring
      _ = 1 := by rw [hD, hG, mul_one]
  have hc : constantCoeff ((1 - X) ^ 2 * ∏ i ∈ Finset.range k, (1 - X ^ (i + 1) : ℚ⟦X⟧)) ≠ 0 := by
    intro h0
    have h1 := congrArg constantCoeff hP
    rw [map_mul, h0, mul_zero] at h1
    simp at h1
  unfold a
  rw [(PowerSeries.inv_eq_iff_mul_eq_one hc).mpr hP, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (PowerSeries.mk (fun j : ℕ => ((j : ℚ) + 1))) *
      coeff j (PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun i => i ≤ k)).card : ℚ)))) k]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_mk, coeff_mk]
  congr 2
  rw [← Finset.card_univ]
  congr 1
  unfold Nat.Partition.restricted
  apply Finset.filter_true_of_mem
  intro p _ j hj
  have := Nat.Partition.le_of_mem_parts hj
  omega

theorem OMA.a014153_inner (i : ℕ) (z : ℤ) :
    ∑ j ∈ Finset.range (2 + 1), OMA.S_oeis_a014153.s 2 j * OMA.S_oeis_a014153.C i j * z = (i : ℤ) * z := by
  have h0 : Nat.stirlingFirst 2 0 = 0 := by decide
  have h1 : Nat.stirlingFirst 2 1 = 1 := by decide
  have h2 : Nat.stirlingFirst 2 2 = 1 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.S_oeis_a014153.s, OMA.S_oeis_a014153.C,
    Nat.multichoose_one, Nat.multichoose_two, h0, h1, h2]
  push_cast
  ring

theorem OMA.a014153_peel (F : ℕ → ℤ) (k : ℕ) : ∑ i ∈ Finset.range (k + 3 + 1), F i =
    ∑ i ∈ Finset.range (k + 1), F (i + 1) + F 0 + F (k + 2) + F (k + 3) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']

theorem OMA.a014153_tZ (k : ℕ) : t 2 (k + 3) =
    ∑ i ∈ Finset.range (k + 1), ((i : ℤ) + 1) * (Fintype.card (Nat.Partition (k - i)) : ℤ) := by
  unfold t
  simp only [OMA.a014153_inner]
  rw [OMA.a014153_peel]
  have z1 : OMA.S_oeis_a014153.p (((k + 3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - ((k + 2 : ℕ) : ℤ)) = 0 := by
    unfold OMA.S_oeis_a014153.p
    rw [if_pos (by push_cast; omega)]
  have z2 : OMA.S_oeis_a014153.p (((k + 3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - ((k + 3 : ℕ) : ℤ)) = 0 := by
    unfold OMA.S_oeis_a014153.p
    rw [if_pos (by push_cast; omega)]
  rw [z1, z2]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold OMA.S_oeis_a014153.p
  rw [if_neg (by push_cast; omega)]
  have e : (((k + 3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)).toNat = k - i := by omega
  rw [e]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a014153.main := by
  intro k
  rw [OMA.a014153_a, OMA.a014153_tZ]
  push_cast
  rfl
