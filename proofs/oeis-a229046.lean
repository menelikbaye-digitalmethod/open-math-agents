import OMAStatements.S_oeis_a229046
import Mathlib
open Finset Nat

namespace OMA.S_oeis_a229046.Proof

private def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stirling2 n (k + 1) + stirling2 n k

private lemma stirling2_eq_zero_of_lt : ∀ n k : ℕ, n < k → stirling2 n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [stirling2]
    rw [stirling2_eq_zero_of_lt n (k + 1) (by omega), stirling2_eq_zero_of_lt n k (by omega)]
    ring

private lemma stirling2_self : ∀ n : ℕ, stirling2 n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [stirling2, stirling2_eq_zero_of_lt n (n + 1) (by omega), stirling2_self n]
    ring

private lemma stirling2_one : ∀ n : ℕ, 1 ≤ n → stirling2 n 1 = 1
  | 0, h => by omega
  | 1, _ => rfl
  | n + 2, _ => by
    have ih := stirling2_one (n + 1) (by omega)
    have h0 : stirling2 (n + 1) 0 = 0 := rfl
    show 1 * stirling2 (n + 1) 1 + stirling2 (n + 1) 0 = 1
    omega

private lemma powerSeries_inv_eq_of_mul_eq_one {u v : PowerSeries ℚ} (h : u * v = 1) :
    u⁻¹ = v := by
  have hc : PowerSeries.constantCoeff u ≠ 0 := by
    intro h0
    have h1 := congrArg PowerSeries.constantCoeff h
    simp [map_mul, h0] at h1
  have hu : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hc)
  calc
    u⁻¹ = u⁻¹ * (u * v) := by rw [h, mul_one]
    _ = (u⁻¹ * u) * v := by ring
    _ = 1 * v := by rw [PowerSeries.inv_mul_cancel u hc]
    _ = v := one_mul v

private lemma inv_one_add_smul_X (c : ℚ) :
    (1 + c • PowerSeries.X : PowerSeries ℚ)⁻¹ = PowerSeries.mk (fun n => (-c) ^ n) := by
  apply powerSeries_inv_eq_of_mul_eq_one
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_X]
  | succ n =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← add_sum_erase _ _ (mem_range.mpr (zero_lt_succ _))]
    have hmem1 : 1 ∈ (range (n + 2)).erase 0 := by simp
    rw [← add_sum_erase _ _ hmem1]
    have hrest : ∑ x ∈ ((range (n + 2)).erase 0).erase 1,
        PowerSeries.coeff x (1 + c • PowerSeries.X : PowerSeries ℚ) *
          PowerSeries.coeff (n + 1 - x) (PowerSeries.mk (fun m => (-c) ^ m)) = 0 := by
      apply sum_eq_zero
      intro x hx
      have hx0 : x ≠ 0 := (mem_erase.mp (mem_erase.mp hx).2).1
      have hx1 : x ≠ 1 := (mem_erase.mp hx).1
      simp [PowerSeries.coeff_X, PowerSeries.coeff_one, hx0, hx1]
    rw [hrest, add_zero]
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, map_smul, smul_eq_mul,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, mul_one,
      Nat.sub_zero, Nat.add_sub_cancel, PowerSeries.coeff_mk, Nat.succ_ne_zero]
    rw [pow_succ]; ring

private lemma inv_one_add_X_pow (m : ℕ) :
    ((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (m + 1) =
      PowerSeries.mk (fun r => (-1 : ℚ) ^ r * (choose (m + r) m : ℚ)) := by
  induction m with
  | zero =>
    rw [pow_one]
    have h1 := inv_one_add_smul_X 1
    simpa using h1
  | succ m ih =>
    rw [pow_succ, ih]
    have h1 : (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ = PowerSeries.mk (fun r => (-1 : ℚ) ^ r) := by
      simpa using inv_one_add_smul_X 1
    rw [h1]
    ext r
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [PowerSeries.coeff_mk]
    have hsign : ∀ j ∈ range (r + 1),
        (-1 : ℚ) ^ j * (choose (m + j) m : ℚ) * (-1 : ℚ) ^ (r - j) =
        (-1 : ℚ) ^ r * (choose (m + j) m : ℚ) := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc
        (-1 : ℚ) ^ j * (choose (m + j) m : ℚ) * (-1 : ℚ) ^ (r - j)
            = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (r - j)) * (choose (m + j) m : ℚ) := by ring
        _ = (-1 : ℚ) ^ (j + (r - j)) * (choose (m + j) m : ℚ) := by rw [← pow_add]
        _ = (-1 : ℚ) ^ r * (choose (m + j) m : ℚ) := by rw [add_sub_of_le hjr]
    rw [sum_congr rfl hsign, ← mul_sum]
    congr 1
    norm_cast
    clear hsign
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [sum_range_succ, ihr]
      have h1' : m + 1 + (r + 1) = (m + 1 + r) + 1 := by omega
      have h2' : m + (r + 1) = m + 1 + r := by omega
      rw [h1', h2', choose_succ_succ, add_comm]

private lemma inv_prod_one_add_kx (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (1 + (k : ℚ) • PowerSeries.X : PowerSeries ℚ))⁻¹ =
      PowerSeries.mk (fun r => (-1 : ℚ) ^ r * (stirling2 (r + m) m : ℚ)) := by
  apply powerSeries_inv_eq_of_mul_eq_one
  induction m with
  | zero =>
    ext r
    simp only [Finset.Icc_eq_empty (by decide : ¬ (1 ≤ 0)), prod_empty, one_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases r with
    | zero => simp [stirling2]
    | succ r => simp [stirling2]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, prod_insert (by simp), mul_comm (1 + ((m + 1 : ℕ) : ℚ) • PowerSeries.X), mul_assoc]
    have hstep : (1 + ((m + 1 : ℕ) : ℚ) • PowerSeries.X : PowerSeries ℚ) *
        PowerSeries.mk (fun r => (-1 : ℚ) ^ r * (stirling2 (r + (m + 1)) (m + 1) : ℚ)) =
        PowerSeries.mk (fun r => (-1 : ℚ) ^ r * (stirling2 (r + m) m : ℚ)) := by
      ext r
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
      cases r with
      | zero =>
        simp [PowerSeries.coeff_X, stirling2_self]
      | succ r =>
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [← add_sum_erase _ _ (mem_range.mpr (zero_lt_succ _))]
        have hmem1 : 1 ∈ (range (r + 2)).erase 0 := by simp
        rw [← add_sum_erase _ _ hmem1]
        have hrest : ∑ x ∈ ((range (r + 2)).erase 0).erase 1,
            PowerSeries.coeff x (1 + ((m + 1 : ℕ) : ℚ) • PowerSeries.X : PowerSeries ℚ) *
              PowerSeries.coeff (r + 1 - x)
                (PowerSeries.mk (fun t => (-1 : ℚ) ^ t * (stirling2 (t + (m + 1)) (m + 1) : ℚ))) = 0 := by
          apply sum_eq_zero
          intro x hx
          have hx0 : x ≠ 0 := (mem_erase.mp (mem_erase.mp hx).2).1
          have hx1 : x ≠ 1 := (mem_erase.mp hx).1
          simp [PowerSeries.coeff_X, PowerSeries.coeff_one, hx0, hx1]
        rw [hrest, add_zero]
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, map_smul, smul_eq_mul,
          ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, mul_one,
          Nat.sub_zero, Nat.add_sub_cancel, PowerSeries.coeff_mk]
        have hst : stirling2 (r + 1 + (m + 1)) (m + 1) =
            (m + 1) * stirling2 (r + (m + 1)) (m + 1) + stirling2 (r + (m + 1)) m := by
          rw [show r + 1 + (m + 1) = (r + (m + 1)) + 1 by omega]
          rfl
        rw [hst]
        have hidx : r + (m + 1) = r + 1 + m := by omega
        rw [hidx]
        push_cast
        ring
    rw [hstep, ih]

private lemma sum_stirling2_eq : ∀ P k : ℕ,
    (∑ m ∈ Finset.Icc k P, (-1 : ℚ) ^ (P - m) * (choose m k : ℚ) *
      (m.factorial : ℚ) * (stirling2 P m : ℚ)) =
    (k.factorial : ℚ) * (stirling2 (P + 1) (k + 1) : ℚ)
  | 0, k => by
    cases k with
    | zero => simp [stirling2]
    | succ k =>
      rw [Finset.Icc_eq_empty (by omega), sum_empty,
        stirling2_eq_zero_of_lt (0 + 1) (k + 1 + 1) (by omega)]
      simp
  | P + 1, k => by
    -- Extend sum to Finset.range (P + 2) using choose m k = 0 for m < k
    have ext_sum : ∀ Q,
        ∑ m ∈ Finset.Icc k Q, (-1 : ℚ) ^ (Q - m) * (choose m k : ℚ) *
          (m.factorial : ℚ) * (stirling2 Q m : ℚ) =
        ∑ m ∈ range (Q + 1), (-1 : ℚ) ^ (Q - m) * (choose m k : ℚ) *
          (m.factorial : ℚ) * (stirling2 Q m : ℚ) := by
      intro Q
      apply sum_subset
      · intro m hm; simp only [mem_Icc] at hm; simp only [mem_range]; omega
      · intro m hm hnot
        simp only [mem_range] at hm
        simp only [mem_Icc, not_and_or, not_le] at hnot
        have hlt : m < k := by omega
        rw [choose_eq_zero_of_lt hlt]
        simp
    rw [ext_sum (P + 1)]
    rw [sum_range_succ']
    have hs0 : stirling2 (P + 1) 0 = 0 := rfl
    simp only [hs0, cast_zero, mul_zero, add_zero]
    -- Expand stirling2 (P + 1) (m + 1) = (m + 1) * stirling2 P (m + 1) + stirling2 P m
    have hsplit : ∑ m ∈ range (P + 1),
        (-1 : ℚ) ^ (P + 1 - (m + 1)) * (choose (m + 1) k : ℚ) *
          ((m + 1).factorial : ℚ) * (stirling2 (P + 1) (m + 1) : ℚ) =
      (∑ m ∈ range (P + 1),
        (-1 : ℚ) ^ (P - m) * (choose (m + 1) k : ℚ) * ((m + 1).factorial : ℚ) *
          (((m + 1 : ℕ) : ℚ) * (stirling2 P (m + 1) : ℚ))) +
      (∑ m ∈ range (P + 1),
        (-1 : ℚ) ^ (P - m) * (choose (m + 1) k : ℚ) * ((m + 1).factorial : ℚ) *
          (stirling2 P m : ℚ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      simp only [Nat.add_sub_add_right, stirling2]
      push_cast; ring
    rw [hsplit]
    -- Reindex the first sum by j = m + 1 over Finset.range (P + 1) (since stirling2 P (P+1) = 0 and j=0 has factor 0)
    have hfirst : ∑ m ∈ range (P + 1),
        (-1 : ℚ) ^ (P - m) * (choose (m + 1) k : ℚ) * ((m + 1).factorial : ℚ) *
          (((m + 1 : ℕ) : ℚ) * (stirling2 P (m + 1) : ℚ)) =
      ∑ m ∈ range (P + 1),
        -((-1 : ℚ) ^ (P - m) * (choose m k : ℚ) * (m.factorial : ℚ) *
          ((m : ℚ) * (stirling2 P m : ℚ))) := by
      have h1 : ∑ m ∈ range (P + 1),
          (-1 : ℚ) ^ (P - m) * (choose (m + 1) k : ℚ) * ((m + 1).factorial : ℚ) *
            (((m + 1 : ℕ) : ℚ) * (stirling2 P (m + 1) : ℚ)) =
        ∑ m ∈ range P,
          (-1 : ℚ) ^ (P - m) * (choose (m + 1) k : ℚ) * ((m + 1).factorial : ℚ) *
            (((m + 1 : ℕ) : ℚ) * (stirling2 P (m + 1) : ℚ)) := by
        rw [sum_range_succ, stirling2_eq_zero_of_lt P (P + 1) (by omega)]
        simp
      rw [h1]
      symm
      rw [sum_range_succ']
      simp only [cast_zero, zero_mul, mul_zero, neg_zero, add_zero]
      apply sum_congr rfl
      intro m hm
      have hmp : m < P := mem_range.mp hm
      have hexp : P - m = (P - (m + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hfirst, ← sum_add_distrib]
    cases k with
    | zero =>
      have hcomb : ∀ m ∈ range (P + 1),
          -((-1 : ℚ) ^ (P - m) * (choose m 0 : ℚ) * (m.factorial : ℚ) * ((m : ℚ) * (stirling2 P m : ℚ))) +
          (-1 : ℚ) ^ (P - m) * (choose (m + 1) 0 : ℚ) * ((m + 1).factorial : ℚ) * (stirling2 P m : ℚ) =
          (-1 : ℚ) ^ (P - m) * (choose m 0 : ℚ) * (m.factorial : ℚ) * (stirling2 P m : ℚ) := by
        intro m _
        simp only [choose_zero_right, factorial_succ]
        push_cast; ring
      rw [sum_congr rfl hcomb, ← ext_sum P, sum_stirling2_eq P 0]
      simp only [factorial_zero, cast_one, one_mul, stirling2]
      push_cast; ring
    | succ k =>
      have hcomb : ∀ m ∈ range (P + 1),
          -((-1 : ℚ) ^ (P - m) * (choose m (k + 1) : ℚ) * (m.factorial : ℚ) *
              ((m : ℚ) * (stirling2 P m : ℚ))) +
          (-1 : ℚ) ^ (P - m) * (choose (m + 1) (k + 1) : ℚ) * ((m + 1).factorial : ℚ) *
              (stirling2 P m : ℚ) =
          ((k + 2 : ℕ) : ℚ) * ((-1 : ℚ) ^ (P - m) * (choose m (k + 1) : ℚ) * (m.factorial : ℚ) *
              (stirling2 P m : ℚ)) +
          ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (P - m) * (choose m k : ℚ) * (m.factorial : ℚ) *
              (stirling2 P m : ℚ)) := by
        intro m _
        have hch1 : (choose (m + 1) (k + 1) : ℚ) = (choose m (k + 1) : ℚ) + (choose m k : ℚ) := by
          have h := choose_succ_succ m k
          rw [add_comm] at h
          exact_mod_cast h
        have hch2 : ((m + 1 : ℕ) : ℚ) * (choose m k : ℚ) =
            ((k + 1 : ℕ) : ℚ) * (choose (m + 1) (k + 1) : ℚ) := by
          have h := add_one_mul_choose_eq m k
          rw [mul_comm (choose (m + 1) (k + 1))] at h
          exact_mod_cast h
        rw [factorial_succ]
        push_cast
        have hident : ((m + 1 : ℚ) * (choose (m + 1) (k + 1) : ℚ) - (m : ℚ) * (choose m (k + 1) : ℚ)) =
            ((k : ℚ) + 2) * (choose m (k + 1) : ℚ) + ((k : ℚ) + 1) * (choose m k : ℚ) := by
          push_cast at hch1 hch2
          linear_combination ((m : ℚ) + 1 + (k : ℚ) + 1) * hch1 + hch2
        calc
          -((-1 : ℚ) ^ (P - m) * (choose m (k + 1) : ℚ) * (m.factorial : ℚ) *
              ((m : ℚ) * (stirling2 P m : ℚ))) +
            (-1 : ℚ) ^ (P - m) * (choose (m + 1) (k + 1) : ℚ) *
              (((m : ℚ) + 1) * (m.factorial : ℚ)) * (stirling2 P m : ℚ)
              = (-1 : ℚ) ^ (P - m) * (m.factorial : ℚ) * (stirling2 P m : ℚ) *
                  (((m : ℚ) + 1) * (choose (m + 1) (k + 1) : ℚ) -
                    (m : ℚ) * (choose m (k + 1) : ℚ)) := by ring
          _ = (-1 : ℚ) ^ (P - m) * (m.factorial : ℚ) * (stirling2 P m : ℚ) *
                  (((k : ℚ) + 2) * (choose m (k + 1) : ℚ) +
                    ((k : ℚ) + 1) * (choose m k : ℚ)) := by rw [hident]
          _ = ((k : ℚ) + 2) * ((-1 : ℚ) ^ (P - m) * (choose m (k + 1) : ℚ) *
                (m.factorial : ℚ) * (stirling2 P m : ℚ)) +
              ((k : ℚ) + 1) * ((-1 : ℚ) ^ (P - m) * (choose m k : ℚ) *
                (m.factorial : ℚ) * (stirling2 P m : ℚ)) := by ring
      rw [sum_congr rfl hcomb, sum_add_distrib, ← mul_sum, ← mul_sum]
      have ext_sum' : ∀ j,
          ∑ m ∈ range (P + 1), (-1 : ℚ) ^ (P - m) * (choose m j : ℚ) *
            (m.factorial : ℚ) * (stirling2 P m : ℚ) =
          ∑ m ∈ Finset.Icc j P, (-1 : ℚ) ^ (P - m) * (choose m j : ℚ) *
            (m.factorial : ℚ) * (stirling2 P m : ℚ) := by
        intro j
        symm
        apply sum_subset
        · intro m hm; simp only [mem_Icc] at hm; simp only [mem_range]; omega
        · intro m hm hnot
          simp only [mem_range] at hm
          simp only [mem_Icc, not_and_or, not_le] at hnot
          rw [choose_eq_zero_of_lt (by omega)]; simp
      rw [ext_sum' (k + 1), ext_sum' k, sum_stirling2_eq P (k + 1), sum_stirling2_eq P k]
      simp only [stirling2, factorial_succ]
      push_cast; ring

private lemma coeff_one_add_X_pow (m t : ℕ) :
    PowerSeries.coeff t ((1 + PowerSeries.X : PowerSeries ℚ) ^ m) = (choose m t : ℚ) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, map_sum]
  rw [sum_eq_single t]
  · rw [mul_comm, show (choose m t : PowerSeries ℚ) = PowerSeries.C (choose m t : ℚ) by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
  · intro b _ hbt
    rw [mul_comm, show (choose m b : PowerSeries ℚ) = PowerSeries.C (choose m b : ℚ) by simp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hbt.symm, mul_zero]
  · intro ht
    have hlt : m < t := by simp only [mem_range] at ht; omega
    rw [choose_eq_zero_of_lt hlt]; simp

private lemma a_eq_stirling2 (n : ℕ) :
    a n = ∑ k ∈ range (n / 2 + 1),
      ((k.factorial * stirling2 (n - k + 1) (k + 1) : ℕ) : ℚ) := by
  unfold a
  have hterm : ∀ m ∈ range (n + 1),
      PowerSeries.coeff n (termGF m) =
        ∑ j ∈ range (n - m + 1),
          (-1 : ℚ) ^ (n - m - j) * (choose m j : ℚ) * (m.factorial : ℚ) *
            (stirling2 (n - j) m : ℚ) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    unfold termGF
    rw [inv_prod_one_add_kx m, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc,
      PowerSeries.coeff_X_pow_mul']
    rw [if_pos hmn, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjn : j ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_one_add_X_pow m j, PowerSeries.coeff_mk]
    have hidx : n - m - j + m = n - j := by omega
    rw [hidx]
    ring
  rw [sum_congr rfl hterm]
  -- Swap sums over m and j (both inside range (n + 1))
  have hpad : ∀ m ∈ range (n + 1),
      ∑ j ∈ range (n - m + 1),
        (-1 : ℚ) ^ (n - m - j) * (choose m j : ℚ) * (m.factorial : ℚ) * (stirling2 (n - j) m : ℚ) =
      ∑ j ∈ range (n / 2 + 1),
        if j ≤ m ∧ m ≤ n - j then
          (-1 : ℚ) ^ (n - j - m) * (choose m j : ℚ) * (m.factorial : ℚ) * (stirling2 (n - j) m : ℚ)
        else 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← sum_filter]
    have hfilt : (range (n / 2 + 1)).filter (fun j => j ≤ m ∧ m ≤ n - j) =
        (range (n - m + 1)).filter (fun j => j ≤ m) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hfilt]
    have hsub : ∑ j ∈ (range (n - m + 1)).filter (fun j => j ≤ m),
        (-1 : ℚ) ^ (n - j - m) * (choose m j : ℚ) * (m.factorial : ℚ) * (stirling2 (n - j) m : ℚ) =
      ∑ j ∈ range (n - m + 1),
        (-1 : ℚ) ^ (n - m - j) * (choose m j : ℚ) * (m.factorial : ℚ) * (stirling2 (n - j) m : ℚ) := by
      have hcongr : ∑ j ∈ (range (n - m + 1)).filter (fun j => j ≤ m),
          (-1 : ℚ) ^ (n - j - m) * (choose m j : ℚ) * (m.factorial : ℚ) * (stirling2 (n - j) m : ℚ) =
        ∑ j ∈ (range (n - m + 1)).filter (fun j => j ≤ m),
          (-1 : ℚ) ^ (n - m - j) * (choose m j : ℚ) * (m.factorial : ℚ) * (stirling2 (n - j) m : ℚ) := by
        apply sum_congr rfl
        intro j _
        rw [show n - j - m = n - m - j by omega]
      rw [hcongr]
      apply sum_subset (filter_subset _ _)
      intro j hj hnot
      simp only [mem_filter, hj, true_and, not_le] at hnot
      rw [choose_eq_zero_of_lt hnot]; simp
    exact hsub.symm
  rw [sum_congr rfl hpad, sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← sum_filter]
  have hIcc : (range (n + 1)).filter (fun m => j ≤ m ∧ m ≤ n - j) = Finset.Icc j (n - j) := by
    ext m; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hIcc, sum_stirling2_eq (n - j) j]
  push_cast; rfl

private lemma sum_bala_inner : ∀ N k : ℕ,
    (∑ m ∈ range (k + 1), (-1 : ℚ) ^ (k - m) * (choose k m : ℚ) * ((m + 1 : ℚ) ^ N)) =
      (k.factorial : ℚ) * (stirling2 (N + 1) (k + 1) : ℚ)
  | 0, k => by
    cases k with
    | zero => simp [stirling2]
    | succ k =>
      have hbin : ∑ m ∈ range (k + 2), (-1 : ℚ) ^ (k + 1 - m) * (choose (k + 1) m : ℚ) = 0 := by
        have h := add_pow (1 : ℚ) (-1 : ℚ) (k + 1)
        simp only [add_neg_cancel, zero_pow (succ_ne_zero k), one_pow, one_mul] at h
        exact h.symm
      simp only [pow_zero, mul_one, stirling2_eq_zero_of_lt (0 + 1) (k + 1 + 1) (by omega),
        cast_zero, mul_zero]
      exact hbin
  | N + 1, k => by
    cases k with
    | zero =>
      simp only [sum_range_one, sub_self, pow_zero, choose_self, cast_one,
        one_mul, cast_zero, zero_add, one_pow, factorial_zero]
      rw [stirling2_one (N + 2) (by omega)]
      norm_num
    | succ k =>
      have hdecomp : ∀ m ∈ range (k + 2),
          (-1 : ℚ) ^ (k + 1 - m) * (choose (k + 1) m : ℚ) * (m + 1 : ℚ) ^ (N + 1) =
          ((k + 2 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k + 1 - m) * (choose (k + 1) m : ℚ) * (m + 1 : ℚ) ^ N) +
          (if m ≤ k then
            ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k - m) * (choose k m : ℚ) * (m + 1 : ℚ) ^ N)
          else 0) := by
        intro m hm
        have hmk1 : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        by_cases hmk : m ≤ k
        · rw [if_pos hmk]
          have hch : ((k + 1 - m : ℕ) : ℚ) * (choose (k + 1) m : ℚ) =
              ((k + 1 : ℕ) : ℚ) * (choose k m : ℚ) := by
            have h2 : (k + 1 - m) * choose (k + 1) m = (k + 1) * choose k m := by
              have h1 := add_one_mul_choose_eq k (k - m)
              rw [choose_symm hmk, show k - m + 1 = k + 1 - m by omega,
                choose_symm hmk1, mul_comm (choose (k + 1) m)] at h1
              exact h1.symm
            exact_mod_cast h2
          have hexp : k + 1 - m = (k - m) + 1 := by omega
          rw [hexp, pow_succ (-1 : ℚ) (k - m)]
          have hsub : ((k + 1 - m : ℕ) : ℚ) = (k : ℚ) + 1 - (m : ℚ) := by
            rw [cast_sub hmk1]; push_cast; ring
          rw [hsub] at hch
          push_cast at hch ⊢
          rw [pow_succ (m + 1 : ℚ) N]
          linear_combination ((-1 : ℚ) ^ (k - m) * (m + 1 : ℚ) ^ N) * hch
        · rw [if_neg hmk]
          have hmeq : m = k + 1 := by omega
          subst hmeq
          simp only [sub_self, pow_zero, one_mul, choose_self, cast_one, add_zero]
          push_cast; rw [pow_succ]; ring
      rw [sum_congr rfl hdecomp, sum_add_distrib, ← mul_sum]
      have h2 : ∑ m ∈ range (k + 2),
          (if m ≤ k then ((k + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (k - m) * (choose k m : ℚ) * (m + 1 : ℚ) ^ N) else 0) =
        ((k + 1 : ℕ) : ℚ) * ∑ m ∈ range (k + 1),
          (-1 : ℚ) ^ (k - m) * (choose k m : ℚ) * (m + 1 : ℚ) ^ N := by
        rw [sum_range_succ, if_neg (by omega), add_zero, mul_sum]
        apply sum_congr rfl
        intro m hm
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      rw [h2, sum_bala_inner N (k + 1), sum_bala_inner N k]
      simp only [stirling2, factorial_succ]
      push_cast; ring

private lemma a_eq_aBala (n : ℕ) : a n = aBala n := by
  rw [a_eq_stirling2]
  unfold aBala
  have hterm : ∀ m ∈ range (n + 1),
      PowerSeries.coeff n (balaTermGF m) =
        ∑ r ∈ range (n - m + 1),
          (-1 : ℚ) ^ r * (choose (m + r) m : ℚ) * ((m + 1 : ℚ) ^ (n - m - r)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    unfold balaTermGF
    have hrew : (1 + PowerSeries.X : PowerSeries ℚ)⁻¹ *
        (1 - ((m + 1 : ℕ) : ℚ) • PowerSeries.X : PowerSeries ℚ)⁻¹ *
        (PowerSeries.X * (1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ m =
      PowerSeries.X ^ m * (((1 + PowerSeries.X : PowerSeries ℚ)⁻¹) ^ (m + 1) *
        (1 + (-((m + 1 : ℕ) : ℚ)) • PowerSeries.X : PowerSeries ℚ)⁻¹) := by
      rw [mul_pow, pow_succ]
      have hneg : (1 - ((m + 1 : ℕ) : ℚ) • PowerSeries.X : PowerSeries ℚ) =
          1 + (-((m + 1 : ℕ) : ℚ)) • PowerSeries.X := by
        rw [neg_smul, sub_eq_add_neg]
      rw [hneg]; ring
    rw [hrew, PowerSeries.coeff_X_pow_mul', if_pos hmn, inv_one_add_X_pow m,
      inv_one_add_smul_X (-((m + 1 : ℕ) : ℚ)), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro r _
    simp only [PowerSeries.coeff_mk, neg_neg]
    push_cast; ring
  rw [sum_congr rfl hterm]
  -- Reindex (m, r) with m + r ≤ n to (k = m + r, m ≤ k)
  have hswap : ∑ m ∈ range (n + 1), ∑ r ∈ range (n - m + 1),
      (-1 : ℚ) ^ r * (choose (m + r) m : ℚ) * ((m + 1 : ℚ) ^ (n - m - r)) =
    ∑ k ∈ range (n + 1), ∑ m ∈ range (k + 1),
      (-1 : ℚ) ^ (k - m) * (choose k m : ℚ) * ((m + 1 : ℚ) ^ (n - k)) := by
    rw [sum_sigma', sum_sigma']
    apply sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩)
    · intro p hp
      simp only [mem_sigma, mem_range] at hp ⊢
      omega
    · intro p1 _ p2 _ h
      have h1 : p1.1 = p2.1 := congrArg Sigma.snd h
      have h2 : p1.1 + p1.2 = p2.1 + p2.2 := congrArg Sigma.fst h
      exact Sigma.ext h1 (heq_of_eq (by omega))
    · intro q hq
      simp only [mem_sigma, mem_range] at hq
      refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range]; omega
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
    · intro p _
      have h1 : p.1 + p.2 - p.1 = p.2 := by omega
      have h2 : n - (p.1 + p.2) = n - p.1 - p.2 := by omega
      rw [h1, h2]
  rw [hswap]
  have hinner : ∀ k ∈ range (n + 1),
      ∑ m ∈ range (k + 1),
        (-1 : ℚ) ^ (k - m) * (choose k m : ℚ) * ((m + 1 : ℚ) ^ (n - k)) =
      (k.factorial : ℚ) * (stirling2 (n - k + 1) (k + 1) : ℚ) := by
    intro k _
    exact sum_bala_inner (n - k) k
  rw [sum_congr rfl hinner]
  simp only [cast_mul]
  apply sum_subset
  · intro k hk; simp only [mem_range] at hk ⊢; omega
  · intro k hk hnot
    simp only [mem_range] at hk hnot
    rw [stirling2_eq_zero_of_lt (n - k + 1) (k + 1) (by omega)]
    simp

-- Now Part 1: Combinatorial proof for avoidingInvSeqCount n!
private def adjPairs (n : ℕ) (e : Fin n → Fin n) : ℕ :=
  ((range (n - 1)).filter (fun i =>
    ∃ h1 : i < n, ∃ h2 : i + 1 < n, e ⟨i, h1⟩ = e ⟨i + 1, h2⟩)).card

private def endsWithPair (n : ℕ) (e : Fin n → Fin n) : Prop :=
  ∃ h : 2 ≤ n, e ⟨n - 2, by omega⟩ = e ⟨n - 1, by omega⟩

private instance (n : ℕ) (e : Fin n → Fin n) : Decidable (endsWithPair n e) := by
  unfold endsWithPair; infer_instance

private def invSet (n : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter (isAvoidingInvSeq n)

private def setA (n k : ℕ) : Finset (Fin n → Fin n) :=
  (invSet n).filter (fun e => adjPairs n e = k ∧ ¬ endsWithPair n e)

private def setB (n k : ℕ) : Finset (Fin n → Fin n) :=
  (invSet n).filter (fun e => adjPairs n e = k ∧ endsWithPair n e)

private def initSeq {n : ℕ} (e : Fin (n + 1) → Fin (n + 1)) (he : isAvoidingInvSeq (n + 1) e) :
    Fin n → Fin n :=
  fun i => ⟨(e i.castSucc).val, lt_of_le_of_lt (he.1 i.castSucc) i.isLt⟩

private lemma initSeq_mem {n : ℕ} {e : Fin (n + 1) → Fin (n + 1)} (he : isAvoidingInvSeq (n + 1) e) :
    isAvoidingInvSeq n (initSeq e he) := by
  refine ⟨fun i => he.1 i.castSucc, fun i j k hij hjk hEq => ?_⟩
  apply he.2 i.castSucc j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    (Fin.castSucc_lt_castSucc_iff.mpr hjk)
  have hv := congrArg Fin.val hEq
  exact Fin.ext hv

private lemma adjPairs_step {n : ℕ} (hn : 1 ≤ n) {e : Fin (n + 1) → Fin (n + 1)}
    (he : isAvoidingInvSeq (n + 1) e) :
    adjPairs (n + 1) e = adjPairs n (initSeq e he) +
      if e ⟨n - 1, by omega⟩ = e ⟨n, by omega⟩ then 1 else 0 := by
  unfold adjPairs
  have hr : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hr, range_add_one, filter_insert]
  have hnot : n - 1 ∉ (range (n - 1)).filter
      (fun i => ∃ h1 : i < n + 1, ∃ h2 : i + 1 < n + 1, e ⟨i, h1⟩ = e ⟨i + 1, h2⟩) := by simp
  have hsame : (range (n - 1)).filter (fun i =>
      ∃ h1 : i < n + 1, ∃ h2 : i + 1 < n + 1, e ⟨i, h1⟩ = e ⟨i + 1, h2⟩) =
    (range (n - 1)).filter (fun i =>
      ∃ h1 : i < n, ∃ h2 : i + 1 < n, initSeq e he ⟨i, h1⟩ = initSeq e he ⟨i + 1, h2⟩) := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, h1, h2, hEq⟩
      refine ⟨hi, by omega, by omega, ?_⟩
      have hv := congrArg Fin.val hEq
      exact Fin.ext hv
    · rintro ⟨hi, h1, h2, hEq⟩
      refine ⟨hi, by omega, by omega, ?_⟩
      have hv := congrArg Fin.val hEq
      exact Fin.ext hv
  by_cases hlast : e ⟨n - 1, by omega⟩ = e ⟨n, by omega⟩
  · have hcond : ∃ h1 : n - 1 < n + 1, ∃ h2 : n - 1 + 1 < n + 1,
        e ⟨n - 1, h1⟩ = e ⟨n - 1 + 1, h2⟩ :=
      ⟨by omega, by omega, by convert hlast using 2; ext; dsimp only; omega⟩
    rw [if_pos hcond, if_pos hlast, card_insert_of_notMem hnot, hsame, add_comm]
  · have hcond : ¬ (∃ h1 : n - 1 < n + 1, ∃ h2 : n - 1 + 1 < n + 1,
        e ⟨n - 1, h1⟩ = e ⟨n - 1 + 1, h2⟩) := by
      rintro ⟨h1, h2, hEq⟩
      apply hlast
      convert hEq using 2; ext; dsimp only; omega
    rw [if_neg hcond, if_neg hlast, hsame, add_zero]

private lemma image_card_add_adjPairs : ∀ (n : ℕ) (e : Fin n → Fin n),
    isAvoidingInvSeq n e → (univ.image (fun i : Fin n => (e i).val)).card + adjPairs n e = n
  | 0, e, _ => by simp [adjPairs]
  | 1, e, _ => by
    have h1 : (univ.image (fun i : Fin 1 => (e i).val)).card = 1 := by
      have : univ.image (fun i : Fin 1 => (e i).val) = {(e 0).val} := by
        ext x; simp [Fin.eq_zero]
      rw [this, card_singleton]
    rw [h1]; simp [adjPairs]
  | n + 2, e, he => by
    have ih := image_card_add_adjPairs (n + 1) (initSeq e he) (initSeq_mem he)
    have hstep := adjPairs_step (n := n + 1) (by omega) he
    have himg : univ.image (fun i : Fin (n + 2) => (e i).val) =
        insert (e ⟨n + 1, by omega⟩).val
          (univ.image (fun i : Fin (n + 1) => (initSeq e he i).val)) := by
      ext x
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i.val < n + 1
        · right; exact ⟨⟨i.val, hi⟩, rfl⟩
        · left; exact congrArg (fun j => (e j).val) (Fin.ext (by dsimp only; have := i.isLt; omega))
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨⟨n + 1, by omega⟩, rfl⟩
        · exact ⟨i.castSucc, rfl⟩
    rw [himg, hstep]
    by_cases hlast : e ⟨n, by omega⟩ = e ⟨n + 1, by omega⟩
    · have hlast' : e ⟨n + 1 - 1, by omega⟩ = e ⟨n + 1, by omega⟩ := hlast
      rw [if_pos hlast']
      have hmem : (e ⟨n + 1, by omega⟩).val ∈
          univ.image (fun i : Fin (n + 1) => (initSeq e he i).val) := by
        rw [mem_image]
        refine ⟨⟨n, by omega⟩, mem_univ _, ?_⟩
        exact congrArg Fin.val hlast
      rw [insert_eq_of_mem hmem]
      omega
    · have hlast' : e ⟨n + 1 - 1, by omega⟩ ≠ e ⟨n + 1, by omega⟩ := hlast
      rw [if_neg hlast', add_zero]
      have hnotmem : (e ⟨n + 1, by omega⟩).val ∉
          univ.image (fun i : Fin (n + 1) => (initSeq e he i).val) := by
        rw [mem_image]
        rintro ⟨i, _, hval⟩
        have hEq : e i.castSucc = e ⟨n + 1, by omega⟩ := Fin.ext hval
        by_cases hin : i.val = n
        · apply hlast
          convert hEq using 2; ext; exact hin.symm
        · exact he.2 i.castSucc ⟨n, by omega⟩ ⟨n + 1, by omega⟩
            (by show i.val < n; omega) (by show n < n + 1; omega) hEq
      rw [card_insert_of_notMem hnotmem]
      omega

private lemma card_setB_succ (n k : ℕ) (hn : 1 ≤ n) :
    (setB (n + 1) (k + 1)).card = (setA n k).card := by
  apply card_bij (fun e he =>
    initSeq e (mem_filter.mp (mem_filter.mp he).1).2)
  · intro e he
    have he_inv : isAvoidingInvSeq (n + 1) e :=
      (mem_filter.mp (mem_filter.mp he).1).2
    have he_adj : adjPairs (n + 1) e = k + 1 := (mem_filter.mp he).2.1
    have he_end : endsWithPair (n + 1) e := (mem_filter.mp he).2.2
    rcases he_end with ⟨_, hlast⟩
    have hlast' : e ⟨n - 1, by omega⟩ = e ⟨n, by omega⟩ := by
      convert hlast using 2 <;> (ext; dsimp only; omega)
    have hstep := adjPairs_step hn he_inv
    rw [if_pos hlast'] at hstep
    simp only [setA, invSet, mem_filter, mem_univ, true_and]
    refine ⟨initSeq_mem he_inv, by omega, ?_⟩
    rintro ⟨hn2, hprev⟩
    have hEq1 : e ⟨n - 2, by omega⟩ = e ⟨n - 1, by omega⟩ := by
      have hv := congrArg Fin.val hprev
      exact Fin.ext hv
    exact he_inv.2 ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩
      (by show n - 2 < n - 1; omega) (by show n - 1 < n; omega) (hEq1.trans hlast')
  · intro e1 he1 e2 he2 hEq
    have he1_end := (mem_filter.mp he1).2.2
    have he2_end := (mem_filter.mp he2).2.2
    rcases he1_end with ⟨_, hlast1⟩
    rcases he2_end with ⟨_, hlast2⟩
    funext i
    by_cases hi : i.val < n
    · have h1 := congrFun hEq ⟨i.val, hi⟩
      have h1v := congrArg Fin.val h1
      exact Fin.ext h1v
    · have hin : i = ⟨n, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hin]
      have hprev := congrFun hEq ⟨n - 1, by omega⟩
      have hprev' : e1 ⟨n - 1, by omega⟩ = e2 ⟨n - 1, by omega⟩ := by
        have hv := congrArg Fin.val hprev
        exact Fin.ext hv
      have hl1 : e1 ⟨n, by omega⟩ = e1 ⟨n - 1, by omega⟩ := by
        convert hlast1.symm using 2 <;> (ext; dsimp only; omega)
      have hl2 : e2 ⟨n - 1, by omega⟩ = e2 ⟨n, by omega⟩ := by
        convert hlast2 using 2 <;> (ext; dsimp only; omega)
      exact hl1.trans (hprev'.trans hl2)
  · intro e0 he0
    have he0_inv : isAvoidingInvSeq n e0 :=
      (mem_filter.mp (mem_filter.mp he0).1).2
    have he0_adj : adjPairs n e0 = k := (mem_filter.mp he0).2.1
    have he0_nend : ¬ endsWithPair n e0 := (mem_filter.mp he0).2.2
    let e : Fin (n + 1) → Fin (n + 1) := fun i =>
      if h : i.val < n then (e0 ⟨i.val, h⟩).castSucc else (e0 ⟨n - 1, by omega⟩).castSucc
    have he_inv : isAvoidingInvSeq (n + 1) e := by
      refine ⟨fun i => ?_, fun i j r hij hjr hEq => ?_⟩
      · dsimp only [e]
        split_ifs with hi
        · exact he0_inv.1 ⟨i.val, hi⟩
        · have := he0_inv.1 ⟨n - 1, by omega⟩; omega
      · by_cases hr : r.val < n
        · have hi : i.val < n := lt_trans (lt_trans hij hjr) hr
          have hj : j.val < n := lt_trans hjr hr
          dsimp only [e] at hEq
          rw [dif_pos hi, dif_pos hr] at hEq
          exact he0_inv.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨r.val, hr⟩ hij hjr
            (Fin.castSucc_inj.mp hEq)
        · have hrn : r.val = n := by have := r.isLt; omega
          have hj : j.val < n := by have : j.val < r.val := hjr; omega
          have hi : i.val < n := by have : i.val < j.val := hij; omega
          dsimp only [e] at hEq
          rw [dif_pos hi, dif_neg hr] at hEq
          have hEq0 : e0 ⟨i.val, hi⟩ = e0 ⟨n - 1, by omega⟩ := Fin.castSucc_inj.mp hEq
          by_cases hin : i.val = n - 2
          · apply he0_nend
            refine ⟨by omega, ?_⟩
            convert hEq0 using 2; ext; exact hin.symm
          · exact he0_inv.2 ⟨i.val, hi⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
              (by show i.val < n - 2; omega) (by show n - 2 < n - 1; omega) hEq0
    have hinit : initSeq e he_inv = e0 := by
      funext i; ext; dsimp only [initSeq, e]; rw [dif_pos (show i.castSucc.val < n from i.isLt)]; rfl
    refine ⟨e, ?_, hinit⟩
    simp only [setB, invSet, mem_filter, mem_univ, true_and]
    have hlast : e ⟨n - 1, by omega⟩ = e ⟨n, by omega⟩ := by
      dsimp only [e]; rw [dif_pos (by omega), dif_neg (by omega)]
    have hstep := adjPairs_step hn he_inv
    rw [if_pos hlast, hinit, he0_adj] at hstep
    exact ⟨he_inv, hstep, ⟨by omega, by convert hlast using 2 <;> (ext; dsimp only; omega)⟩⟩

private lemma card_setB_zero (n : ℕ) : (setB (n + 1) 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  have he_inv : isAvoidingInvSeq (n + 1) e :=
    (mem_filter.mp (mem_filter.mp he).1).2
  have he_adj : adjPairs (n + 1) e = 0 := (mem_filter.mp he).2.1
  rcases (mem_filter.mp he).2.2 with ⟨hn2, hlast⟩
  have hstep := adjPairs_step (by omega : 1 ≤ n) he_inv
  have hlast' : e ⟨n - 1, by omega⟩ = e ⟨n, by omega⟩ := by
    convert hlast using 2 <;> (ext; dsimp only; omega)
  rw [if_pos hlast'] at hstep
  omega

private lemma card_setA_succ (n k : ℕ) (hn : 1 ≤ n) :
    (setA (n + 1) k).card = (k + 1) * ((setA n k).card + (setB n k).card) := by
  let setT : Finset (Fin n → Fin n) := (invSet n).filter (fun e => adjPairs n e = k)
  have hT_card : setT.card = (setA n k).card + (setB n k).card := by
    have hunion : setT = setA n k ∪ setB n k := by
      ext e; simp only [setT, setA, setB, mem_union, mem_filter]; tauto
    have hdisj : Disjoint (setA n k) (setB n k) := by
      rw [disjoint_left]
      intro e heA heB
      exact (mem_filter.mp heA).2.2 (mem_filter.mp heB).2.2
    rw [hunion, card_union_of_disjoint hdisj]
  rw [← hT_card]
  -- Partition setA (n + 1) k by initSeq into fibers over setT
  let f : (Fin (n + 1) → Fin (n + 1)) → (Fin n → Fin n) := fun e i =>
    if h : (e i.castSucc).val < n then ⟨(e i.castSucc).val, h⟩ else ⟨0, hn⟩
  have hf_eq : ∀ e (he : isAvoidingInvSeq (n + 1) e), f e = initSeq e he := by
    intro e he; funext i; dsimp only [f, initSeq]
    rw [dif_pos (lt_of_le_of_lt (he.1 i.castSucc) i.isLt)]
  have hmaps : ∀ e ∈ setA (n + 1) k, f e ∈ setT := by
    intro e he
    have he_inv : isAvoidingInvSeq (n + 1) e :=
      (mem_filter.mp (mem_filter.mp he).1).2
    have he_adj : adjPairs (n + 1) e = k := (mem_filter.mp he).2.1
    have he_nend : ¬ endsWithPair (n + 1) e := (mem_filter.mp he).2.2
    have hne : e ⟨n - 1, by omega⟩ ≠ e ⟨n, by omega⟩ :=
      fun h => he_nend ⟨by omega, by convert h using 2 <;> (ext; dsimp only; omega)⟩
    have hstep := adjPairs_step hn he_inv
    rw [if_neg hne, add_zero] at hstep
    rw [hf_eq e he_inv]
    simp only [setT, invSet, mem_filter, mem_univ, true_and]
    exact ⟨initSeq_mem he_inv, by omega⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ e0 ∈ setT, ((setA (n + 1) k).filter (fun e => f e = e0)).card = k + 1 := by
    intro e0 he0
    have he0_inv : isAvoidingInvSeq n e0 :=
      (mem_filter.mp (mem_filter.mp he0).1).2
    have he0_adj : adjPairs n e0 = k := (mem_filter.mp he0).2
    let used : Finset ℕ := univ.image (fun i : Fin n => (e0 i).val)
    let avail : Finset (Fin (n + 1)) := univ.filter (fun v : Fin (n + 1) => v.val ∉ used)
    have havail_card : avail.card = k + 1 := by
      have hused_sub : used ⊆ range (n + 1) := by
        intro x hx
        rcases mem_image.mp hx with ⟨i, _, rfl⟩
        simp only [mem_range]
        omega
      have hcard_used : used.card + adjPairs n e0 = n := image_card_add_adjPairs n e0 he0_inv
      have hbij : avail.card = ((range (n + 1)) \ used).card := by
        apply card_bij (fun v _ => v.val)
        · intro v hv
          simp only [avail, mem_filter, mem_univ, true_and] at hv
          exact mem_sdiff.mpr ⟨mem_range.mpr v.isLt, hv⟩
        · intro v1 _ v2 _ h; exact Fin.ext h
        · intro x hx
          rcases mem_sdiff.mp hx with ⟨hxr, hxu⟩
          refine ⟨⟨x, mem_range.mp hxr⟩, ?_, rfl⟩
          simp only [avail, mem_filter, mem_univ, true_and]; exact hxu
      rw [hbij, card_sdiff_of_subset hused_sub, card_range]
      omega
    rw [← havail_card]
    apply card_bij (fun e _ => e ⟨n, by omega⟩)
    · intro e he
      have heA := (mem_filter.mp he).1
      have hfe : f e = e0 := (mem_filter.mp he).2
      have he_inv : isAvoidingInvSeq (n + 1) e :=
        (mem_filter.mp (mem_filter.mp heA).1).2
      have he_nend : ¬ endsWithPair (n + 1) e := (mem_filter.mp heA).2.2
      rw [hf_eq e he_inv] at hfe
      simp only [avail, mem_filter, mem_univ, true_and]
      intro hmem
      rcases mem_image.mp hmem with ⟨i, _, hval⟩
      have hEq : e i.castSucc = e ⟨n, by omega⟩ := by
        have h1 := congrFun hfe i
        exact Fin.ext (by rw [← hval, ← h1]; rfl)
      by_cases hin : i.val = n - 1
      · apply he_nend
        refine ⟨by omega, ?_⟩
        convert hEq using 2 <;> (ext; simp only [Fin.val_castSucc]; omega)
      · exact he_inv.2 i.castSucc ⟨n - 1, by omega⟩ ⟨n, by omega⟩
          (by show i.val < n - 1; omega) (by show n - 1 < n; omega) hEq
    · intro e1 he1 e2 he2 hlast
      have hfe1 : f e1 = e0 := (mem_filter.mp he1).2
      have hfe2 : f e2 = e0 := (mem_filter.mp he2).2
      have he1_inv := (mem_filter.mp (mem_filter.mp (mem_filter.mp he1).1).1).2
      have he2_inv := (mem_filter.mp (mem_filter.mp (mem_filter.mp he2).1).1).2
      rw [hf_eq e1 he1_inv] at hfe1
      rw [hf_eq e2 he2_inv] at hfe2
      funext i
      by_cases hi : i.val < n
      · have h1 := congrFun (hfe1.trans hfe2.symm) ⟨i.val, hi⟩
        have h1v := congrArg Fin.val h1
        exact Fin.ext h1v
      · have hin : i = ⟨n, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
        rw [hin]; exact hlast
    · intro v hv
      have hv_unused : v.val ∉ used := (mem_filter.mp hv).2
      let e : Fin (n + 1) → Fin (n + 1) := fun i =>
        if h : i.val < n then (e0 ⟨i.val, h⟩).castSucc else v
      have he_inv : isAvoidingInvSeq (n + 1) e := by
        refine ⟨fun i => ?_, fun i j r hij hjr hEq => ?_⟩
        · dsimp only [e]
          split_ifs with hi
          · exact he0_inv.1 ⟨i.val, hi⟩
          · have := v.isLt; omega
        · by_cases hr : r.val < n
          · have hi : i.val < n := lt_trans (lt_trans hij hjr) hr
            have hj : j.val < n := lt_trans hjr hr
            dsimp only [e] at hEq
            rw [dif_pos hi, dif_pos hr] at hEq
            exact he0_inv.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨r.val, hr⟩ hij hjr
              (Fin.castSucc_inj.mp hEq)
          · have hrn : r.val = n := by have := r.isLt; omega
            have hi : i.val < n := by have : i.val < j.val := hij; have : j.val < r.val := hjr; omega
            dsimp only [e] at hEq
            rw [dif_pos hi, dif_neg hr] at hEq
            apply hv_unused
            exact mem_image.mpr ⟨⟨i.val, hi⟩, mem_univ _, congrArg Fin.val hEq⟩
      have hinit : initSeq e he_inv = e0 := by
        funext i; ext; dsimp only [initSeq, e]; rw [dif_pos (show i.castSucc.val < n from i.isLt)]; rfl
      have hne_last : e ⟨n - 1, by omega⟩ ≠ e ⟨n, by omega⟩ := by
        intro hEq
        dsimp only [e] at hEq
        rw [dif_pos (by omega), dif_neg (by omega)] at hEq
        apply hv_unused
        exact mem_image.mpr ⟨⟨n - 1, by omega⟩, mem_univ _, congrArg Fin.val hEq⟩
      have hstep := adjPairs_step hn he_inv
      rw [if_neg hne_last, add_zero, hinit, he0_adj] at hstep
      refine ⟨e, ?_, ?_⟩
      · simp only [mem_filter, setA, invSet, mem_univ, true_and]
        refine ⟨⟨he_inv, hstep, ?_⟩, ?_⟩
        · rintro ⟨_, hEq⟩; exact hne_last (by convert hEq using 2 <;> (ext; dsimp only; omega))
        · rw [hf_eq e he_inv]; exact hinit
      · dsimp only [e]; rw [dif_neg (by omega)]
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, mul_comm]

private lemma card_setA_setB : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (setA n k).card = (k + 1).factorial * stirling2 (n - k) (k + 1) ∧
    (setB n k).card = k.factorial * stirling2 (n - k) k
  | 0, hn, _ => by omega
  | 1, _, k => by
    cases k with
    | zero =>
      have hA : (setA 1 0).card = 1 := by
        have : setA 1 0 = {fun _ : Fin 1 => (0 : Fin 1)} := by
          ext e
          simp only [setA, invSet, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro _; funext i; exact Fin.eq_zero (e i)
          · rintro rfl
            refine ⟨⟨fun i => by simp, fun i j r hij hjr => by omega⟩, by simp [adjPairs], ?_⟩
            rintro ⟨h2, _⟩; omega
        rw [this, card_singleton]
      have hB : (setB 1 0).card = 0 := card_setB_zero 0
      simp [hA, hB, stirling2]
    | succ k =>
      have hA : (setA 1 (k + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hadj := (mem_filter.mp he).2.1
        simp [adjPairs] at hadj
      have hB : (setB 1 (k + 1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases (mem_filter.mp he).2.2 with ⟨h2, _⟩; omega
      rw [hA, hB, stirling2_eq_zero_of_lt (1 - (k + 1)) (k + 2) (by omega),
        stirling2_eq_zero_of_lt (1 - (k + 1)) (k + 1) (by omega)]
      simp
  | n + 2, _, k => by
    have ih := card_setA_setB (n + 1) (by omega)
    constructor
    · rw [card_setA_succ (n + 1) k (by omega), (ih k).1, (ih k).2]
      by_cases hkn : k ≤ n + 1
      · have hsub : n + 2 - k = (n + 1 - k) + 1 := by omega
        rw [hsub, stirling2, factorial_succ]
        ring
      · rw [stirling2_eq_zero_of_lt (n + 1 - k) (k + 1) (by omega),
          stirling2_eq_zero_of_lt (n + 1 - k) k (by omega),
          stirling2_eq_zero_of_lt (n + 2 - k) (k + 1) (by omega)]
        simp
    · cases k with
      | zero =>
        rw [card_setB_zero (n + 1)]
        rfl
      | succ k =>
        rw [card_setB_succ (n + 1) k (by omega), (ih k).1]
        have hsub : n + 2 - (k + 1) = n + 1 - k := by omega
        rw [hsub]

private lemma avoidingInvSeqCount_eq_stirling2 (n : ℕ) :
    avoidingInvSeqCount n = ∑ k ∈ range (n / 2 + 1),
      k.factorial * stirling2 (n - k + 1) (k + 1) := by
  cases n with
  | zero =>
    unfold avoidingInvSeqCount
    have : univ.filter (isAvoidingInvSeq 0) = univ := by
      ext e; simp [isAvoidingInvSeq]
    rw [this, Finset.card_univ]
    decide
  | succ n =>
    unfold avoidingInvSeqCount
    change (invSet (n + 1)).card = _
    have hmaps : ∀ e ∈ invSet (n + 1), adjPairs (n + 1) e ∈ range ((n + 1) / 2 + 1) := by
      intro e he
      have he_inv := (mem_filter.mp he).2
      have himg := image_card_add_adjPairs (n + 1) e he_inv
      -- Also every adjacent pair uses a distinct value (no triple i < j < k with e i = e k),
      -- so adjPairs ≤ card(image)!
      have hle_img : adjPairs (n + 1) e ≤ (univ.image (fun i : Fin (n + 1) => (e i).val)).card := by
        unfold adjPairs
        apply card_le_card_of_injOn (fun i => if h : i < n + 1 then (e ⟨i, h⟩).val else 0)
        · intro i hi
          simp only [mem_coe, mem_filter, mem_range] at hi
          dsimp only
          rw [dif_pos (by omega)]
          exact mem_image.mpr ⟨⟨i, by omega⟩, mem_univ _, rfl⟩
        · intro i1 hi1 i2 hi2 hval
          simp only [mem_coe, mem_filter, mem_range] at hi1 hi2
          dsimp only at hval
          rw [dif_pos (by omega), dif_pos (by omega)] at hval
          rcases hi1.2 with ⟨_, _, hEq1⟩
          rcases hi2.2 with ⟨_, _, hEq2⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hEq : e ⟨i1, by omega⟩ = e ⟨i2 + 1, by omega⟩ :=
              (Fin.ext hval).trans hEq2
            exact he_inv.2 ⟨i1, by omega⟩ ⟨i2, by omega⟩ ⟨i2 + 1, by omega⟩
              (by show i1 < i2; omega) (by show i2 < i2 + 1; omega) hEq
          · have hEq : e ⟨i2, by omega⟩ = e ⟨i1 + 1, by omega⟩ :=
              (Fin.ext hval.symm).trans hEq1
            exact he_inv.2 ⟨i2, by omega⟩ ⟨i1, by omega⟩ ⟨i1 + 1, by omega⟩
              (by show i2 < i1; omega) (by show i1 < i1 + 1; omega) hEq
      simp only [mem_range]; omega
    rw [card_eq_sum_card_fiberwise hmaps]
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ (n + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hunion : (invSet (n + 1)).filter (fun e => adjPairs (n + 1) e = k) =
        setA (n + 1) k ∪ setB (n + 1) k := by
      ext e; simp only [setA, setB, mem_union, mem_filter]; tauto
    have hdisj : Disjoint (setA (n + 1) k) (setB (n + 1) k) := by
      rw [disjoint_left]
      intro e heA heB
      exact (mem_filter.mp heA).2.2 (mem_filter.mp heB).2.2
    rw [hunion, card_union_of_disjoint hdisj,
      (card_setA_setB (n + 1) (by omega) k).1, (card_setA_setB (n + 1) (by omega) k).2]
    rw [stirling2, factorial_succ]
    ring

private lemma main_proof :
    (∀ n : ℕ, a n = (avoidingInvSeqCount n : ℚ)) ∧
    (∀ n : ℕ, a n = aBala n) := by
  refine ⟨fun n => ?_, a_eq_aBala⟩
  rw [a_eq_stirling2, avoidingInvSeqCount_eq_stirling2]
  push_cast; rfl

end OMA.S_oeis_a229046.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a229046.main :=
  OMA.S_oeis_a229046.Proof.main_proof
