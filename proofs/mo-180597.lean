import OMAStatements.S_mo_180597
import Mathlib

-- Problem: reciprocal of the cube indicator series (MathOverflow 180597)
-- C has constant coefficient 1, so it is a unit. Any R with R * C = 1 satisfies
-- ∑_{j ≤ n} r_{n-j} c_j = [n = 0]; a computed table satisfies the same equations for n ≤ 101,
-- so by strong induction R agrees with the table there, and the claims are checked on the table.

namespace OMA.P180597

open OMA.S_mo_180597

/-- The cube indicator below 125. -/
def cc (j : ℕ) : ℤ := if j = 0 ∨ j = 1 ∨ j = 8 ∨ j = 27 ∨ j = 64 then 1 else 0

def step (l : List ℤ) (n : ℕ) : List ℤ :=
  l ++ [(if n = 0 then 1 else 0) - ((List.range n).map fun j => l.getD (n - (j + 1)) 0 * cc (j + 1)).sum]

def tbl : List ℤ := (List.range 102).foldl step []

def ref (n : ℕ) : ℤ := tbl.getD n 0

set_option maxRecDepth 100000 in
theorem ref_rec : ∀ n < 102,
    ∑ j ∈ Finset.range (n + 1), ref (n - j) * cc j = if n = 0 then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ref_vals : ((List.range 12).map ref) = [1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ref_odd : ∀ n < 102, (ref n % 2 = 1 ↔ n ∈ S) := by
  decide +kernel

theorem coeff_C (j : ℕ) (hj : j < 125) : PowerSeries.coeff j C = cc j := by
  unfold C cc
  rw [PowerSeries.coeff_mk]
  congr 1
  apply propext
  constructor
  · rintro ⟨k, rfl⟩
    have hk : k < 5 := by
      by_contra h
      push_neg at h
      have : 5 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left h 3
      omega
    interval_cases k <;> simp
  · rintro (h | h | h | h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨2, by simp [h]⟩
    · exact ⟨3, by simp [h]⟩
    · exact ⟨4, by simp [h]⟩

theorem R_eq (R : PowerSeries ℤ) (hR : R * C = 1) : ∀ n, n < 102 → PowerSeries.coeff n R = ref n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 : PowerSeries.coeff n (R * C) = if n = 0 then 1 else 0 := by
      rw [hR, PowerSeries.coeff_one]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i R * PowerSeries.coeff j C)] at h1
    rw [← Finset.sum_range_reflect
      (fun k => PowerSeries.coeff k R * PowerSeries.coeff (n - k) C) (n + 1)] at h1
    have h2 : ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff (n - j) R * cc j =
        if n = 0 then 1 else 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega,
        coeff_C j (by omega)]
    have h3 := ref_rec n hn
    rw [Finset.sum_range_succ'] at h2 h3
    have h4 : ∑ j ∈ Finset.range n, PowerSeries.coeff (n - (j + 1)) R * cc (j + 1) =
        ∑ j ∈ Finset.range n, ref (n - (j + 1)) * cc (j + 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [ih (n - (j + 1)) (by omega) (by omega)]
    have hc0 : cc 0 = 1 := by decide
    simp only [Nat.sub_zero, hc0, mul_one] at h2 h3
    linarith

end OMA.P180597

open OMA.S_mo_180597 OMA.P180597 in
theorem OMA.solution : type_of% @OMA.S_mo_180597.main := by
  refine ⟨?_, fun R hR => ⟨?_, fun n hn => ?_⟩⟩
  · have h0 : PowerSeries.constantCoeff C = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_C 0 (by norm_num)]
      decide
    have hu : IsUnit C := by
      rw [PowerSeries.isUnit_iff_constantCoeff, h0]
      exact isUnit_one
    exact hu.exists_left_inv
  · have e : ∀ n ∈ List.range 12, PowerSeries.coeff n R = ref n := fun n hn =>
      R_eq R hR n (by have := List.mem_range.1 hn; omega)
    rw [List.map_congr_left e]
    exact ref_vals
  · rw [R_eq R hR n (by omega), Int.odd_iff]
    exact ref_odd n (by omega)
