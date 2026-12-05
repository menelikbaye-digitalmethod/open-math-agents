import OMAStatements.S_oeis_a265159
import Mathlib

namespace OMA.A265159proof

open OMA.S_oeis_a265159 PowerSeries

lemma P0 : 2 ∉ Nat.digits 3 0 := by simp
lemma P1 : 2 ∉ Nat.digits 3 1 := by norm_num
lemma P3 : 2 ∉ Nat.digits 3 3 := by norm_num

lemma d1 : A005836 1 = 0 := by
  unfold A005836
  have := Nat.nth_count (p := fun m => 2 ∉ Nat.digits 3 m) P0
  simpa using this

lemma d2 : A005836 2 = 1 := by
  unfold A005836
  have := Nat.nth_count (p := fun m => 2 ∉ Nat.digits 3 m) P1
  have hc : Nat.count (fun m => 2 ∉ Nat.digits 3 m) 1 = 1 := by
    rw [Nat.count_succ]; simp
  rw [hc] at this; simpa using this

lemma d3 : A005836 3 = 3 := by
  unfold A005836
  have := Nat.nth_count (p := fun m => 2 ∉ Nat.digits 3 m) P3
  have hc : Nat.count (fun m => 2 ∉ Nat.digits 3 m) 3 = 2 := by
    simp [Nat.count_succ]
  rw [hc] at this; simpa using this

theorem a265159 : type_of% @OMA.S_oeis_a265159.main := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 1 le_rfl 1 le_rfl
    norm_num [A, A055246, d1] at this
  · have h2 := congrArg (coeff 1) (h 2 (by norm_num))
    rw [show ((1 - X) * (1 - 3 * X) * PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A 2 k : ℤ)) :
        ℤ⟦X⟧) = PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A 2 k : ℤ))
          - C 4 * (X * PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A 2 k : ℤ)))
          + C 3 * (X ^ 2 * PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (A 2 k : ℤ))) by
        simp only [map_ofNat]; ring] at h2
    rw [show (X * (((A265100 2 : ℤ) : ℤ⟦X⟧) - (((A265100 2 : ℤ) : ℤ⟦X⟧) + 1) * X) : ℤ⟦X⟧) =
        C (A265100 2 : ℤ) * X - C (A265100 2 : ℤ) * X ^ 2 - X ^ 2 by simp; ring] at h2
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_X_pow_mul',
      coeff_X, coeff_X_pow] at h2
    norm_num [A, A265100, d2, d3] at h2

end OMA.A265159proof

theorem OMA.solution : type_of% @OMA.S_oeis_a265159.main := OMA.A265159proof.a265159
