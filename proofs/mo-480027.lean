import OMAStatements.S_mo_480027
import Mathlib

open scoped BigOperators
namespace OMA.S_mo_480027

lemma s_zero : s 0 = 1 := by
  have h : Nat.nth (fun n : ℕ => 0 < n ∧ Squarefree n) 0 = 1 := by
    rw [Nat.nth_zero]
    exact (show IsLeast {n : ℕ | 0 < n ∧ Squarefree n} 1 from
      ⟨by simp, fun n hn => hn.1⟩).csInf_eq
  simp [s, h]

lemma count_bound (R k : ℕ) :
    (values R (k + 1)).card ≤ (R + 1) ^ k := by
  classical
  let F : (Fin k → Fin (R + 1)) → ℝ := fun a =>
    Int.fract (∑ i : Fin (k + 1), (((Fin.cons (0 : Fin (R + 1)) a : Fin (k + 1) → Fin (R + 1)) i).val : ℝ) * s i)
  have hsub : values R (k + 1) ⊆ Finset.univ.image F := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    refine ⟨Fin.tail a, Finset.mem_univ _, ?_⟩
    simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Nat.cast_zero, zero_add, s_zero, mul_one]
    rw [Int.fract_natCast_add]
    rfl
  calc
    _ ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (R + 1) ^ k := by simp

end OMA.S_mo_480027

open OMA.S_mo_480027 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480027.main) := by
  rintro ⟨c, hc, N, hN⟩
  have h := hN (N + 1) (N + 1) (by omega) (by omega) (by omega) (by omega)
  have hb := count_bound (N + 1) N
  have hb' : ((values (N + 1) (N + 1)).card : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) ^ N := by
    exact_mod_cast hb
  have hp : (0 : ℝ) < ((N + 1 + 1 : ℕ) : ℝ) ^ N := by positivity
  have hr : (2 : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 + 1 by omega)
  have hcr : (1 : ℝ) < c * ((N + 1 + 1 : ℕ) : ℝ) := by
    have hc0 : (0 : ℝ) < c := by linarith
    nlinarith [mul_nonneg hc0.le (sub_nonneg.mpr hr)]
  have hpos := mul_pos (sub_pos.mpr hcr) hp
  rw [pow_succ] at h
  nlinarith

