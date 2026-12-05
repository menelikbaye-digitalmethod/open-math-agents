import OMAStatements.S_oeis_a004129
import Mathlib.Tactic

/-! The earlier Lean disproof by @Volkopat (#24935) uses the sharp unordered-pair bound at 26.
The proposed coefficient at 39 already exceeds the number of ordered pairs. -/

set_option maxRecDepth 4096 in
open Finset OMA.S_oeis_a004129 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a004129.main) := by
  intro h
  let F := mk fun k => (A004129 (k + 2) : ℤ)
  let q : ℤ⟦X⟧ := X ^ 2 + X ^ 3 - X ^ 6
  let P := (1 + q) * (1 + q ^ 2) * (1 + q ^ 4) * (1 + q ^ 8) * (1 + q ^ 16)
  let N : ℤ⟦X⟧ := (X ^ 4 + X ^ 3 + C 2 * X ^ 2 + C 2 * X + 1) * (X ^ 2 + X + 1)
  rw [show (X - 1) * (X ^ 5 + X ^ 4 + X ^ 3 - X - 1) = 1 - q by dsimp [q]; ring] at h
  change (1 - q) * F = N at h
  have equation : F - F * q ^ 32 = P * N := by
    linear_combination (norm := (dsimp only [P]; ring)) P * h
  have high : coeff 37 (F * q ^ 32) = 0 := by
    rw [show q = (1 + X - X ^ 4) * X ^ 2 by dsimp [q]; ring,
      mul_pow, ← pow_mul, ← mul_assoc, coeff_mul_X_pow']
    norm_num
  have value : coeff 37 (P * N) = 1572 := by
    simp only [P, q, N, map_ofNat]
    ring_nf
    simp only [← map_ofNat (C : ℤ →+* ℤ⟦X⟧), map_add, map_sub,
      coeff_mul_C, coeff_X_pow, coeff_X, coeff_one]
    norm_num
  have hc := congrArg (coeff 37) equation
  simp only [map_sub, high, sub_zero, value, F, coeff_mk] at hc
  have upper : A004129 39 ≤ 39 * 39 := by
    refine csSup_le ⟨0, ⟨range 39, card_range _, fun k hk hk' => by omega⟩⟩ ?_
    rintro m ⟨S, hS, cover⟩
    have sub : Icc 1 m ⊆ (S ×ˢ S).image (fun p => p.1 + p.2) := by
      intro k hk
      obtain ⟨a, ha, b, hb, _, hab⟩ := cover k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, hab⟩
    simpa [card_product, hS] using (card_le_card sub).trans card_image_le
  change (A004129 39 : ℤ) = 1572 at hc
  omega
