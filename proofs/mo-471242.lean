import OMAStatements.S_mo_471242
import Mathlib
open OMA.S_mo_471242

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coeff : ∀ (i j : I) (q : Q),
    C i j q + C j i q = if i = j then 2 * phi (idx q) else 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_471242.main := by
  intro A u hu
  obtain ⟨hφ, hsk⟩ := hu
  have hC (i j : I) : pairing (fun q => (C i j q : ℝ)) u = 0 := by
    have hpoint (q : Q) : (C i j q : ℝ) + C j i q =
        if i = j then 2 * cayley q else 0 := by
      have h := coeff i j q
      simp only [cayley]
      split_ifs at h ⊢ with hij <;> exact_mod_cast h
    have hsum : pairing (fun q => (C i j q : ℝ)) u +
        pairing (fun q => (C j i q : ℝ)) u = 0 := by
      simp only [pairing, ← Finset.sum_add_distrib, ← add_mul, hpoint]
      split_ifs with hij
      · simp only [mul_assoc, ← Finset.mul_sum]
        rw [show (∑ q, cayley q * u q) = 0 from hφ, mul_zero]
      · simp
    have h := hsk i j
    simp only [pairing, sub_mul, Finset.sum_sub_distrib] at h
    unfold pairing at hsum ⊢
    linarith
  unfold pairing differentialPlus
  simp only [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), mul_assoc,
    ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset Q))]
  simp [← Finset.mul_sum, show ∀ i j, (∑ q, (C i j q : ℝ) * u q) = 0 from hC]
