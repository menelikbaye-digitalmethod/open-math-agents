import OMAStatements.S_mo_114731
import Mathlib
open OMA.S_mo_114731

theorem OMA.solution : type_of% @OMA.S_mo_114731.main := by
  classical
  have hz : z ≠ 1 := by decide
  have hz2 : z * z = 1 := by decide
  have hc : ∀ a b : Q, (a = 1 ∨ a = z) → a * b = b * a := by decide
  have hcomm : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ = 1 ∨ a * b * a⁻¹ * b⁻¹ = z := by decide
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n g
    apply Prod.ext
    · exact hc n.val.1 g.1 n.property
    · exact mul_comm _ _
  · intro g
    refine ⟨g.1, Or.inl ?_⟩
    exact mul_inv_cancel g.1
  · intro g h
    exact hcomm g.1 h.1
  · intro g h
    change g.2 * h.2 * g.2⁻¹ * h.2⁻¹ = 1
    simp [mul_comm, mul_left_comm, mul_assoc]
  · exact Finite.of_injective (fun g : {g : G // g.2 = 1} => g.val.1) (by
      intro a b hab
      apply Subtype.ext
      exact Prod.ext hab (a.property.trans b.property.symm))
  · simp [chi]
  · intro n m
    rcases n.property with hn | hn <;> rcases m.property with hm | hm
    all_goals simp [chi, show (n * m).val.1 = n.val.1 * m.val.1 from rfl, hn, hm, hz, hz2]
  · intro n
    simp only [chi]
    split_ifs <;> norm_num
  · rintro ⟨f, hf⟩
    let a : G := (QuaternionGroup.a 1, 1)
    let b : G := (QuaternionGroup.xa 0, 1)
    have hab : a * b * a⁻¹ * b⁻¹ = (z, 1) := by
      apply Prod.ext
      · decide
      · rfl
    have hfcomm : f (a * b * a⁻¹ * b⁻¹) = 1 := by
      simp only [map_mul]
      calc
        f a * f b * f a⁻¹ * f b⁻¹ = (f a * f a⁻¹) * (f b * f b⁻¹) := by ring
        _ = 1 := by rw [← map_mul, ← map_mul]; simp
    have hn := hf ⟨(z, 1), Or.inr rfl⟩
    have hv : chi ⟨(z, 1), Or.inr rfl⟩ = -1 := by simp [chi, hz]
    rw [hab] at hfcomm
    rw [hv] at hn
    have : (1 : ℂ) = -1 := hfcomm.symm.trans hn
    norm_num at this
