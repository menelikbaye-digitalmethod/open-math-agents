import OMAStatements.S_mo_343158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  rintro ⟨f, hf⟩
  have hsq : ∀ g : QuaternionGroup 2, g ^ 2 ∈ Subgroup.center (QuaternionGroup 2) := by
    intro g
    rw [Subgroup.mem_center_iff]
    revert g
    decide
  have hinv : ∀ q : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2), q ^ 2 = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hsq g
  have hQ : ∀ x : QuaternionGroup 2, x ^ 2 = 1 → x ≠ 1 → x = QuaternionGroup.a 2 := by decide
  have hnc : ∀ g : QuaternionGroup 2, g ∈ ({QuaternionGroup.a 1, QuaternionGroup.xa 0,
      (QuaternionGroup.a 1)⁻¹ * QuaternionGroup.xa 0} : Finset _) →
      g ∉ Subgroup.center (QuaternionGroup 2) := by
    intro g hg
    rw [Subgroup.mem_center_iff]
    revert g
    decide
  have h1 : f (QuotientGroup.mk (QuaternionGroup.a 1)) = QuaternionGroup.a 2 := by
    apply hQ
    · rw [← map_pow, hinv, map_one]
    · intro h
      rw [← map_one f] at h
      have := hf h
      rw [QuotientGroup.eq_one_iff] at this
      exact hnc _ (by simp) this
  have h2 : f (QuotientGroup.mk (QuaternionGroup.xa 0)) = QuaternionGroup.a 2 := by
    apply hQ
    · rw [← map_pow, hinv, map_one]
    · intro h
      rw [← map_one f] at h
      have := hf h
      rw [QuotientGroup.eq_one_iff] at this
      exact hnc _ (by simp) this
  have := hf (h1.trans h2.symm)
  rw [QuotientGroup.eq] at this
  exact hnc _ (by simp) this

