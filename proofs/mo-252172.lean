import OMAStatements.S_mo_252172
import Mathlib
open Set OMA.S_mo_252172

theorem OMA.solution : type_of% @OMA.S_mo_252172.main := by
  intro E μ θ hθ hc
  have half (e : ℝ) : occupation μ θ e = 1 / 2 ↔ e = μ := by
    unfold occupation
    constructor
    · intro h
      field_simp at h
      have he : Real.exp ((e - μ) / θ) = 1 := by linarith
      have hz : (e - μ) / θ = 0 := (Real.exp_eq_one_iff _).mp he
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (ne_of_gt hθ))
    · rintro rfl
      norm_num
  constructor
  · ext k
    constructor
    · rintro ⟨⟨n,x⟩, hx, rfl⟩
      exact mem_iUnion.mpr ⟨n, (half _).mp hx⟩
    · intro hk
      obtain ⟨n, hn⟩ := mem_iUnion.mp hk
      exact ⟨(n,k), (half _).mpr hn, rfl⟩
  · intro n
    exact isClosed_eq (hc n) continuous_const
