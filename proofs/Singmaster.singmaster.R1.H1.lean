import OMAReductions.R_Singmaster_singmaster_R1

/-! Finiteness follows by bounding both the column and its reflection
using monotonicity in the row of Pascal's triangle. -/

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1.H1 := by
  intro t _
  apply (Set.finite_Iic (2*t, t)).subset
  rintro ⟨n, k⟩ ⟨hk, hkn, h⟩
  have bound (j : ℕ) (hj : j < n) : j + 1 ≤ n.choose j := by
    simpa only [Nat.choose_succ_self_right] using Nat.choose_le_choose j hj
  have h₁ := bound k hkn
  have h₂ := bound (n-k) (by omega)
  rw [Nat.choose_symm hkn.le] at h₂
  exact ⟨by omega, by omega⟩
