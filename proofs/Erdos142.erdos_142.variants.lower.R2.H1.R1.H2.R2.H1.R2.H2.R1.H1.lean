import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1



open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
  (lift_radix_palette)


private def b : Fin 12 → Fin 3 := ![0, 2, 2, 1, 2, 2, 1, 1, 0, 0, 1, 0]

private theorem c : ∀ a d : Fin 12, b a = b (a + d) →
    b (a + d) = b (a + d + d) → d = 0 := by
  decide

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H1 := by
  let res (n : ℕ) : Fin 12 := ⟨n % 12, Nat.mod_lt _ (by decide)⟩
  have add (a d : ℕ) : res (a + d) = res a + res d := Fin.ext (Nat.add_mod a d 12)
  apply lift_radix_palette (by decide : 0 < 12) (b ∘ res)
  intro a d h₀ h₁
  change b (res a) = b (res (a + d)) at h₀
  change b (res (a + d)) = b (res (a + 2 * d)) at h₁
  rw [add] at h₀
  rw [show a + 2 * d = a + d + d by omega, add (a + d) d, add a d] at h₁
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val (c _ _ h₀ h₁))
