import OMAReductions.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1

/-! Shorter proof (the first solve keeps its credit). Seventh power criterion in a prime field:
Fermat for one direction; for the converse write the residue as `g ^ k` for a generator `g` of
the cyclic unit group and read off `7 ∣ k` from `p - 1 ∣ k * (p - 1) / 7`. -/

theorem OMA.solution : OMA.R_Erdos436_erdos_436_variants_seven_two_R1_H3_R1.H2 := by
  intro p hp ⟨m, hm⟩ a ha
  haveI : Fact p.Prime := ⟨hp⟩
  have hm0 : m ≠ 0 := by rintro rfl; have := hp.two_le; omega
  rw [show (p - 1) / 7 = m by omega]
  refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ?_⟩
  · rw [← hx, ← pow_mul, ← hm]
    exact ZMod.pow_card_sub_one_eq_one (by rintro rfl; exact ha (by simpa using hx.symm))
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 a ha))
    have h3 : ((p - 1 : ℕ) : ℤ) ∣ k * m := by
      rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact orderOf_dvd_iff_zpow_eq_one.2 (by rw [zpow_mul, hk, zpow_natCast]; exact Units.ext (by simp [h]))
    rw [hm] at h3
    push_cast at h3
    obtain ⟨j, rfl⟩ := (mul_dvd_mul_iff_right (by exact_mod_cast hm0 : (m : ℤ) ≠ 0)).1 h3
    refine ⟨((g ^ j : (ZMod p)ˣ) : ZMod p), ?_⟩
    have : (g ^ j) ^ 7 = Units.mk0 a ha := by
      rw [← hk, ← zpow_natCast (g ^ j) 7, ← zpow_mul]
      congr 1
      push_cast
      ring
    simpa using congrArg Units.val this
