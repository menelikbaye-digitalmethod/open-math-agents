import OMAStatements.S_mo_440654

theorem OMA.solution : type_of% @OMA.S_mo_440654.main := by
  intro H _ _ _ f x P hconv hprox s hs t ht hst
  rw [Set.mem_Ici] at hs ht
  rcases hconv with ⟨hne_bot, ⟨z, hz_top⟩, _⟩
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have h0 := hprox 0 le_rfl x
    simp only [OMA.S_mo_440654.objective, EReal.coe_zero, zero_mul, add_zero, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
    exact le_trans h0 (sq_nonneg _)
  · rcases eq_or_lt_of_le hst with rfl | hst_lt
    · exact le_rfl
    · have ht_pos : 0 < t := lt_trans hs_pos hst_lt
      have hne_top : ∀ r : ℝ, 0 < r → f (P r) ≠ ⊤ := by
        intro r hr htop
        have hle := hprox r (le_of_lt hr) z
        unfold OMA.S_mo_440654.objective at hle
        rw [htop, EReal.coe_mul_top_of_pos hr, EReal.coe_add_top] at hle
        have hz_eq : ((f z).toReal : EReal) = f z := EReal.coe_toReal hz_top (hne_bot z)
        rw [← hz_eq, ← EReal.coe_mul, ← EReal.coe_add] at hle
        exact EReal.coe_ne_top _ (top_le_iff.mp hle)
      have hfs : ((f (P s)).toReal : EReal) = f (P s) :=
        EReal.coe_toReal (hne_top s hs_pos) (hne_bot (P s))
      have hft : ((f (P t)).toReal : EReal) = f (P t) :=
        EReal.coe_toReal (hne_top t ht_pos) (hne_bot (P t))
      have h1 := hprox s hs (P t)
      have h2 := hprox t ht (P s)
      unfold OMA.S_mo_440654.objective at h1 h2
      rw [← hfs, ← hft] at h1 h2
      simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      have : (f (P t)).toReal ≤ (f (P s)).toReal := by nlinarith
      nlinarith
