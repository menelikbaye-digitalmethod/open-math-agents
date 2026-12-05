import OMAStatements.S_oeis_a337830

open OMA.S_oeis_a337830

private theorem isTerm_of_zmod (k e m : ℕ)
    (ho : k % 2 = 1) (hk : 2 ≤ k)
    (he : (k - 1) / 2 = e) (hm : k * (k - 1) / 2 = m)
    (hz : (6 : ZMod m) ^ e + 1 = 0) : isTerm k := by
  refine ⟨ho, hk, ?_⟩
  rw [he, hm]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337830.main) := by
  intro h
  have h₁ : isTerm 2843 := by
    refine isTerm_of_zmod _ 1421 4039903
      (by decide) (by decide) rfl rfl ?_
    reduce_mod_char
  have h₂ : isTerm 2390123 := by
    refine isTerm_of_zmod _ 1195061 2856342782503
      (by decide) (by decide) rfl rfl ?_
    reduce_mod_char
  have h₃ : isTerm 46353707 := by
    refine isTerm_of_zmod _ 23176853 1074333053144071
      (by decide) (by decide) rfl rfl ?_
    reduce_mod_char
  have h₄ : isTerm 10741127108027 := by
    refine isTerm_of_zmod _ 5370563554013 57685905775390861700362351
      (by decide) (by decide) rfl rfl ?_
    reduce_mod_char
  have h₅ : isTerm 2488944714598892747 := by
    refine isTerm_of_zmod _ 1244472357299446373 3097422896164881833833453261905156631
      (by decide) (by decide) rfl rfl ?_
    reduce_mod_char
  let k : ℕ := 1320494079115394352107
  have hk : isTerm 1320494079115394352107 := by
    refine isTerm_of_zmod _ 660247039557697176053 871852306489406679213332355662539450493671
      (by decide) (by decide) rfl rfl ?_
    reduce_mod_char
  -- Five strictly smaller terms force the counterexample to have index at least six.
  classical
  have h₁₂ := Nat.count_strict_mono h₁ (show 2843 < 2390123 by decide)
  have h₂₃ := Nat.count_strict_mono h₂ (show 2390123 < 46353707 by decide)
  have h₃₄ := Nat.count_strict_mono h₃ (show 46353707 < 10741127108027 by decide)
  have h₄₅ := Nat.count_strict_mono h₄ (show 10741127108027 < 2488944714598892747 by decide)
  have h₅ₖ := Nat.count_strict_mono h₅ (show 2488944714598892747 < k by decide)
  have hindex : 5 < Nat.count isTerm k + 1 := by omega
  have hcong := h (Nat.count isTerm k + 1) hindex
  rw [a337830, Nat.add_sub_cancel, Nat.nth_count (show isTerm k from hk)] at hcong
  exact (show ¬ k ≡ 1 [MOD 406] by decide) hcong
