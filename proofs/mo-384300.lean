import OMAStatements.S_mo_384300

open OMA.S_mo_384300

private def v : Fin 14 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1],
    ![1, 2, 0], ![0, 1, 2], ![2, 0, 1], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1], ![1, 1, 3]]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384300.main) := fun h => by
  obtain ⟨w, hw⟩ := h 2 14 v fun i d hd => by obtain ⟨j, hj⟩ := (by decide : ∀ i : Fin 14, ∃ j, v i j = 1) i; exact isUnit_of_dvd_one (hj ▸ hd j)
  have bm {u} (he : ExtendsToBasis u w) : (¬∀ r, (w r : ZMod 2) = 0) ∧ (u ≠ w → ¬∀ r, (u r : ZMod 2) = w r) := by
    obtain ⟨b, hb⟩ := he; obtain ⟨a, ha⟩ := hb (.inl rfl); obtain ⟨c, hc⟩ := hb (.inr rfl)
    let f := Int.castRingHom (ZMod 2); let N := f.mapMatrix ((Pi.basisFun ℤ (Fin 3)).toMatrix b)
    have hd : N.det ≠ 0 := by rw [← RingHom.map_det]; simpa only [Module.Basis.det_apply] using (((Pi.basisFun ℤ (Fin 3)).isUnit_det b).map f).ne_zero
    have hN r j : N r j = b j r := by aesop
    exact ⟨fun h0 => hd (Matrix.det_eq_zero_of_column_eq_zero c fun r => by rw [hN, hc]; exact h0 r),
      fun hn he => hd (Matrix.det_zero_of_column_eq (fun e => hn (ha ▸ hc ▸ congrArg b e)) fun r => by rw [hN, hN, ha, hc]; exact he r)⟩
  obtain ⟨i, j, hij, hi, hj⟩ := (by decide : ∀ x : Fin 3 → ZMod 2, (¬∀ r, x r = 0) → ∃ i j : Fin 14, v i ≠ v j ∧ (∀ r, (v i r : ZMod 2) = x r) ∧ ∀ r, (v j r : ZMod 2) = x r) _ (bm (hw 0)).1
  grind
