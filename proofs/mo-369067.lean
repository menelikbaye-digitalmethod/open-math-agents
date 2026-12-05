import OMAStatements.S_mo_369067

open OMA.S_mo_369067

private def χ : GL (Fin 3) (ZMod 7) →* (ZMod 7)ˣ := (powMonoidHom 2).comp Matrix.GeneralLinearGroup.det
private def g3 : GL (Fin 3) (ZMod 7) :=
  ⟨!![3, 0, 0; 0, 1, 0; 0, 0, 1], !![5, 0, 0; 0, 1, 0; 0, 0, 1], by decide, by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369067.main) := by
  intro h
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have u6 (u : (ZMod 7)ˣ) : u ^ 6 = 1 := by simpa using ZMod.units_pow_card_sub_one_eq_one 7 u
  let ψ : Matrix.ProjGenLinGroup (Fin 3) (ZMod 7) →* (ZMod 7)ˣ :=
    QuotientGroup.lift (Subgroup.center _) χ fun g hg => by
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
      obtain ⟨u, rfl⟩ := hg
      rw [MonoidHom.mem_ker]; simp only [χ, MonoidHom.coe_comp, Function.comp_apply, powMonoidHom_apply]
      rw [show Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 3) u) = u ^ 3 by
        ext; simp [Matrix.GeneralLinearGroup.scalar], ← pow_mul, u6]
  obtain ⟨a, b, c, ha, hb, hc, hgen⟩ := h (ZMod 7)
  have hi (x) (hx : IsInvolution x) : x ∈ ψ.ker := by
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    have h2 : ψ (Matrix.ProjGenLinGroup.mk g) ^ 2 = 1 := by rw [← map_pow, hx.1, map_one]
    have h3 : ψ (Matrix.ProjGenLinGroup.mk g) ^ 3 = 1 := by
      show χ g ^ 3 = 1; simp only [χ, MonoidHom.coe_comp, Function.comp_apply, powMonoidHom_apply, ← pow_mul]; exact u6 _
    rw [MonoidHom.mem_ker]; simpa using pow_gcd_eq_one.2 ⟨h2, h3⟩
  have hle : Subgroup.closure {a, b, c} ≤ ψ.ker :=
    (Subgroup.closure_le ψ.ker).2 (by simp [Set.insert_subset_iff, hi a ha, hi b hb, hi c hc])
  rw [hgen] at hle
  exact (by decide : χ g3 ≠ 1) (hle (Subgroup.mem_top (Matrix.ProjGenLinGroup.mk g3)))
