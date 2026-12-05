import OMAStatements.S_mo_315934

-- Original proof by @AkiRA-COM-FP (#16188).
open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315934.main) := by
  rintro ⟨A, ⟨R⟩⟩
  let a := R.equiv A (𝟙 A)
  let m := orderOf a.val
  let G := GrpCat.of (Multiplicative (ZMod (m + 1)))
  let z : ZMod (m + 1) := 1
  let g : G := Multiplicative.ofAdd z
  have hg : orderOf g = m + 1 :=
    (orderOf_ofAdd_eq_addOrderOf z).trans (ZMod.addOrderOf_one _)
  obtain ⟨f, hf⟩ := (R.equiv G).surjective
    ⟨g, orderOf_pos_iff.mp (hg.symm ▸ Nat.succ_pos m)⟩
  have he : g = f.hom a.val := by
    simpa only [Category.id_comp, hf] using R.compatible A G (𝟙 A) f
  exact Nat.not_dvd_of_pos_of_lt a.property.orderOf_pos (Nat.lt_succ_self m)
    (by simpa only [← he, hg] using orderOf_map_dvd f.hom a.val)
