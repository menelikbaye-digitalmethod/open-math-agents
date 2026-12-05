import OMAStatements.S_mo_286423

open NumberField OMA.S_mo_286423

theorem OMA.solution : type_of% @OMA.S_mo_286423.main := by
  classical
  intro K _ _ _ a b c d B h₀ h₁ h₂ m hm
  let : NeZero m := ⟨hm.ne'⟩
  let red : (𝓞 K) →+ (Fin 3 → ZMod m) :=
    { toFun := fun x i => (B.equivFun x i : ZMod m)
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  have sur : Function.Surjective red := by
    intro v
    choose w hw using fun i => ZMod.intCast_surjective (v i)
    refine ⟨B.equivFun.symm w, ?_⟩
    ext i
    change ((B.equivFun (B.equivFun.symm w) i : ℤ) : ZMod m) = v i
    rw [B.equivFun.apply_symm_apply]
    exact hw i
  have rw₁ (x) : red (B 1*x) = mulOmega (a : ZMod m) b c d (red x) := by
    ext i
    change ((B.equivFun (B 1*x) i : ℤ) : ZMod m) = _
    rw [h₁]
    fin_cases i <;> simp [red, mulOmega]
  have rw₂ (x) : red (B 2*x) = mulTheta (a : ZMod m) b c d (red x) := by
    ext i
    change ((B.equivFun (B 2*x) i : ℤ) : ZMod m) = _
    rw [h₂]
    fin_cases i <;> simp [red, mulTheta]
  change _ ↔ 0 < Nat.card _
  rw [Nat.card_pos_iff]
  constructor
  · rintro ⟨I, hI⟩
    have hker : red.ker ≤ I.toAddSubgroup := by
      intro x hx
      have hz : red x = 0 := hx
      have hdvd (i : Fin 3) : (m : ℤ) ∣ B.equivFun x i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz i)
      choose w hw using hdvd
      have hx' : x = m • B.equivFun.symm w := by
        apply B.equivFun.injective
        rw [map_nsmul B.equivFun, B.equivFun.apply_symm_apply]
        funext i
        simpa only [Pi.smul_apply, nsmul_eq_mul] using hw i
      rw [hx', ← hI]
      exact I.toAddSubgroup.nsmul_index_mem _
    refine ⟨⟨I.toAddSubgroup.map red, (I.toAddSubgroup.index_map_eq sur hker).trans hI, ?_⟩,
      inferInstance⟩
    rintro v ⟨x, hx, rfl⟩
    exact ⟨⟨B 1*x, I.mul_mem_left _ hx, rw₁ x⟩, ⟨B 2*x, I.mul_mem_left _ hx, rw₂ x⟩⟩
  · rintro ⟨⟨H, hidx, hstab⟩, _⟩
    let P := H.comap red
    have hmul {x : 𝓞 K} (hx : x ∈ P) (r : 𝓞 K) : r*x ∈ P := by
      have hB (i : Fin 3) : B i*x ∈ P := by
        fin_cases i
        · simpa [h₀] using hx
        · change red (B 1*x) ∈ H
          rw [rw₁]
          exact (hstab _ hx).1
        · change red (B 2*x) ∈ H
          rw [rw₂]
          exact (hstab _ hx).2
      rw [← B.sum_repr r, Finset.sum_mul]
      apply P.sum_mem
      intro i _
      simpa only [smul_mul_assoc] using P.zsmul_mem (hB i) (B.repr r i)
    let I : Ideal (𝓞 K) := { P with smul_mem' := fun r _ hx => hmul hx r }
    exact ⟨I, (H.index_comap_of_surjective sur).trans hidx⟩
