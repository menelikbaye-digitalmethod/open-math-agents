import OMAStatements.S_mo_195905

open OMA.S_mo_195905

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := by
  intro hmain
  let p : Fin 5 → ℝ × ℝ := fun i => ((i : ℝ), 0)
  have hinj : Function.Injective p := by
    intro i j hij
    have h1 : (i : ℝ) = (j : ℝ) := congrArg Prod.fst hij
    have h2 : (i : ℕ) = (j : ℕ) := Nat.cast_injective h1
    exact Fin.ext h2
  obtain ⟨z, w, hspan, _⟩ := hmain 5 p (by decide) hinj
  let S : AffineSubspace ℝ (Fin 4 → ℝ) :=
    (LinearMap.proj (R := ℝ) (1 : Fin 4)).ker.toAffineSubspace
  have hsub : Set.range (fun i => lift (p i) (z i) (w i)) ⊆ (S : Set (Fin 4 → ℝ)) := by
    rintro _ ⟨i, rfl⟩
    change (lift (p i) (z i) (w i)) 1 = 0
    rfl
  have hle : affineSpan ℝ (Set.range (fun i => lift (p i) (z i) (w i))) ≤ S :=
    affineSpan_le.mpr hsub
  have hmem : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈ S := by
    apply hle
    rw [hspan]
    trivial
  have h10 : (1 : ℝ) = 0 := hmem
  norm_num at h10
