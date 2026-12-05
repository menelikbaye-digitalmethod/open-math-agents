import OMAStatements.S_mo_199171

open OMA.S_mo_199171

private lemma ones_covers :
    ∀ x : Cube 3, hammingDist x 0 = 2 → hammingDist x 1 ≤ 1 := by
  decide +kernel

private lemma no_sphere_center :
    ∀ c : Cube 3, hammingDist c 0 = 2 →
      ∃ x : Cube 3, hammingDist x 0 = 2 ∧ 1 < hammingDist x c := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199171.main) := by
  intro hall
  obtain ⟨X, L, hX, hcover, hmin⟩ := hall 3 2 1 (by decide) (by decide)
  have hsingle : Covers 2 1 ({1} : Finset (Cube 3)) :=
    fun x hx => ⟨1, Finset.mem_singleton_self _, ones_covers x hx⟩
  have hcard : X.card ≤ 1 := by simpa using hmin _ hsingle
  obtain ⟨c, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
  let x₀ : Cube 3 := ![1, 1, 0]
  have hx₀ : hammingDist x₀ 0 = 2 := by decide +kernel
  obtain ⟨d, hd, _⟩ := hcover x₀ hx₀
  have hdc : d = c := Finset.mem_singleton.mp (hsub hd)
  have hc : hammingDist c 0 = 2 := hdc ▸ ((hX d).mp hd).1
  obtain ⟨x, hx, hfar⟩ := no_sphere_center c hc
  obtain ⟨u, hu, hnear⟩ := hcover x hx
  have huc : u = c := Finset.mem_singleton.mp (hsub hu)
  exact hfar.not_ge (huc ▸ hnear)
