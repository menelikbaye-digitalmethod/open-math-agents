import OMAStatements.S_mo_92596
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92596.main) := by
  intro hmain
  let E : Set (Fin 3 → ZMod 2) := {e | e 0 + e 1 + e 2 = 0}
  have hE_ne : E.Nonempty := ⟨0, by simp [E]⟩
  have hvt : OMA.S_mo_92596.VertexTransitive E := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    let π : Equiv.Perm (Fin 3) := Equiv.swap i j
    let δ : Fin 3 → ZMod 2 := fun m =>
      if m = j ∨ m = (if j = 0 then 1 else 0) then b - a else 0
    have hδ_sum : δ 0 + δ 1 + δ 2 = 0 := by
      dsimp only [δ]
      fin_cases j <;> (revert a b; decide)
    have hδ_j : a + δ j = b := by
      dsimp only [δ]
      rw [if_pos (Or.inl rfl)]
      ring
    let σ : Equiv.Perm (Fin 3 × ZMod 2) :=
      { toFun := fun p => (π p.1, p.2 + δ (π p.1))
        invFun := fun p => (π.symm p.1, p.2 - δ p.1)
        left_inv := fun ⟨m, v⟩ => by simp
        right_inv := fun ⟨m, v⟩ => by simp }
    refine ⟨σ, fun e he => ?_, ?_⟩
    · let e' : Fin 3 → ZMod 2 := fun m => e (π.symm m) + δ m
      have he' : e' ∈ E := by
        have hperm : e (π.symm 0) + e (π.symm 1) + e (π.symm 2) = 0 := by
          have hs : ∑ m : Fin 3, e (π.symm m) = ∑ m : Fin 3, e m := Equiv.sum_comp π.symm e
          have he0 : e 0 + e 1 + e 2 = 0 := he
          rw [Fin.sum_univ_three, Fin.sum_univ_three, he0] at hs
          exact hs
        change (e (π.symm 0) + δ 0) + (e (π.symm 1) + δ 1) + (e (π.symm 2) + δ 2) = 0
        calc (e (π.symm 0) + δ 0) + (e (π.symm 1) + δ 1) + (e (π.symm 2) + δ 2)
            = (e (π.symm 0) + e (π.symm 1) + e (π.symm 2)) + (δ 0 + δ 1 + δ 2) := by ring
          _ = 0 := by rw [hperm, hδ_sum, add_zero]
      refine ⟨e', he', ?_⟩
      ext ⟨m, v⟩
      simp only [OMA.S_mo_92596.edgeVerts, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, h⟩
        exact ⟨π k, by simpa [σ, e'] using h⟩
      · rintro ⟨k, h⟩
        exact ⟨(π.symm k, e (π.symm k)), ⟨π.symm k, rfl⟩, by simpa [σ, e'] using h⟩
    · change (π i, a + δ (π i)) = (j, b)
      have hπi : π i = j := Equiv.swap_apply_left i j
      rw [hπi, hδ_j]
  obtain ⟨M, hME, hcov⟩ := hmain 3 (ZMod 2) E hE_ne hvt
  obtain ⟨e₀, ⟨he₀M, he₀0⟩, _⟩ := hcov (0, 0)
  obtain ⟨e₁, ⟨he₁M, he₁0⟩, _⟩ := hcov (0, 1)
  have hne_e : e₀ ≠ e₁ := fun h => by
    dsimp only at he₀0 he₁0
    have : (0 : ZMod 2) = 1 := by rw [← he₀0, h, he₁0]
    exact absurd this (by decide)
  have hne_i : ∀ i : Fin 3, e₀ i ≠ e₁ i := fun i hi => by
    obtain ⟨_, _, huniq⟩ := hcov (i, e₀ i)
    exact hne_e ((huniq e₀ ⟨he₀M, rfl⟩).trans (huniq e₁ ⟨he₁M, hi.symm⟩).symm)
  have hsum1 : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
  have h0 : e₀ 0 + e₀ 1 + e₀ 2 = 0 := hME he₀M
  have h1 : e₁ 0 + e₁ 1 + e₁ 2 = 0 := hME he₁M
  have htot : (e₀ 0 + e₁ 0) + (e₀ 1 + e₁ 1) + (e₀ 2 + e₁ 2) = 0 := by
    calc (e₀ 0 + e₁ 0) + (e₀ 1 + e₁ 1) + (e₀ 2 + e₁ 2)
        = (e₀ 0 + e₀ 1 + e₀ 2) + (e₁ 0 + e₁ 1 + e₁ 2) := by ring
      _ = 0 := by rw [h0, h1, add_zero]
  rw [hsum1 _ _ (hne_i 0), hsum1 _ _ (hne_i 1), hsum1 _ _ (hne_i 2)] at htot
  exact absurd htot (by decide)
