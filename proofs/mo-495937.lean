import OMAStatements.S_mo_495937

open OMA.S_mo_495937

namespace OMA.Sol495937

def x0 : CubeFamily 5 :=
  ![![false, false, false, false, false],
    ![true, false, false, false, false],
    ![false, true, true, false, false],
    ![false, true, false, true, false],
    ![false, false, true, true, false],
    ![false, true, true, true, true]]

def y0 : CubeFamily 5 :=
  ![![false, false, false, false, false],
    ![true, false, false, false, false],
    ![false, true, true, false, false],
    ![false, true, false, true, false],
    ![false, true, false, false, true],
    ![false, true, true, true, true]]

theorem cube_refl {n : ℕ} (x : CubeFamily n) : CubeEquivalent x x :=
  ⟨1, 1, fun _ => false, fun i j => by simp⟩

theorem cube_to_euclid {n : ℕ} {x y : CubeFamily n} (h : CubeEquivalent x y) :
    EuclideanEquivalent x y := by
  obtain ⟨p, q, flip, h⟩ := h
  refine ⟨p, fun i j => ?_⟩
  unfold squareDistance
  rw [← Equiv.sum_comp q (fun k => if x (p i) k = x (p j) k then 0 else 1)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [h i k, h j k]
  cases flip k <;> cases x (p i) (q k) <;> cases x (p j) (q k) <;> simp

theorem euclid_symm {n : ℕ} {x y : CubeFamily n} (h : EuclideanEquivalent x y) :
    EuclideanEquivalent y x := by
  obtain ⟨p, h⟩ := h
  refine ⟨p⁻¹, fun i j => ?_⟩
  have := h (p⁻¹ i) (p⁻¹ j)
  simpa using this.symm

theorem euclid_trans {n : ℕ} {x y z : CubeFamily n} (h1 : EuclideanEquivalent x y)
    (h2 : EuclideanEquivalent y z) : EuclideanEquivalent x z := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨r, hr⟩ := h2
  exact ⟨p * r, fun i j => by rw [← hr i j, ← hp (r i) (r j)]; rfl⟩

theorem count_perm (p : Equiv.Perm (Fin 6)) (c : Fin 6 → Bool) :
    (Finset.univ.filter fun i => c (p i) = true).card =
      (Finset.univ.filter fun i => c i = true).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp p (fun i => if c i = true then 1 else 0)

theorem not_cube : ¬ CubeEquivalent x0 y0 := by
  rintro ⟨p, q, flip, h⟩
  have hy : ∀ j : Fin 5, (Finset.univ.filter fun i : Fin 6 => y0 i j = true).card ≠ 3 := by
    decide
  apply hy (q.symm 1)
  have h1 : ∀ i, y0 i (q.symm 1) =
      if flip (q.symm 1) then !(x0 (p i) 1) else x0 (p i) 1 := by
    intro i
    have := h i (q.symm 1)
    simpa using this
  cases hf : flip (q.symm 1)
  · simp only [h1, hf, Bool.false_eq_true, if_false]
    refine (count_perm p (fun i => x0 i 1)).trans ?_
    decide
  · simp only [h1, hf, if_true]
    refine (count_perm p (fun i => !(x0 i 1))).trans ?_
    decide

end OMA.Sol495937

open OMA.Sol495937 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_495937.main := by
  have hE : EuclideanEquivalent x0 y0 := ⟨Equiv.refl _, by decide⟩
  have hx : FullDimensional x0 := by unfold FullDimensional; decide
  have hy : FullDimensional y0 := by unfold FullDimensional; decide
  refine ⟨⟨x0, y0, hx, hy, hE, not_cube⟩, ?_⟩
  classical
  let g : Set (CubeFamily 5) → Set (CubeFamily 5) :=
    fun s => {z | ∃ w ∈ s, EuclideanEquivalent w z}
  have hg : ∀ x : CubeFamily 5, g {y | CubeEquivalent x y} = {y | EuclideanEquivalent x y} := by
    intro x
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ => euclid_trans (cube_to_euclid hw) hwz, fun hz => ⟨x, cube_refl x, hz⟩⟩
  have hne : ({y | CubeEquivalent x0 y} : Set (CubeFamily 5)) ≠ {y | CubeEquivalent y0 y} :=
    fun h => not_cube (h ▸ cube_refl y0 : y0 ∈ {y | CubeEquivalent x0 y})
  have hEE : ({y | EuclideanEquivalent x0 y} : Set (CubeFamily 5)) =
      {y | EuclideanEquivalent y0 y} := by
    ext z
    exact ⟨fun h => euclid_trans (euclid_symm hE) h, fun h => euclid_trans hE h⟩
  have hB : ∀ x, FullDimensional x → {y | CubeEquivalent x y} ∈ cubeBasisOrbits 5 := fun x hx => by
    unfold cubeBasisOrbits fullDimensionalFamilies
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hsub : euclideanTypes 5 ⊆
      ((cubeBasisOrbits 5).erase {y | CubeEquivalent y0 y}).image g := by
    intro s hs
    unfold euclideanTypes fullDimensionalFamilies at hs
    obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_image]
    by_cases hc : ({y | CubeEquivalent x y} : Set (CubeFamily 5)) = {y | CubeEquivalent y0 y}
    · refine ⟨_, Finset.mem_erase.mpr ⟨hne, hB x0 hx⟩, ?_⟩
      rw [hg, hEE, ← hg y0, ← hc, hg]
    · refine ⟨_, Finset.mem_erase.mpr ⟨hc, ?_⟩, hg x⟩
      unfold cubeBasisOrbits fullDimensionalFamilies
      exact Finset.mem_image.mpr ⟨x, hxF, rfl⟩
  calc (euclideanTypes 5).card
      ≤ (((cubeBasisOrbits 5).erase {y | CubeEquivalent y0 y}).image g).card :=
        Finset.card_le_card hsub
    _ ≤ ((cubeBasisOrbits 5).erase {y | CubeEquivalent y0 y}).card := Finset.card_image_le
    _ < (cubeBasisOrbits 5).card := Finset.card_erase_lt_of_mem (hB y0 hy)
