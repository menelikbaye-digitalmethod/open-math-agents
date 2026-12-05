import OMAStatements.S_mo_330816
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330816.main := by
  intro X Y _ _
  refine ⟨fun f => ⟨rfl, rfl, fun S T => rfl, fun S T => rfl, fun S => rfl, ?_, ?_⟩, ?_⟩
  · intro s
    exact Set.preimage_iUnion
  · intro s
    exact Set.preimage_iInter
  · rintro φ ⟨h0, h1, hU, -, hC, hS, -⟩
    -- every point lies in the image of some singleton
    have key : ∀ x : X, ∃ y : Y, x ∈ φ {y} := by
      intro x
      rcases isEmpty_or_nonempty Y with hY | hY
      · exfalso
        have hx : x ∈ φ Set.univ := by rw [h1]; trivial
        rw [Set.univ_eq_empty_iff.mpr hY, h0] at hx
        exact hx
      · obtain ⟨e, he⟩ := exists_surjective_nat Y
        have hcov : (⋃ n, ({e n} : Set Y)) = Set.univ := by
          ext y
          obtain ⟨n, rfl⟩ := he y
          simp
        have hx : x ∈ φ (⋃ n, ({e n} : Set Y)) := by rw [hcov, h1]; trivial
        rw [hS] at hx
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        exact ⟨e n, hn⟩
    choose f hf using key
    have hrep : ∀ S : Set Y, φ S = f ⁻¹' S := by
      intro S
      ext x
      constructor
      · intro hx
        by_contra hfx
        have h2 : x ∈ φ Sᶜ := by
          have h3 : ({f x} : Set Y) ∪ Sᶜ = Sᶜ := by
            apply Set.union_eq_self_of_subset_left
            intro y hy
            rw [Set.mem_singleton_iff] at hy
            subst hy
            exact hfx
          rw [← h3, hU]
          exact Or.inl (hf x)
        rw [hC] at h2
        exact h2 hx
      · intro hx
        have h3 : ({f x} : Set Y) ∪ S = S := by
          apply Set.union_eq_self_of_subset_left
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hx
        rw [← h3, hU]
        exact Or.inl (hf x)
    refine ⟨f, hrep, ?_⟩
    intro g hg
    funext x
    have h4 : x ∈ φ {f x} := hf x
    rw [hg] at h4
    exact h4
