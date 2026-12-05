import OMAStatements.S_mo_496976
import Mathlib
open OMA.S_mo_496976

private theorem unit_le {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {x : R} {i : A} (j : A) (h : algebraMap R A x * i = 1) (hx : IsUnit x) : pole R i ≤ pole R j := by
  obtain ⟨u,rfl⟩ := hx
  apply Algebra.adjoin_le
  rw [Set.singleton_subset_iff]
  have e : i = algebraMap R A (↑u⁻¹ : R) := calc
    i = algebraMap R A (↑u⁻¹ * ↑u : R) * i := by simp
    _ = algebraMap R A (↑u⁻¹ : R) := by rw [map_mul, mul_assoc,h,mul_one]
  rw [e]; exact (pole R j).algebraMap_mem _

theorem OMA.solution : type_of% @OMA.S_mo_496976.main := by
  constructor
  · intro R A _ _ _ x y i j hx hy hgen
    have ker (f : A) : mixed (R := R) i j f = 0 ↔ ∃ u ∈ pole R i, ∃ v ∈ pole R j, u + v = f := by
      simp only [mixed, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
      rfl
    refine ⟨ker, ?_⟩
    intro h f
    apply (ker f).mpr
    rcases h with h|h
    · rw [sup_eq_right.mpr (unit_le j hx h)] at hgen
      exact ⟨0,zero_mem _,f,by rw [hgen]; trivial,zero_add _⟩
    · rw [sup_eq_left.mpr (unit_le i hy h)] at hgen
      exact ⟨f,by rw [hgen]; trivial,0,zero_mem _,add_zero _⟩
  constructor
  · intro h
    change Submodule.Quotient.mk _ = 0 at h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at h
    obtain ⟨u,hu,v,hv,he⟩ := h
    have e := congrArg (fun f : L => f (-1,-1)) he
    have a := hu (-1,-1) (by decide)
    have b := hv (-1,-1) (by decide)
    simp [a,b] at e
  · apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply Submodule.add_mem_sup
    · intro i hi
      apply Finsupp.single_eq_of_ne
      rintro rfl
      exact hi (by decide)
    · intro i hi
      apply Finsupp.single_eq_of_ne
      rintro rfl
      exact hi (by decide)
