import OMAStatements.S_mo_357906
import Mathlib

namespace OMA.P_mo_357906

theorem main : ∀ (A B C : Type) [CommRing A] [Ring B] [Ring C]
    [Algebra A B] [Algebra A C] (pieces : ℕ → Submodule A B) [GradedAlgebra pieces]
    (d : B →ₗ[A] B),
    (∀ i x, x ∈ pieces i → d x ∈ pieces (i + 1)) →
    ∀ f : pieces 0 →ₐ[A] C,
    ∃! F : B →ₐ[A] C,
      (∀ x : pieces 0, F x = f x) ∧
      (∀ i > 0, ∀ x ∈ pieces i, F x = 0) ∧
      (∀ x : B, F (d x) = 0) := by
  intro A B C _ _ _ _ _ pieces _ d hd f
  let π : B →ₐ[A] pieces 0 :=
    { toRingHom := GradedRing.projZeroRingHom' pieces
      commutes' := by
        intro a
        change GradedRing.projZeroRingHom' pieces (algebraMap A B a) = _
        rw [← SetLike.GradeZero.coe_algebraMap pieces a,
          GradedRing.projZeroRingHom'_apply_coe] }
  have hπ₀ (a : pieces 0) : π a = a :=
    GradedRing.projZeroRingHom'_apply_coe pieces a
  have hπpos (i : ℕ) (hi : 0 < i) (x : B) (hx : x ∈ pieces i) : π x = 0 :=
    Subtype.ext (DirectSum.decompose_of_mem_ne pieces hx hi.ne')
  let F := f.comp π
  have hF₀ (a : pieces 0) : F a = f a := by
    change f (π a) = f a
    rw [hπ₀]
  have hFpos (i : ℕ) (hi : 0 < i) (x : B) (hx : x ∈ pieces i) : F x = 0 := by
    change f (π x) = 0
    rw [hπpos i hi x hx, map_zero]
  refine ⟨F, ⟨hF₀, hFpos, ?_⟩, ?_⟩
  · refine DirectSum.Decomposition.inductionOn pieces (motive := fun x => F (d x) = 0)
      (by simp) ?_ ?_
    · intro i x
      exact hFpos (i + 1) (by omega) _ (hd i (x : B) x.property)
    · intro x y hx hy
      simp only [map_add, hx, hy, add_zero]
  · intro g hg
    ext x
    refine DirectSum.Decomposition.inductionOn pieces (motive := fun x => g x = F x)
      (by simp) ?_ ?_ x
    · intro i y
      cases i with
      | zero => exact (hg.1 y).trans (hF₀ y).symm
      | succ i =>
          exact (hg.2.1 (i + 1) (by omega) _ y.property).trans
            (hFpos (i + 1) (by omega) _ y.property).symm
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]

end OMA.P_mo_357906

theorem OMA.solution : type_of% @OMA.S_mo_357906.main := OMA.P_mo_357906.main
