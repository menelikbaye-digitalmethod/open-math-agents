import Mathlib

/-! # Relation between equivariant geometry and representation theory (of geometric objects)
Source: https://mathoverflow.net/questions/438082
-/

open scoped ContDiff

namespace OMA.S_mo_438082

section
variable {G M : Type*} [Group G] [MulAction G M]
variable (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]

/-- Objects are points of `M`; an arrow out of `x` is labelled by `g` and
has target `g • x`. Composition of labels is multiplication. -/
structure ActionGroupoidRep where
  map : ∀ (g : G) (x : M), E x →ₗ[ℝ] E (g • x)
  identity : ∀ x (v : E x),
    (⟨1 • x, map 1 x v⟩ : Sigma E) = ⟨x, v⟩
  composition : ∀ g h x (v : E x),
    (⟨(g * h) • x, map (g * h) x v⟩ : Sigma E) =
      ⟨g • (h • x), map g (h • x) (map h x v)⟩

/-- A group action on the total space, covering the action on the base and
linear on each fiber. -/
structure EquivariantBundleAction where
  action : MulAction G (Sigma E)
  covers : ∀ g (p : Sigma E), (action.smul g p).1 = g • p.1
  linear : ∀ g x, ∃ L : E x →ₗ[ℝ] E (g • x), ∀ v : E x,
    action.smul g ⟨x, v⟩ = ⟨g • x, L v⟩
end

/-- The correspondence respects joint smoothness, measured on the total space. -/
theorem main :
    ∀ {G M : Type} [Group G] [MulAction G M]
      (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace G] [TopologicalSpace (Sigma E)]
      {HG HT : Type} [TopologicalSpace HG] [TopologicalSpace HT]
      {VG VT : Type} [NormedAddCommGroup VG] [NormedSpace ℝ VG]
      [NormedAddCommGroup VT] [NormedSpace ℝ VT]
      (IG : ModelWithCorners ℝ VG HG) (IT : ModelWithCorners ℝ VT HT)
      [ChartedSpace HG G] [ChartedSpace HT (Sigma E)],
      ∃ F : {A : EquivariantBundleAction (G := G) E //
          ContMDiff (IG.prod IT) IT ∞ (fun p : G × Sigma E => A.action.smul p.1 p.2)} ≃
        {R : ActionGroupoidRep (G := G) E //
          ContMDiff (IG.prod IT) IT ∞ (fun p : G × Sigma E =>
            (⟨p.1 • p.2.1, R.map p.1 p.2.1 p.2.2⟩ : Sigma E))},
        ∀ A g x (v : E x),
          (⟨g • x, (F A).val.map g x v⟩ : Sigma E) = A.val.action.smul g ⟨x, v⟩ := by sorry

end OMA.S_mo_438082
