import Mathlib

/-! The meaning of a subcomplex of the Cartan-Eilenberg complex: curvature formula on exterior generators. https://mathoverflow.net/questions/104258 -/
namespace OMA.S_mo_104258
variable {G : Type*} [LieRing G] [LieAlgebra ℝ G] (K : LieSubalgebra ℝ G) (P : Submodule ℝ G) (h : IsCompl P K.toSubmodule)
noncomputable def B (x y : P) : P := P.projectionOnto _ h ⁅(x:G),(y:G)⁆
noncomputable def curvature (x y : P) : K := ⟨(B K P h x y : G) - ⁅(x:G),(y:G)⁆, by
  have t := K.toSubmodule.neg_mem (Submodule.sub_projection_mem h ⁅(x:G),(y:G)⁆)
  simpa [B, neg_sub] using t⟩
noncomputable def dOne (f : Module.Dual ℝ P) (x y : P) : ℝ := -f (B K P h x y)
noncomputable def dTwo (a : P → P → ℝ) (x y z : P) : ℝ := -a (B K P h x y) z - a (B K P h y z) x - a (B K P h z x) y

theorem main : ∀ (G : Type*) [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G] (K : LieSubalgebra ℝ G) (P : Submodule ℝ G) (h : IsCompl P K.toSubmodule) (inv : ∀ (u : K) (v : P), ⁅(u:G),(v:G)⁆ ∈ P) (f : Module.Dual ℝ P) (x y z : P),
  let R := fun a b c : P => (⟨⁅(curvature K P h a b : G),(c:G)⁆, inv _ _⟩ : P)
  dTwo K P h (dOne K P h f) x y z = f (R x y z + R y z x + R z x y) := by sorry
end OMA.S_mo_104258
