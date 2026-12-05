import Mathlib
/-! # When do quotients of G-vector bundles exist?
https://mathoverflow.net/questions/477263 -/
namespace OMA.S_mo_477263
open Bundle Manifold
open scoped ContDiff
variable {G B : Type*} [Group G] [MulAction G B]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {H K : Type*} [TopologicalSpace H] [TopologicalSpace K] (I : ModelWithCorners ℝ V H) (J : ModelWithCorners ℝ W K)
variable [TopologicalSpace G] [ChartedSpace K G] [LieGroup J ∞ G] [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [ParacompactSpace B]
variable {F D L : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
variable (E Q T : B → Type*) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, AddCommGroup (Q b)] [∀ b, Module ℝ (Q b)] [∀ b, AddCommGroup (T b)] [∀ b, Module ℝ (T b)]
variable [∀ b, TopologicalSpace (E b)] [∀ b, TopologicalSpace (Q b)] [∀ b, TopologicalSpace (T b)] [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace D Q)] [TopologicalSpace (TotalSpace L T)] [FiberBundle F E] [FiberBundle D Q] [FiberBundle L T] [VectorBundle ℝ F E] [VectorBundle ℝ D Q] [VectorBundle ℝ L T] [ContMDiffVectorBundle ∞ F E I] [ContMDiffVectorBundle ∞ D Q I] [ContMDiffVectorBundle ∞ L T I]
def Acts (a : ∀ (g : G) (b : B), E b →ₗ[ℝ] E (g • b)) : Prop :=
  ContMDiff (J.prod (I.prod 𝓘(ℝ,F))) (I.prod 𝓘(ℝ,F)) ∞ (fun p : G × TotalSpace F E => (⟨p.1 • p.2.1, a p.1 p.2.1 p.2.2⟩ : TotalSpace F E)) ∧
  (∀ b x, (⟨1 • b, a 1 b x⟩ : TotalSpace F E) = ⟨b,x⟩) ∧
  ∀ g h b x, (⟨(g*h) • b, a (g*h) b x⟩ : TotalSpace F E) = ⟨g • h • b, a g _ (a h b x)⟩
def SmoothMap (f : ∀ b, E b →ₗ[ℝ] Q b) : Prop := ContMDiff (I.prod 𝓘(ℝ,F)) (I.prod 𝓘(ℝ,D)) ∞ (fun x : TotalSpace F E => (⟨x.1,f x.1 x.2⟩ : TotalSpace D Q))
noncomputable def shear (t : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  ((LinearMap.fst ℝ ℝ ℝ) + t • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)
/-- Present the ordinary quotient by its projection and a smooth (not equivariant) right inverse, available by an ordinary bundle metric. The shear representation shows that an equivariant splitting need not exist. -/
theorem main : (∀ (S : ∀ b, Submodule ℝ (E b)) (q : ∀ b, E b →ₗ[ℝ] Q b) (s : ∀ b, Q b →ₗ[ℝ] E b),
  (∀ b, LinearMap.ker (q b) = S b) → (∀ b x, q b (s b x) = x) → SmoothMap (F:=F) (D:=D) I E Q q → SmoothMap (F:=D) (D:=F) I Q E s → ∀ (a : ∀ (g : G) b, E b →ₗ[ℝ] E (g • b)), Acts (F:=F) I J E a → (∀ g b x, x ∈ S b → a g b x ∈ S (g • b)) → ∃! c : ∀ (g : G) b, Q b →ₗ[ℝ] Q (g • b), Acts (F:=D) I J Q c ∧ (∀ g b x, c g b (q b x) = q _ (a g b x)) ∧ ∀ (d : ∀ (g : G) b, T b →ₗ[ℝ] T (g • b)), Acts (F:=L) I J T d → ∀ (f : ∀ b, E b →ₗ[ℝ] T b), SmoothMap (F:=F) (D:=L) I E T f → (∀ g b x, f _ (a g b x) = d g b (f b x)) → (∀ b, S b ≤ LinearMap.ker (f b)) → ∃! k : ∀ b, Q b →ₗ[ℝ] T b, SmoothMap (F:=D) (D:=L) I Q T k ∧ (∀ g b x, k _ (c g b x) = d g b (k b x)) ∧ ∀ b x, k b (q b x) = f b x) ∧
  (ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => shear p.1 p.2) ∧ (∀ x, shear 0 x = x) ∧ (∀ t u x, shear (t+u) x = shear t (shear u x)) ∧ (∀ t x, (shear t x).2 = x.2) ∧ ¬ ∃ s : ℝ →ₗ[ℝ] (ℝ × ℝ), (∀ y, (s y).2 = y) ∧ ∀ t y, shear t (s y) = s y) := by sorry
end OMA.S_mo_477263
