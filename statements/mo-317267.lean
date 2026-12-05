import Mathlib

/-! # Hecke operators that lower level
https://mathoverflow.net/questions/317267 -/
namespace OMA.S_mo_317267
open UpperHalfPlane Filter Asymptotics
open scoped MatrixGroups Manifold
abbrev G := SL(2, ℤ)
def Regular (f : ℍ → ℂ) : Prop := ∀ a : G,
  MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℍ => f (a • z)) ∧
  ∃ b : ℝ, (fun z : ℍ => f (a • z)) =O[UpperHalfPlane.atImInfty] (fun z => Real.exp (b * z.im))
def Weak (n : ℕ) (f : ℍ → ℂ) : Prop := Regular f ∧ ∀ a ∈ CongruenceSubgroup.Gamma n, ∀ z : ℍ, f (a • z) = f z
abbrev red (N : ℕ) := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))
abbrev Image (M N : ℕ) := (CongruenceSubgroup.Gamma M).map (red N)
noncomputable instance imageFintype (M N : ℕ) [NeZero N] : Fintype (Image M N) := Fintype.ofFinite _
theorem main : ∀ M N : ℕ, [NeZero M] → [NeZero N] → M ∣ N → ∃ r : Image M N → G,
  (∀ i, r i ∈ CongruenceSubgroup.Gamma M ∧ red N (r i) = i.val) ∧
  ∀ f : ℍ → ℂ, Weak N f → Weak M (fun z => ∑ i, f (r i • z)) := by sorry
end OMA.S_mo_317267
