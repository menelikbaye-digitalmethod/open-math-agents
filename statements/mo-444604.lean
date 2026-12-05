import Mathlib
/-! # Picard group of a DM-stack
https://mathoverflow.net/questions/444604

Affine finite constant quotient presentation: after trivializing a line upstairs,
its descent data are unit-valued crossed characters. Changing trivialization
is exactly the relation below. Thus this quotient models the pullback kernel. -/
namespace OMA.S_mo_444604
variable {k A G : Type} [Field k] [CommRing A] [Algebra k A] [Group G]
def Coc (s : G →* (A ≃ₐ[k] A)) := {c : G → Aˣ // ∀ g h, c (g*h) = c g * Units.map (s g).toMonoidHom (c h)}
def change (s : G →* (A ≃ₐ[k] A)) (c d : Coc s) : Prop := ∃ u : Aˣ, ∀ g, d.val g * u = c.val g * Units.map (s g).toMonoidHom u
/-- Necessary affine instance of the proposed finite-kernel assertion for étale presentations of separated quasi-compact DM stacks. -/
theorem main : ∀ (k A G : Type) [Field k] [CommRing A] [Algebra k A] [Group G] [Finite G] (s : G →* (A ≃ₐ[k] A)), Finite (Quot (change s)) := by sorry
end OMA.S_mo_444604
