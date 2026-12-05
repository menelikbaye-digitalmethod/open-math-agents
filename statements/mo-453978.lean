import Mathlib
/-! # When is a group the same as its profinite completion?
https://mathoverflow.net/questions/453978

This criterion concerns the canonical homomorphism, not an arbitrary abstract isomorphism.
The completion is the inverse limit of all finite quotient groups. Completeness is
expressed by convergence of every proper filter whose residues eventually stabilize.
A nonconvergent Cauchy filter gives a missing point by taking its eventual residues.
-/
namespace OMA.S_mo_453978
open Filter
variable {G : Type*} [Group G]
abbrev Idx (G : Type*) [Group G] := FiniteIndexNormalSubgroup G
abbrev Q (N : Idx G) := G ⧸ N.toSubgroup
abbrev residue (N : Idx G) := QuotientGroup.mk' N.toSubgroup
-- The inverse limit, with compatibility expressed via representatives.
def Lim (G : Type*) [Group G] := {x : (N : Idx G) → Q N // ∀ N M, N ≤ M → ∀ g : G, residue N g = x N → residue M g = x M}
def canon (g : G) : Lim G := ⟨fun N => residue N g, by
  intro N M h k hk
  exact QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp hk))⟩
def CauchyRes (F : Filter G) := ∀ N : Idx G, ∃ q : Q N, ∀ᶠ g in F, residue N g = q
def ConvergesRes (F : Filter G) (g : G) := ∀ N : Idx G, ∀ᶠ k in F, residue N k = residue N g
noncomputable def limits (F : Filter G) (hF : F.NeBot) (h : CauchyRes F) : Lim G := ⟨fun N => (h N).choose, by
  intro N M hNM g hg
  obtain ⟨k,hk,hm⟩ := (((h N).choose_spec).and (h M).choose_spec).exists
  exact (QuotientGroup.eq.mpr (hNM (QuotientGroup.eq.mp (hg.trans hk.symm)))).trans hm⟩
theorem main : (Function.Bijective (canon (G := G)) ↔ (∀ g : G, g ≠ 1 → ∃ N : Idx G, g ∉ N.toSubgroup) ∧ (∀ F : Filter G, F.NeBot → CauchyRes F → ∃ g, ConvergesRes F g)) ∧ (∀ (F : Filter G) (hn : F.NeBot) (hc : CauchyRes F), (¬ ∃ g, ConvergesRes F g) → limits F hn hc ∉ Set.range canon) := by sorry
end OMA.S_mo_453978
