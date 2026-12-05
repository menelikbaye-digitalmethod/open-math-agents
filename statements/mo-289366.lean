import Mathlib

/-!
Source: https://mathoverflow.net/questions/289366

What is the group module on normalized pair symbols with the action determined
by the two-cocycle identity? It is the tensor square over the integers of the
augmentation ideal, with the group acting on both tensor factors.

The free abelian group on nonidentity pairs has basis symbols a(g,h). A
symbol with an identity entry is zero. The displayed action on the free
group extends the formula from the question by integer linearity. The
additive group of the integral group ring consists of finitely supported
integer coefficients on the group. The augmentation sums those coefficients,
and translation multiplies each supporting group element on the left.
The isomorphism is specified on the tautological cocycle as well as
intertwining the actions. The MathOverflow comments mention dimension
shifting but do not identify the normalized tensor square with this action.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_289366

open scoped TensorProduct

abbrev Index (G : Type*) [Group G] := {g : G // g ≠ 1}
abbrev Pairs (G : Type*) [Group G] := (Index G × Index G) →₀ ℤ

noncomputable def symbol {G : Type*} [Group G] (g h : G) : Pairs G := by
  classical
  exact if hg : g ≠ 1 then
    if hh : h ≠ 1 then Finsupp.single (⟨g,hg⟩,⟨h,hh⟩) 1 else 0 else 0

noncomputable def act {G : Type*} [Group G] (k : G) : Pairs G →ₗ[ℤ] Pairs G :=
  Finsupp.linearCombination ℤ fun i : Index G × Index G =>
    symbol (k*i.1.val) i.2.val - symbol k (i.1.val*i.2.val) + symbol k i.1.val

noncomputable def aug (G : Type*) : (G →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

noncomputable abbrev I (G : Type*) := LinearMap.ker (aug G)

noncomputable def delta {G : Type*} [Group G] (g : G) : I G :=
  ⟨Finsupp.single g 1 - Finsupp.single 1 1, by simp [LinearMap.mem_ker,aug]⟩

noncomputable def leftShift {G : Type*} [Group G] (k : G) : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun h => Finsupp.single (k*h) 1

noncomputable def translate {G : Type*} [Group G] (k : G) : I G →ₗ[ℤ] I G :=
  ((leftShift k).comp (I G).subtype).codRestrict (I G) (by
    intro x
    have H : (aug G).comp (leftShift k) = aug G := by ext i; simp [aug,leftShift]
    exact (LinearMap.congr_fun H x.val).trans x.property)

theorem main : ∀ (G : Type*) [Group G] [Finite G],
    ∃ e : Pairs G ≃ₗ[ℤ] (I G ⊗[ℤ] I G),
      (∀ g h : G, e (symbol g h) = delta g ⊗ₜ[ℤ] (delta (g*h) - delta g)) ∧
      ∀ (k : G) (x : Pairs G),
        e (act k x) = TensorProduct.map (translate k) (translate k) (e x) := by
  sorry

end OMA.S_mo_289366

