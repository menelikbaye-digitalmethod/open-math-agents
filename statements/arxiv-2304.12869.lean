import Mathlib

/-!
# Extending equal character fields along cyclotomic inclusions

Gabriel Navarro, Lucas Ruhstorfer, Pham Huu Tiep, and Carolina Vallejo,
*The Field of Values of the Height Zero Characters*, Lemma 2.2(i).
https://arxiv.org/abs/2304.12869

Let p be prime and let n be a positive integer prime to p. If two ordinary
characters generate the same field over the pn-th cyclotomic field, they
also generate the same field over the pm-th cyclotomic field whenever n divides m.
-/

namespace OMA.S_arxiv_2304_12869

noncomputable def cyclotomic (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / n)}

noncomputable def characterField {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range ρ.character)

theorem main : ∀ {G H V W : Type*} [Group G] [Finite G] [Group H] [Finite H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (p n m : ℕ) (hp : p.Prime) (hn : 0 < n) (hm : 0 < m)
    (hpn : ¬ p ∣ n) (hnm : n ∣ m)
    (h : cyclotomic (p * n) ⊔ characterField ρ =
      cyclotomic (p * n) ⊔ characterField σ),
    cyclotomic (p * m) ⊔ characterField ρ =
      cyclotomic (p * m) ⊔ characterField σ := by
  sorry

end OMA.S_arxiv_2304_12869
