import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group

namespace OMA.S_arxiv_2610_04634

abbrev x : FreeGroup Bool := FreeGroup.of false
abbrev h : FreeGroup Bool := FreeGroup.of true

def lowerEnd (p N : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then h ^ (-N) * x ^ (-p) else x

def upperEnd (N : ℤ) : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then h ^ (-N) else h * x

/-- Baykur, arXiv:2610.04634v2, proof of Lemma 5. The two end maps before
reattaching the band are injective and agree on the common boundary word,
whose image has infinite order. The source allows p equal to either sign,
and the group calculation holds for any integer p. -/
theorem main : ∀ (p N : ℤ), N ≠ 0 →
    Function.Injective (lowerEnd p N) ∧ Function.Injective (upperEnd N) ∧
    lowerEnd p N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x ∧
    upperEnd N (h * x⁻¹ * h⁻¹ * x) = h ^ (-N) * x⁻¹ * h ^ N * x ∧
    ∀ n : ℤ, (h ^ (-N) * x⁻¹ * h ^ N * x) ^ n = 1 → n = 0 := by
  sorry

end OMA.S_arxiv_2610_04634
