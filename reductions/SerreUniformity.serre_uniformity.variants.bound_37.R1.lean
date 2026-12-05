import FormalConjectures.Paper.SerreUniformity

/-! Reduction of the explicit `37` form of Serre uniformity over `ℚ` into the
general existence of some uniform bound (`H1`) and the effective verification of the
intermediate primes below that eventual bound (`H2`).

The point of the split is that the general uniformity theorem is asymptotic and does not by
itself identify the constant, while the complementary input is confined to primes in the
finite interval `(37, C]` for the threshold `C` supplied by the asymptotic theorem. -/

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1

open SerreUniformity

/-- Serre uniformity with an unspecified rational bound. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p

/-- Effective completion of the intermediate primes `(37, C]`, relative to a proof
that `C` is a uniform bound. -/
def H2 : Prop :=
  ∀ C : ℕ,
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → HasFullTorsionAction E p) →
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
      ∀ p : ℕ, p.Prime → 37 < p → p ≤ C → HasFullTorsionAction E p

theorem main : H1 → H2 →
    type_of% @SerreUniformity.serre_uniformity.variants.bound_37 := by
  intro hgeneral hbridge E _hE hncm p hp hp37
  obtain ⟨C, hC⟩ := hgeneral
  by_cases hlt : C < p
  · exact hC E hncm p hp hlt
  · exact hbridge C hC E hncm p hp hp37 (le_of_not_gt hlt)

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1
