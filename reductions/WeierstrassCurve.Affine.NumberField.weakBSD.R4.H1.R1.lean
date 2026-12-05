import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1 (Hasse-Weil meromorphic
-- continuation for every elliptic curve over every number field).
--
-- The universal quantifier over number fields is split by the degree [K : Q].
-- H1 is the degree-one case: every such field is Q-like, so continuation
-- follows from the modularity theorem over Q plus ring-isomorphism transport
-- of local Euler factors and L-functions. H2 is the higher-degree case, the
-- remaining open core (modularity over higher-degree fields). Every number
-- field has degree one or greater than one, so H1 and H2 jointly recover H1.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.H1 := by
  intro h1 h2 K _ _ _ E _
  by_cases hdeg : Module.finrank ℚ K = 1
  · exact @h1 K _ _ _ E _ hdeg
  · have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hlt : 1 < Module.finrank ℚ K := lt_of_le_of_ne hpos (Ne.symm hdeg)
    exact @h2 K _ _ _ E _ hlt

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1
