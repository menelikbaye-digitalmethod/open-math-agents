import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1
import Mathlib

/-!
# Serre's dimension inequality and the vanishing theorem, split

Reduction of the step `SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H3`
(prime quotients of a complete regular local ring) into its two independent components:

1. `H1`: Serre's dimension inequality `dim (S ⧸ P) + dim (S ⧸ Q) ≤ dim S` for prime ideals
   `P`, `Q` of a complete regular local ring `S` with `(S ⧸ P) ⊗[S] (S ⧸ Q)` of finite length.
   Classical: the height inequality `ht (P ⊔ Q) ≤ ht P + ht Q` in the Cohen–Macaulay local
   ring `S`, the catenary dimension formula of a regular local ring, and `ht 𝔪 = dim S`,
   given that finite length forces `P ⊔ Q` to be `𝔪`-primary.
2. `H2`: the Roberts / Gillet–Soulé vanishing theorem for prime quotients: if moreover the
   dimensions are complementary with room to spare, then `χ_S(S ⧸ P, S ⧸ Q) = 0`.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1

open IsLocalRing
open scoped TensorProduct

/-- Serre's dimension inequality for prime quotients of a complete regular local ring:
if `(S ⧸ P) ⊗[S] (S ⧸ Q)` has finite length then `dim (S ⧸ P) + dim (S ⧸ Q) ≤ dim S`. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ≤ ringKrullDim S

/-- The Roberts / Gillet–Soulé vanishing theorem for prime quotients of a complete regular
local ring: if the dimensions of the two prime quotients sum to strictly less than the
dimension of `S`, then the intersection multiplicity vanishes. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    (ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0)

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1.H3 := by
  intro h1 h2 S _ _ _ P Q _ _ hfin
  unfold H1 at h1
  unfold H2 at h2
  exact ⟨h1 S P Q hfin, h2 S P Q hfin⟩

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H3_R1
-- refresh: re-trigger check-proof (this PR was opened 2026-11-29T18:19Z inside the 17:00-20:00Z window when the workflow created no runs, so it never received its initial check)
