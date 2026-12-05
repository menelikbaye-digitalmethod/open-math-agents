import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib.Data.Set.Card

-- Reduction EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R2 of Some conjectures about ranks of elliptic curves over Q — finite twentyone lt finrank
-- Credit: @LiJiaHua1024
-- Uniform counting-bound decomposition of the PPVW heuristic (rank > 21 is finite):
-- H1: The count of curves with rank > 21 and naive height <= H is uniformly bounded in H.
-- H2: Northcott finiteness of the bounded naive height set heightLE H for every H.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2

open EllipticCurveRank

def H1 : Prop :=
  ∃ B : ℕ, ∀ H : ℕ, {E ∈ RatEllipticCurve.heightLE H | 21 < E.rank}.ncard ≤ B

def H2 : Prop :=
  ∀ H : ℕ, (RatEllipticCurve.heightLE H).Finite

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank := by
  rintro ⟨B, hB⟩ hfin
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
  let H : ℕ := S.sup RatEllipticCurve.naiveHeight
  have hS_le : (S : Set RatEllipticCurve) ⊆ {E ∈ RatEllipticCurve.heightLE H | 21 < E.rank} := by
    intro E hE
    exact ⟨Finset.«le_sup» (f := RatEllipticCurve.naiveHeight) hE, hSsub hE⟩
  have hfinH : {E ∈ RatEllipticCurve.heightLE H | 21 < E.rank}.Finite :=
    (hfin H).subset fun E hE => hE.1
  have hle : S.card ≤ {E ∈ RatEllipticCurve.heightLE H | 21 < E.rank}.ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hS_le hfinH
  have hB' := hB H
  omega

end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2
