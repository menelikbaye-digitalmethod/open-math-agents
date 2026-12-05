import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture.R1 of Some conjectures about ranks of elliptic curves over Q — unbounded rank conjecture
-- Credit: @LiJiaHua1024
-- Model-normalization decomposition of the unbounded rank conjecture over Q:
-- H1: Unbounded Mordell-Weil rank among arbitrary elliptic Weierstrass curves over Q.
-- H2: Every elliptic Weierstrass curve over Q admits a reduced short-Weierstrass model in
--     RatEllipticCurve of at least the same Mordell-Weil rank.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1

open EllipticCurveRank

def H1 : Prop :=
  ∀ n : ℕ, ∃ (E : WeierstrassCurve.Affine ℚ) (_ : E.IsElliptic), n ≤ Module.finrank ℤ E.Point

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ E' : RatEllipticCurve, Module.finrank ℤ E.Point ≤ E'.rank

theorem main : H1 → H2 → type_of% @EllipticCurveRank.RatEllipticCurve.unbounded_rank_conjecture := by
  intro h1 h2 n
  obtain ⟨E, hE, hn⟩ := h1 n
  obtain ⟨E', hle⟩ := h2 E
  exact ⟨E', le_trans hn hle⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1
