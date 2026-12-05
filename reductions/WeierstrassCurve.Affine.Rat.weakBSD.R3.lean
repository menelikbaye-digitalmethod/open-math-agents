import FormalConjectures.Millennium.BSD
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3 of The Birch and Swinnerton-Dyer (BSD) Conjecture — weakBSD
-- Credit: @rorcores
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split by analytic rank: it separates what is a published theorem from what is open.
-- H1: Hasse-Weil over ℚ with a finite order at s = 1. The L-series has a meromorphic continuation
--     whose order at s = 1 is a natural number. PUBLISHED THEOREM: by modularity (Wiles 1995,
--     Taylor-Wiles 1995, Breuil-Conrad-Diamond-Taylor 2001) L(E, s) is the L-function of a weight 2
--     newform, hence entire, and it is not identically zero.
-- H2: analytic rank 0 implies rank 0. PUBLISHED THEOREM: Kolyvagin (1988-1990), using Gross-Zagier
--     1986 and the non-vanishing theorems of Bump-Friedberg-Hoffstein 1990 and Murty-Murty 1991.
-- H3: analytic rank 1 implies rank 1. PUBLISHED THEOREM: Gross-Zagier 1986 and Kolyvagin (1988-1990).
-- H4: analytic rank n ≥ 2 implies rank n. OPEN in general: this is exactly the part of weak BSD
--     over ℚ that nobody can prove (known only curve by curve in analytic rank 2 and 3).
-- H2, H3 and H4 are stated for every meromorphic continuation L (the order at 1 does not depend
-- on the continuation, by HasseWeil.HasMeromorphicContinuation.unique), so none of them mentions
-- how L was obtained. None of H1, H2, H3 has a Lean proof today: they need formal modularity,
-- Heegner points and Euler systems. They are formalization targets, not open mathematics.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (n : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = n

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 0 →
      Module.finrank ℤ E.Point = 0

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
      Module.finrank ℤ E.Point = 1

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (n : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ n → meromorphicOrderAt L 1 = n →
      Module.finrank ℤ E.Point = n

theorem main : H1 → H2 → H3 → H4 → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro h1 h2 h3 h4 E hE
  obtain ⟨L, n, hL, hn⟩ := h1 E
  refine ⟨L, hL, ?_⟩
  rcases n with _ | _ | n
  · have h := h2 E L hL (by simpa using hn)
    rw [hn, h]
  · have h := h3 E L hL (by simpa using hn)
    rw [hn, h]
  · have h := h4 E L (n + 2) hL (by omega) hn
    rw [hn, h]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
