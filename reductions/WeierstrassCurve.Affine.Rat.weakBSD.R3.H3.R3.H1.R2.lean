import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R2

-- Friedberg–Hoffstein's nonvanishing theorem with prescribed local data,
-- applied to the Dirichlet twists of the modular L-series. Normalize at s = 1.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
  ∃ d : ℤ, d < 0 ∧ Squarefree d.natAbs ∧ (∀ p : ℕ, p.Prime → p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den → (p : ℤ)^3 ∣ 1-d) ∧ ∃ F : ℂ → ℂ,
    (∀ z, AnalyticAt ℂ F z) ∧ F 1 ≠ 0 ∧
    ∀ z : ℂ, 3/2 < z.re → F z = LSeries (fun n : ℕ => ((jacobiSym (n : ℤ) d.natAbs : ℤ) : ℂ) * (E.LFunction n : ℂ)) z

-- Quadratic twisting of the local Euler factors. At primes dividing the
-- fundamental discriminant the original curve is good and the twist is additive.
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (d : ℤ),
  d < 0 → Squarefree d.natAbs → (∀ p : ℕ, p.Prime → p ∣ 2 * E.Δ.num.natAbs * E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den → (p : ℤ)^3 ∣ 1-d) →
  (fun n : ℕ => ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).LFunction n : ℂ)) = (fun n : ℕ => ((jacobiSym (n : ℤ) d.natAbs : ℤ) : ℂ) * (E.LFunction n : ℂ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.H1 := by
  intro ha he E _ L hL h1
  obtain ⟨d,hd,hs,hc,F,hF,hn,hz⟩ := ha E L hL h1
  have hcont : HasseWeil.HasAnalyticContinuation (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) F := by
    refine ⟨hF, fun z h => ?_⟩
    change F z = LSeries (fun n : ℕ => ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).LFunction n : ℂ)) z
    rw [he E d hd hs hc]
    exact hz z h

  refine ⟨d,hd,?_,F,hcont.hasMeromorphicContinuation,?_⟩
  · intro p hp hpB
    have hh := hc p hp hpB
    refine ⟨?_,1,by simpa using hh⟩
    intro hpd
    have hu := (dvd_pow_self (p : ℤ) (by decide : 3 ≠ 0)).trans hh
    have hdiv : (p : ℤ) ∣ 1 := by simpa using dvd_add hu hpd
    exact hp.not_dvd_one (by exact_mod_cast hdiv)
  · rw [(hF 1).meromorphicOrderAt_eq, (hF 1).analyticOrderAt_eq_zero.mpr hn]
    rfl

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H1_R2
