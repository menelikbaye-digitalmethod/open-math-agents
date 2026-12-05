import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1
import Mathlib

/-!
# Pole-Freeness on the Critical Strip via Entire Analytic Continuation and Meromorphic Identity

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R1.H2` (every meromorphic
continuation `G` of `E.LSeries` on `{z | 1/2 < z.re}` has `0 ≤ meromorphicOrderAt G z`
for `1/2 < z.re ≤ 3/2`) to two canonical hypotheses:

- `H1` (Hasse-Weil entire analytic continuation): every elliptic curve `E` over a number
  field `K` admits an entire analytic function `F : ℂ → ℂ` agreeing with `E.LSeries` on
  `{z : ℂ | 3 / 2 < z.re}`.
- `H2` (Meromorphic order invariance on the connected half-plane `{z | 1/2 < z.re}`):
  if `F` is analytic on `{z | 1/2 < z.re}`, `G` is meromorphic on `{z | 1/2 < z.re}`, and
  `F = G` on `{z | 3 / 2 < z.re}`, then `meromorphicOrderAt G z = meromorphicOrderAt F z`
  for all `1 / 2 < z.re`.

In `main`, we deduce `0 ≤ meromorphicOrderAt F z` from `AnalyticAt.meromorphicOrderAt_nonneg`
and transfer it to `G` via `H2`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1

/-- Hasse-Weil analytic continuation: `E.LSeries` extends to an entire analytic function
`F : ℂ → ℂ` on `ℂ`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ F : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 3 / 2 < z.re → F z = E.LSeries z

/-- Meromorphic identity principle for orders on `{z : ℂ | 1 / 2 < z.re}`: an analytic
function `F` and a meromorphic function `G` agreeing on `{z | 3 / 2 < z.re}` have the same
`meromorphicOrderAt` everywhere on `{z | 1 / 2 < z.re}`. -/
def H2 : Prop :=
  ∀ (F G : ℂ → ℂ),
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ F z) →
    MeromorphicOn G {z : ℂ | 1 / 2 < z.re} →
    (∀ z : ℂ, 3 / 2 < z.re → F z = G z) →
    ∀ z : ℂ, 1 / 2 < z.re → meromorphicOrderAt G z = meromorphicOrderAt F z

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ G hG_mero hG_eq z hz_gt _
  obtain ⟨F, hF_ana, hF_eq⟩ := h1 K E
  have hFG : ∀ w : ℂ, 3 / 2 < w.re → F w = G w := fun w hw ↦ (hF_eq w hw).trans (hG_eq w hw).symm
  have hord_eq : meromorphicOrderAt G z = meromorphicOrderAt F z :=
    h2 F G (fun w _ ↦ hF_ana w) hG_mero hFG z hz_gt
  rw [hord_eq]
  exact (hF_ana z).meromorphicOrderAt_nonneg

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R1_H2_R1
