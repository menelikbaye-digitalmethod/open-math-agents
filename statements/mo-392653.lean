import Mathlib
/-! # Trace map on rational points of elliptic curves
Source: https://mathoverflow.net/questions/392653

Prime-by-prime criterion: it suffices to test surjectivity modulo each prime
factor of the extension degree (the order of the Galois group).
-/
namespace OMA.S_mo_392653
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [DecidableEq K] [DecidableEq L]
noncomputable def inc (E : WeierstrassCurve K) :=
  Point.map (W' := E) (Algebra.ofId K L)
noncomputable def tr (E : WeierstrassCurve K) (P : (E.baseChange L).toAffine.Point) :
    (E.baseChange L).toAffine.Point := by
  classical
  exact ∑ s : L ≃ₐ[K] L, Point.map (W' := E) s.toAlgHom P

theorem main : ∀ (E : WeierstrassCurve K) [E.IsElliptic],
    (∃ P : (E.baseChange K).toAffine.Point, ¬ IsOfFinAddOrder P) →
    ((∀ P, ∃ Q, tr E Q = inc (L := L) E P) ↔
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (L ≃ₐ[K] L) →
      ∀ P, ∃ Q R, inc (L := L) E P = tr E Q + p • inc E R) := by sorry
end OMA.S_mo_392653
