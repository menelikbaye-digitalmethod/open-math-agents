import Mathlib

/-! Source: Anderia, https://mathoverflow.net/questions/219953 (CC BY-SA).
An extended ideal is the image of a coefficient ideal under the constant
polynomial embedding. Semilocality means there are finitely many maximal ideals. -/

namespace OMA.S_mo_219953

theorem main : ∃ (R : Type) (_ : CommRing R), Finite (MaximalSpectrum R) ∧
    ¬ IsNoetherianRing R ∧ {e : R | IsIdempotentElem e}.Finite ∧
    ∃ I : Ideal (Polynomial R), (∀ J : Ideal R, I ≠ J.map Polynomial.C) ∧
      {e : Polynomial R ⧸ I | IsIdempotentElem e}.Infinite := by sorry

end OMA.S_mo_219953
