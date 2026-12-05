import Mathlib

/-! Source: Atrorow Benozet, https://mathoverflow.net/questions/265086 (CC BY-SA). -/

namespace OMA.S_mo_265086

theorem main : ∃ (R : Type) (_ : CommRing R) (_ : IsReduced R) (I P : Ideal R),
    P ∈ minimalPrimes R ∧ I.annihilator ≤ P ∧ I.annihilator.annihilator ≤ P := by sorry

end OMA.S_mo_265086
