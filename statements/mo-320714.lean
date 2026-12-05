import Mathlib

/-! Source: Bruce, https://mathoverflow.net/questions/320714 (CC BY-SA).
The inclusion of spectra is expressed through their images in Spec R.
The right side gives a criterion in terms of multiplication in R alone. -/

namespace OMA.S_mo_320714

theorem main : ∀ (R : Type*) [CommRing R] (I J : Ideal R), I.FG → J.FG →
    ((∀ p : Ideal R, p.IsPrime → (∀ i ∈ I, 1 + i ∉ p) → J ≤ p) ↔
      ∀ x ∈ J, ∃ i ∈ I, ∃ n : ℕ, (1 + i) * x ^ n = 0) := by sorry

end OMA.S_mo_320714
