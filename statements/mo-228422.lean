import Mathlib

/-!
# The two-sign law for one-dimensional unitary characters

Source: Curt, MathOverflow question 228422 (2016),
https://mathoverflow.net/questions/228422/generalization-of-a-1d-unitary-representation

Given a finite group and a sign homomorphism, the source asks for the set of
normalized circle-valued class functions satisfying a multiplication law with
one sign on *each* factor. These functions are precisely the ordinary unitary
characters twisted pointwise by the given sign. Here `Circle` is U(1), `ℤˣ`
is the multiplicative group of signs, and constancy on conjugacy classes is
written in its equivalent cyclic form χ(gh) = χ(hg).
-/

namespace OMA.S_mo_228422

theorem main : ∀ (G : Type) [Group G] [Finite G] (α : G →* ℤˣ) (χ : G → Circle),
    (χ 1 = 1 ∧ (∀ g h, χ (g * h) = χ (h * g)) ∧
      ∀ g h, χ (g * h) = χ g ^ (α h : ℤ) * χ h ^ (α g : ℤ)) ↔
    ∃! ρ : G →* Circle, ∀ g, χ g = ρ g ^ (α g : ℤ) := by
  sorry

end OMA.S_mo_228422
