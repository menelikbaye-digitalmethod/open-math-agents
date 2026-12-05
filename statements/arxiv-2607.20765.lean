import Mathlib

namespace OMA.S_arxiv_2607_20765

/-- Reduction of indices or multipliers modulo three. -/
def reduce : ZMod 333 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 333) (ZMod 3)

/-- The periodic autocorrelation of an integer sequence of length 333. -/
def autocorrelation (a : ZMod 333 → ℤ) (s : ZMod 333) : ℤ :=
  ∑ j : ZMod 333, a j * a (j + s)

/-- Proposition 1 of Arthur F. Ramos, David B. Hulak and Ruy J. G. B. de Queiroz,
*Multiplier obstructions for Legendre pairs of length 333*
(https://arxiv.org/abs/2607.20765). Every unit that fixes both members of a
length-333 Legendre pair is congruent to one modulo three. -/
theorem main :
    ∀ (a b : ZMod 333 → ℤ) (u : (ZMod 333)ˣ),
      (∀ j, (a j = 1 ∨ a j = -1) ∧ (b j = 1 ∨ b j = -1)) →
      (∀ s : ZMod 333, s ≠ 0 → autocorrelation a s + autocorrelation b s = -2) →
      (∀ j, a ((u : ZMod 333) * j) = a j ∧ b ((u : ZMod 333) * j) = b j) →
      reduce (u : ZMod 333) = 1 := by
  sorry

end OMA.S_arxiv_2607_20765
