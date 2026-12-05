import Mathlib

/-!
# Short words for tower-of-exponentials powers in the Baumslag-Gersten group

Source: https://arxiv.org/abs/2507.21505, Lemma 6.3 (Conan Gillis, "Conjugator Length in the
Baumslag-Gersten group")

The paper works with the presentation G = ⟨s₀, s₁, t | s₁ s₀ s₁⁻¹ = s₀², t s₀ t⁻¹ = s₁⟩ of the
Baumslag-Gersten group, and word length |·|_G is taken with respect to the generators s₀, s₁, t
of this presentation. With E(0, n) = n and E(m, n) = 2 ^ E(m - 1, n), Lemma 6.3 says that for
every m the element s₀ ^ E(m, 1) has word length at most 6 · 2 ^ m - 5.

Modelling notes. The group is `PresentedGroup` on the generators `Fin 3`, where 0, 1, 2 stand
for s₀, s₁, t. A word is a list of pairs (generator, sign), the sign `true` meaning the generator
and `false` its inverse; an element has word length at most N when it is the product of such a
list of length at most N. The bound is written additively (length + 5 ≤ 6 · 2 ^ m) to avoid
truncated subtraction. Only the tower E(m, 1) occurs in the lemma, so it is defined directly as
`tower`. This is an auxiliary lemma of the paper (used for its conjugator length bounds); no open
question or conjecture is stated here.
-/

namespace OMA.S_arxiv_2507_21505

/-- The tower of exponentials E(m, 1): E(0, 1) = 1 and E(m + 1, 1) = 2 ^ E(m, 1). -/
def tower : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 ^ tower m

/-- The two relators s₁ s₀ s₁⁻¹ (s₀²)⁻¹ and t s₀ t⁻¹ s₁⁻¹, where the generators 0, 1, 2 of the
free group stand for s₀, s₁, t. -/
def rels : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹,
   FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹}

/-- The Baumslag-Gersten group ⟨s₀, s₁, t | s₁ s₀ s₁⁻¹ = s₀², t s₀ t⁻¹ = s₁⟩. -/
abbrev G : Type := PresentedGroup rels

/-- The group element of a signed generator: the generator itself for sign `true`, its inverse
for sign `false`. -/
def letter (p : Fin 3 × Bool) : G :=
  if p.2 then PresentedGroup.of p.1 else (PresentedGroup.of p.1)⁻¹

theorem main : ∀ m : ℕ, ∃ l : List (Fin 3 × Bool),
    l.length + 5 ≤ 6 * 2 ^ m ∧
      (l.map letter).prod = (PresentedGroup.of 0 : G) ^ tower m := by
  sorry

end OMA.S_arxiv_2507_21505
