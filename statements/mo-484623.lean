import Mathlib

/-!
# Zeros of induced Dirichlet characters

Source: MathOverflow question 484623 (https://mathoverflow.net/questions/484623).
For an arbitrary complex Dirichlet character and any positive multiple of its modulus,
induction to that modulus preserves the set of zeros in the open critical strip.
-/

namespace OMA.S_mo_484623

open DirichletCharacter

theorem main :
    ∀ (M N : ℕ) [NeZero M] [NeZero N] (hMN : M ∣ N) (χ : DirichletCharacter ℂ M),
      {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ LFunction (changeLevel hMN χ) s = 0} =
        {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ LFunction χ s = 0} := by
  sorry

end OMA.S_mo_484623
