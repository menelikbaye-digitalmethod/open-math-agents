import Mathlib
/-! # Projective representation of a supergroup
https://mathoverflow.net/questions/203065

Take the discrete purely even supergroup C₂ × C₂ (bit pairs with xor), acting projectively on the purely even complex plane. We use representative matrices: multiplication agrees up to nonzero scalar, but no choice of representatives is multiplicative. -/
namespace OMA.S_mo_203065
abbrev G := Bool × Bool
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def mul (a b : G) : G := (a.1 ^^ b.1, a.2 ^^ b.2)
theorem main : ∃ R : G → M, R (false,false) = 1 ∧ (∀ g, IsUnit (R g)) ∧
  (∀ g h, ∃ c : ℂ, c ≠ 0 ∧ R g * R h = c • R (mul g h)) ∧
  ¬ ∃ s : G → ℂ, (∀ g, s g ≠ 0) ∧ ∀ g h, (s g • R g) * (s h • R h) = s (mul g h) • R (mul g h) := by sorry
end OMA.S_mo_203065
