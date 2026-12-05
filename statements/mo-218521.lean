import Mathlib

/-!
# Nilpotent Groups of Generalized Prime Exponent

Source: https://mathoverflow.net/questions/218521
Credit: @JeremyDevs

Question (MathOverflow 218521, 2015). A group `G` is called of generalized exponent `n` if there
exist elements `a_1, ..., a_n ∈ G` such that `x^{a_1} ⋯ x^{a_n} = 1` for all `x ∈ G`, where
`x^a = a⁻¹ x a`. Every nilpotent group `G` of generalized exponent `m` has finite exponent
dividing `m^c`, where `c` is the nilpotency class of `G`. If `m = p` is prime, is it true that
the nilpotent group `G` has exponent dividing `p^2`? (The asker proved it for `p ∈ {2,3,5,7}`.)

`main` states the affirmative answer.

Conventions:
* `G` is any group with `Group.IsNilpotent G`; the elements are `a : Fin p → G`, and the ordered
  product `x^{a_1} ⋯ x^{a_p}` is `(List.ofFn fun i => (a i)⁻¹ * x * a i).prod`.
* "Exponent dividing `p^2`" is stated as `x ^ (p ^ 2) = 1` for all `x`.
-/

namespace OMA.S_mo_218521

/-- A nilpotent group of generalized exponent `p`, `p` prime, has exponent dividing `p^2`. -/
theorem main : ∀ (G : Type) [Group G] [Group.IsNilpotent G] (p : ℕ) (hp : p.Prime)
    (a : Fin p → G), (∀ x : G, (List.ofFn fun i => (a i)⁻¹ * x * a i).prod = 1) →
    ∀ x : G, x ^ (p ^ 2) = 1 := by
  sorry

end OMA.S_mo_218521
