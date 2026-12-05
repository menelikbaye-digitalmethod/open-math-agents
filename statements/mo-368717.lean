import Mathlib

/-!
# A continuous associative law without a global logarithm

For R = ℝ, G(x,y) = x + y + xy is continuous, associative, and has 0
as identity, as in the question. It admits no injective map h satisfying
h(G(x,y)) = h(x) + h(y): the element -1 is absorbing. In particular there
is no global change of coordinates conjugating G to addition. This does not
exclude a formal or local logarithm.

Source: https://mathoverflow.net/questions/368717
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_368717

theorem main : ∃ G : ℝ → ℝ → ℝ,
    Continuous (fun p : ℝ × ℝ => G p.1 p.2) ∧
    (∀ x y z, G (G x y) z = G x (G y z)) ∧
    (∀ x, G 0 x = x) ∧
    ¬ ∃ h : ℝ → ℝ, Function.Injective h ∧
      ∀ x y, h (G x y) = h x + h y := by sorry

end OMA.S_mo_368717