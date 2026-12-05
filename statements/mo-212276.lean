import Mathlib

/-!
# A three-coloring of K₄ with three colors on every 4-cycle
The question asks for edge colorings of complete graphs where every 2t-cycle
uses at least t+1 colors. For n = 4, this explicit symmetric edge coloring
uses three colors on every simple 4-cycle. Three is necessary by that same
condition, so it is the minimum for K₄.

Source: https://mathoverflow.net/questions/212276
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_212276

def color (i j : Fin 4) : Fin 3 :=
  if min i.val j.val = 0 ∧ max i.val j.val < 3 then 0
  else if max i.val j.val = 3 ∧ min i.val j.val < 2 then 1 else 2

theorem main : (∀ i j : Fin 4, color i j = color j i) ∧
    (∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ({color a b, color b c, color c d, color d a} : Finset (Fin 3)).card = 3) := by sorry

end OMA.S_mo_212276