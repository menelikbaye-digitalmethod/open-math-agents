import Mathlib

/-!
# A singular leading block can produce a divergent inverse
The question asks about limits of (A+tB)⁻¹ and gives a block formula when
B is diagonal with a zero block. With A = [[0,1],[1,0]] and B = diag(0,1),
the leading block of A is singular. The explicit inverse below exists for
every t, and its top-left entry is unbounded below as t grows.

Source: https://mathoverflow.net/questions/150238
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_150238

def M (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,t]
def N (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-t,1;1,0]

theorem main : (∀ t : ℝ, M t * N t = 1 ∧ N t * M t = 1 ∧ N t 0 0 = -t) ∧
    (∀ b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ N t 0 0 < b) := by sorry

end OMA.S_mo_150238