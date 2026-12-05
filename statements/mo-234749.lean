import Mathlib

/-!
For two commuting pairs of real matrices, this is an exact criterion for the
straight interpolation to remain a commuting pair at every time. In
particular, under the condition the straight path has length equal to the
endpoint distance in any normed matrix-tuple space.

Source: https://mathoverflow.net/questions/234749
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_234749

theorem main : ∀ (A B C D : Matrix (Fin 2) (Fin 2) ℝ),
    A * B = B * A → C * D = D * C →
    ((∀ t : ℝ, ((1-t) • A + t • C) * ((1-t) • B + t • D) =
      ((1-t) • B + t • D) * ((1-t) • A + t • C)) ↔
     A * D + C * B = B * C + D * A) := by sorry

end OMA.S_mo_234749