import Mathlib

/-!
# A normal vector for the set Tₐ

For the rational vectors vᵢ, w, v in the question, expanding the iterated
dot product shows that ⟨(⟨vᵢ,v⟩)ᵢ,w⟩ equals ⟨Σᵢ wᵢvᵢ,v⟩. Thus Tₐ is
a level set of a single linear functional, with normal vector Σᵢ wᵢvᵢ.
The statement proves this identity; it does not decide intersection with Uₜ.

Source: https://mathoverflow.net/questions/282404
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_282404

theorem main : ∀ (n : ℕ) (V : Fin n → Fin n → ℚ) (w v : Fin n → ℚ),
    (∑ i : Fin n, (∑ j : Fin n, V i j * v j) * w i) =
    ∑ j : Fin n, (∑ i : Fin n, w i * V i j) * v j := by sorry

end OMA.S_mo_282404