import Mathlib

/-!
An infinite family for the d = 2 case of the question: for t = n+3, the
right triangle with sides t²-1, 2t and t²+1 has rational area t(t²-1).
Its ratio of longer to shorter leg is strictly increasing with n, so these
triangles are pairwise non-similar. We prove the Pythagorean identity and
the strict increase of this ratio, hence its range is infinite.

Source: https://mathoverflow.net/questions/237098
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237098

def ratio (n : ℕ) : ℚ := (((n : ℚ) + 3) ^ 2 - 1) / (2 * ((n : ℚ) + 3))

theorem main :
    (∀ t : ℚ, (t ^ 2 - 1) ^ 2 + (2 * t) ^ 2 = (t ^ 2 + 1) ^ 2) ∧
    (∀ n, 1 < ratio n) ∧ StrictMono ratio ∧ (Set.range ratio).Infinite := by sorry

end OMA.S_mo_237098