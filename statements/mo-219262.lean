import Mathlib

/-!
The exact root-of-unity orthogonality underlying the Fourier-mode covariance
calculation in the question: for any nontrivial frequency difference d,
the sum of ζ^(dk) over one period is zero. This holds for every N, not
just prime N.

Source: https://mathoverflow.net/questions/219262
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_219262

theorem main : ∀ (N d : ℕ) (ζ : ℂ), ζ ^ N = 1 → ζ ^ d ≠ 1 →
    ∑ k ∈ Finset.range N, ζ ^ (d * k) = 0 := by sorry

end OMA.S_mo_219262