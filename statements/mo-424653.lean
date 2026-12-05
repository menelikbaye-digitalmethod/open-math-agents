import Mathlib

/-!
# Root-of-unity symmetries of a superelliptic equation

Source: https://mathoverflow.net/questions/424653

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Multiplying s and t by n-th and m-th roots of unity respectively preserves
sⁿ=tᵐ+1, and the inverse scalings recover both coordinates. This checks the
algebraic symmetries underlying the cyclic covers, without proving their
degrees or determining cyclic gonality.
-/
namespace OMA.S_mo_424653

theorem main : ∀ {K : Type*} [Field K] (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (ζ η s t : K) (hζ : ζ^n = 1) (hη : η^m = 1),
    ((ζ*s)^n = (η*t)^m + 1 ↔ s^n = t^m + 1) ∧
      ζ⁻¹*(ζ*s) = s ∧ η⁻¹*(η*t) = t := by
  sorry
end OMA.S_mo_424653
