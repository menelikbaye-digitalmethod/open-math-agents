import Mathlib

/-!
# Uniqueness for the harmonic-number equation
The question asks about Hₖ = c/(k+1). The sequence (k+1)Hₖ is strictly
increasing, so for any fixed rational c there is at most one natural-number
solution k.

Source: https://mathoverflow.net/questions/319719
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_319719

theorem main : StrictMono (fun k : ℕ => ((k : ℚ)+1) * harmonic k) ∧
    ∀ (c : ℚ) (n m : ℕ), harmonic n = c/((n:ℚ)+1) →
      harmonic m = c/((m:ℚ)+1) → n=m := by sorry

end OMA.S_mo_319719