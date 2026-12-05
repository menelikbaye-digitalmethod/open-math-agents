import Mathlib

/-!
# Chen's fourth permanent congruence conjecture

Source: Deyi Chen, *Permanents and Kummer-like congruence*, Conjecture 4,
https://mathoverflow.net/questions/404768/permanents-and-kummer-like-congruence.
The indices of the cosine-sign matrix run from 1 through n.
-/

namespace OMA.S_mo_404768

/-- The sign of a real number, with integer values. -/
noncomputable def signInt (x : ℝ) : ℤ := by
  classical
  exact if 0 < x then 1 else if x = 0 then 0 else -1

/-- The original cosine-sign matrix defining Chen's sequence. -/
noncomputable def cosineMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => signInt (Real.cos (Real.pi * ((i.val : ℝ) + j.val + 2) / ((n : ℝ) + 1)))

/-- The permanent of the cosine-sign matrix of order n. -/
noncomputable def a (n : ℕ) : ℤ := (cosineMatrix n).permanent

/-- Chen's conjecture 4, as stated for all primes and n greater than h. -/
theorem main : ∀ (p h n : ℕ), p.Prime → 1 ≤ h → h < n →
    a n ≡ a (n + 2 * (p - 1) * p ^ (h - 1)) [ZMOD (p : ℤ) ^ h] := by
  sorry

end OMA.S_mo_404768

