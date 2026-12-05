import Mathlib

/-!
# OEIS A355878: a(n) > A002148(n)

Source: https://oeis.org/A355878
Credit: @max-otc

Claim: for all n ≥ 0, a(n) > A002148(n), where a(n) is the smallest prime p ≡ 1 (mod 4) with
class number of Q(sqrt p) equal to 2n+1, and A002148(n) is the smallest prime p ≡ 3 (mod 8)
with class number of Q(sqrt(-p)) equal to 2n+1.
Conventions: offset 0; a is taken via the OEIS comment (smallest odd prime p, with p ≡ 1 mod 4,
i.e. narrow class number = class number); sInf of a set of naturals (0 if empty).
Class numbers are Nat.card of the class group of the ring of integers of the field
generated over Q by sqrt p (in ℝ) or by i*sqrt p (in ℂ).
-/

namespace OMA.S_oeis_a355878

/-- Class number of Q(sqrt p) (real quadratic field inside ℝ). -/
noncomputable def hReal (p : ℕ) : ℕ :=
  Nat.card (ClassGroup (NumberField.RingOfIntegers
    (IntermediateField.adjoin ℚ ({Real.sqrt (p : ℝ)} : Set ℝ))))

/-- Class number of Q(sqrt(-p)) (imaginary quadratic field inside ℂ). -/
noncomputable def hImag (p : ℕ) : ℕ :=
  Nat.card (ClassGroup (NumberField.RingOfIntegers
    (IntermediateField.adjoin ℚ ({Complex.I * ((Real.sqrt (p : ℝ) : ℝ) : ℂ)} : Set ℂ))))

/-- A355878: smallest prime p ≡ 1 (mod 4) with Q(sqrt p) of class number 2n+1. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ hReal p = 2 * n + 1}

/-- A002148: smallest prime p ≡ 3 (mod 8) with Q(sqrt(-p)) of class number 2n+1. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ p % 8 = 3 ∧ hImag p = 2 * n + 1}

theorem main : ∀ n : ℕ, b n < a n := by
  sorry

end OMA.S_oeis_a355878
