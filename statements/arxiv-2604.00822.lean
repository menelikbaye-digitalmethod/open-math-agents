import Mathlib

namespace OMA.S_arxiv_2604_00822

open Polynomial

noncomputable def curvePolynomial (p : ℕ) [Fact p.Prime] (param : ZMod p) :
    Polynomial (ZMod p) :=
  X * (X - 1) * (X - C param) * (X - C ((param - 1) / param)) *
    (X - C ((1 - param)⁻¹))

def HasZeroCartierManinMatrix (p : ℕ) [Fact p.Prime] (param : ZMod p) : Prop :=
  let f := curvePolynomial p param ^ ((p - 1) / 2)
  ∀ i j : Fin 2, f.coeff (p * (i.val + 1) - (j.val + 1)) = 0

noncomputable def superspecialCount (p : ℕ) [Fact p.Prime] : ℕ :=
  Nat.card {param : ZMod p //
    param ≠ 0 ∧ param ≠ 1 ∧ param ^ 2 - param + 1 ≠ 0 ∧
    HasZeroCartierManinMatrix p param}

def ReducedForm (D : ℤ) : ℤ × ℤ × ℤ → Prop
  | (a, b, c) =>
    0 < a ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b) ∧
    Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 ∧ b ^ 2 - 4 * a * c = D

noncomputable def formClassNumber (D : ℤ) : ℕ :=
  Nat.card {q : ℤ × ℤ × ℤ // ReducedForm D q}

/-- Theorem A on the number of superspecial parameters in the genus-two family. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      (p % 4 = 1 → 2 * superspecialCount p = 3 * formClassNumber (-3 * (p : ℤ))) ∧
      (p % 12 = 7 → superspecialCount p = 0) ∧
      (p % 12 = 11 → superspecialCount p = 3 * formClassNumber (-(p : ℤ))) := by
  sorry

end OMA.S_arxiv_2604_00822
