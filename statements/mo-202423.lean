import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Small polynomial roots modulo prime powers

Source: https://mathoverflow.net/questions/202423, posted by joro.
The question proposes 2 as an upper bound on exponents occurring infinitely
often for a fixed integer polynomial without rational roots. Quantify over
the distinct prime power moduli, with exponent greater than one. For each
modulus the size of a root is the least absolute value of an integer lift.
The restriction to absolute values greater than one is the domain on which
the displayed real logarithmic ratio has a nonzero denominator. For any
fixed rational-root-free polynomial, the excluded lifts 0 and ±1 are roots
only at the finitely many moduli dividing the three nonzero evaluations. The broader question of determining a sharp
exponent for each individual fixed polynomial remains open here.
-/

namespace OMA.S_mo_202423

/-- The least absolute value of an integral root modulo q, when one exists. -/
def IsLeastRootSize (f : Polynomial ℤ) (q r : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ z : ℤ, z.natAbs = k ∧ (q : ℤ) ∣ f.eval z} r

/-- The proposed universal upper bound on the exponent for a fixed polynomial. -/
theorem main : ∀ f : Polynomial ℤ,
    (∀ x : ℚ, f.eval₂ (Int.castRingHom ℚ) x ≠ 0) →
    ∀ C : ℝ, 2 < C →
      {q : ℕ | (∃ p e : ℕ, p.Prime ∧ 1 < e ∧ q = p ^ e) ∧
        ∃ r : ℕ, 1 < r ∧ IsLeastRootSize f q r ∧
          C ≤ Real.log q / Real.log r}.Finite := by
  sorry

end OMA.S_mo_202423
