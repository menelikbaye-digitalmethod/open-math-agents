import Mathlib

/-!
# Positive existential formulas in the additive divisibility language

Source: https://mathoverflow.net/questions/216251
Credit: @jaredwilder

READING CHOICES:
- Integer additive terms have variables, integer parameters/constants, and
  repeated addition; they have no multiplication of variables.
- Allowing integer parameters corresponds to the fixed integer coefficients
  in the source's polynomials. Without parameters, the normal form is
  homogeneous rather than affine.
- The notation a divides_n b is modeled by some nonnegative exponent f
  such that n^f*b = a*q for an integer q. Negative exponents in the source
  can be absorbed into q, so this agrees with divisibility in Z[1/n].
- n is a fixed integer greater than one. m and s are arbitrary, including
  the empty conjunction.
- A finite conjunction of divisibility of additive terms has exactly the
  same truth values, for every variable assignment, as a conjunction of
  divisibility statements between affine integer polynomials of degree <= 1.
- The equivalence also holds after existentially quantifying all variables.
- It is NOT asserted that arbitrary integer linear polynomials without
  named parameters or unary negation are terms of the language.
-/
namespace OMA.S_mo_216251

inductive AddTerm (m : ℕ) where
  | atom : Fin m → AddTerm m
  | integer : ℤ → AddTerm m
  | plus : AddTerm m → AddTerm m → AddTerm m

def AddTerm.eval {m : ℕ} : AddTerm m → (Fin m → ℤ) → ℤ
  | .atom i, x => x i
  | .integer z, _ => z
  | .plus a b, x => a.eval x + b.eval x

def AddTerm.constant {m : ℕ} : AddTerm m → ℤ
  | .atom _ => 0
  | .integer z => z
  | .plus a b => a.constant + b.constant

def AddTerm.coeffs {m : ℕ} : AddTerm m → Fin m → ℤ
  | .atom i, j => if i = j then 1 else 0
  | .integer _, _ => 0
  | .plus a b, j => a.coeffs j + b.coeffs j

def localDivides (n : ℕ) (a b : ℤ) : Prop :=
  ∃ f : ℕ, ∃ q : ℤ, (n : ℤ) ^ f * b = a * q

theorem main :
    ∀ (n m s : ℕ), 1 < n →
      ∀ (F G : Fin s → AddTerm m),
        ∃ (u v : Fin s → ℤ) (a b : Fin s → Fin m → ℤ),
          (∀ x : Fin m → ℤ,
            (∀ i : Fin s, localDivides n ((F i).eval x) ((G i).eval x)) ↔
            (∀ i : Fin s,
              localDivides n
                (u i + ∑ j, a i j * x j)
                (v i + ∑ j, b i j * x j))) ∧
          ((∃ x : Fin m → ℤ,
              ∀ i : Fin s, localDivides n ((F i).eval x) ((G i).eval x)) ↔
           (∃ x : Fin m → ℤ,
              ∀ i : Fin s,
                localDivides n
                  (u i + ∑ j, a i j * x j)
                  (v i + ∑ j, b i j * x j))) := by
  sorry

end OMA.S_mo_216251
