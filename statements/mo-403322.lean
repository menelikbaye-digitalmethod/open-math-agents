import Mathlib
/-! # Galois group of zeta function of hyperelliptic curve
https://mathoverflow.net/questions/403322

Genus two point-count criterion. With one point at infinity the two
Frobenius power sums are q^i minus the affine point counts. Newton's
identities and reciprocity give the monic reciprocal zeta numerator below.
If the discriminant of its real quadratic resolvent is a rational square,
each Galois orbit has size at most two (the maximal Weyl group is transitive).
-/
namespace OMA.S_mo_403322
open Polynomial
noncomputable def traceCount {K : Type*} [Field K] [Fintype K] [DecidableEq K] (f : K[X]) : ℚ :=
  (Fintype.card K : ℚ) - ((Finset.univ.filter (fun z : K × K => z.2 ^ 2 = f.eval z.1)).card : ℚ)

theorem main : ∀ {K L : Type*} [Field K] [Fintype K] [DecidableEq K] [Field L] [Fintype L] [DecidableEq L] [Algebra K L]
    (_hL : Module.finrank K L = 2) (_hchar : ringChar K ≠ 2) (f : K[X]) (_hm : f.Monic) (_hs : Squarefree f) (_hd : f.natDegree = 5),
    let q : ℚ := Fintype.card K
    let a := traceCount f
    let b := (a^2 - traceCount (f.map (algebraMap K L))) / 2
    let P : ℚ[X] := X^4 - C a * X^3 + C b * X^2 - C (q*a) * X + C (q^2)
    (∃ d : ℚ, d^2 = a^2 - 4*(b-2*q)) →
    ∀ z : P.SplittingField, aeval z P = 0 → ∃ w : P.SplittingField,
      ∀ σ : P.SplittingField ≃ₐ[ℚ] P.SplittingField, σ z = z ∨ σ z = w := by sorry
end OMA.S_mo_403322
