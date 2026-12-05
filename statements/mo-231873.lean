import Mathlib

/-!
# Fermat's Little Theorem in function fields

Source: https://mathoverflow.net/questions/231873
Credit: @xor2k

The question (MathOverflow 231873) reads, in plain text:
  There is a well-known generalisation of Fermat's Little Theorem as for any a in Z and n in N
  we have sum_{d | n} mu(n/d) a^d = 0 (mod n), where mu is the Moebius function. I wonder if
  this formula still holds in function fields. Say F be a finite field and F[x] be the
  polynomial ring over F. [...] Then we can define mu [...]. What I wonder is the following
  formula holds and is it easy to see if it does?
  Let f in F[x] where F is a finite field. Then sum_{d | f} mu(f/d) a^{|d|} = 0 (mod f)
  where |d| = |F[x]/<d>|.

What is stated: the congruence asked about holds: for every finite field F, every nonzero
f in F[X] and every a in F[X], f divides sum_{d | f} mu(f/d) a^{|d|}.

Reading choices:
* F is any finite field (Field F, Fintype F); f is any nonzero polynomial (f = 0 is excluded:
  then |F[x]/<f>| is infinite and f has infinitely many divisors, so the sum is meaningless);
  a ranges over F[X], as a ranges over Z in the integer formula.
* The divisors d of f are taken up to units, i.e. d runs over the monic divisors of f (each
  class of associated divisors has exactly one monic member; mu(f/d) and |d| only depend on the
  class). monicDivisors f is defined explicitly as the polynomials with coefficient vector in
  F^(natDegree f + 1), filtered by Monic and dividing f; for f nonzero this is exactly the set
  of monic divisors of f, since a divisor has degree at most natDegree f.
* f/d is polynomial division (exact, since d divides f).
* mu is the Moebius function of F[X]: for nonzero g, mu g = 0 if g is not squarefree, and
  otherwise (-1)^r where r is the number of monic irreducible factors of g (counted by Mathlib's
  normalizedFactors, which for a squarefree g lists each monic irreducible factor once). For a
  unit g this gives mu g = 1. The integer mu is cast into F[X].
* |d| is literally Nat.card (F[X] / Ideal.span {d}), the number of elements of the residue ring;
  for monic d this equals (card F)^(deg d).

Numeric check (pari/gp): over F_2, F_3, F_5 (900 random pairs, f with repeated factors) and over
F_4, F_8, F_9, F_25 (600 random pairs) the sum is 0 mod f in every case; a control with
the exponent replaced by q^(deg d) + deg d fails in 543 of 600 cases.

Disclosure: the source is an offline dump of the page that ends April 2024; it contains the
question only, no answers (none accepted there); later answers were not available.
-/

namespace OMA.S_mo_231873

open Polynomial

/-- The monic divisors of `f`, as an explicit finite set: polynomials of degree at most
`natDegree f` (given by their coefficient vectors), filtered by monic and dividing `f`. -/
noncomputable def monicDivisors {F : Type} [Field F] [Fintype F] (f : F[X]) : Finset F[X] := by
  classical
  exact ((Finset.univ : Finset (Fin (f.natDegree + 1) → F)).image
    (fun c => ∑ i : Fin (f.natDegree + 1), C (c i) * X ^ (i : ℕ))).filter (fun d => d.Monic ∧ d ∣ f)

/-- The Moebius function on `F[X]`: `0` unless squarefree, else `(-1)` to the number of monic
irreducible factors. -/
noncomputable def mu {F : Type} [Field F] (g : F[X]) : ℤ := by
  classical
  exact if Squarefree g then (-1) ^ (UniqueFactorizationMonoid.normalizedFactors g).card else 0

theorem main : ∀ (F : Type) [Field F] [Fintype F] (f a : F[X]), f ≠ 0 →
    f ∣ ∑ d ∈ monicDivisors f,
      (mu (f / d) : F[X]) * a ^ Nat.card (F[X] ⧸ Ideal.span {d}) := by
  sorry

end OMA.S_mo_231873
