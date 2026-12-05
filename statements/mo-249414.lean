import Mathlib

/-!
# Constraints on cone of semialgebraic set

Source: https://mathoverflow.net/questions/249414
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post asks: let S ⊆ ℝⁿ be a (basic) semialgebraic set whose defining polynomial equalities and
inequalities are known. Is the cone C = ℝ⁺ S necessarily semialgebraic, and if so, can one find
the equalities and inequalities that define C (is there an algorithm)? Two edits ask the same when
S is a spectrahedron and when S = conv(X) for a real algebraic set X. `main` states yes to all four
parts, as a conjunction.

Conventions.
* Points of ℝⁿ are functions `Fin n → ℝ` and polynomials are `MvPolynomial (Fin n) ℝ`.
* `IsSemialgebraic S` means: for some finitely many real polynomials p₁, …, p_k and some set W of
  sign vectors, S is the set of points x whose sign vector (sign p₁(x), …, sign p_k(x)) lies in W.
  This is the standard notion: it is the same as being a finite Boolean combination of sets
  {p = 0} and {p > 0}. Basic semialgebraic sets are special cases, so the first part covers the
  basic sets of the post and every other semialgebraic set.
* ℝ⁺ is the set of positive reals: `posCone S = {t • s | t > 0, s ∈ S}`. Allowing t = 0 only adds
  the origin (when S is nonempty), which keeps a set semialgebraic.
* The algorithmic part is stated as uniformity of the answer in the data. Replace the real
  coefficients of the defining polynomials of S by parameters a₁, …, a_N, so that S is given by
  polynomials with integer coefficients in (a, x) and a set W of sign vectors. The second part
  says that there are fixed polynomials q with integer coefficients in (a, x) and a fixed set W'
  of sign vectors, depending only on these templates, that define the cone of S for every real
  value of the parameters a. So the constraints of C come from the constraints of S by putting the
  known coefficients into polynomials that depend only on the shape of the input. The claim that a
  computer can find these q from the templates (for instance by Tarski's decision procedure) is
  not formalized.
* Spectrahedron: the set {x | A₀ + x₁A₁ + … + xₙAₙ is positive semidefinite} for symmetric real
  k × k matrices (`A 0` is A₀ and `A i.succ` is A_{i+1}); positive semidefinite is Mathlib's
  `Matrix.PosSemidef`.
* A real algebraic set X is the common zero set of finitely many real polynomials, and conv(X) is
  `convexHull ℝ X`.
* For the spectrahedron and conv(X) parts, `main` states that the cone is semialgebraic; the
  uniform version is stated only for sets given by sign conditions.
-/

namespace OMA.S_mo_249414

/-- `S ⊆ ℝⁿ` is semialgebraic: it is the set of points where the sign vector of finitely many real
polynomials lies in a given set of sign vectors. -/
def IsSemialgebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ) (W : Set (Fin k → SignType)),
    S = {x | (fun i => SignType.sign (MvPolynomial.eval x (p i))) ∈ W}

/-- The cone `ℝ⁺ S = {t • s | t > 0, s ∈ S}`. -/
def posCone {n : ℕ} (S : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ t : ℝ, 0 < t ∧ ∃ s ∈ S, x = t • s}

theorem main :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsSemialgebraic S → IsSemialgebraic (posCone S)) ∧
    (∀ (N n k : ℕ) (p : Fin k → MvPolynomial (Fin N ⊕ Fin n) ℤ) (W : Set (Fin k → SignType)),
      ∃ (k' : ℕ) (q : Fin k' → MvPolynomial (Fin N ⊕ Fin n) ℤ) (W' : Set (Fin k' → SignType)),
        ∀ a : Fin N → ℝ,
          posCone {x : Fin n → ℝ |
              (fun i => SignType.sign (MvPolynomial.aeval (Sum.elim a x) (p i))) ∈ W} =
            {x : Fin n → ℝ |
              (fun i => SignType.sign (MvPolynomial.aeval (Sum.elim a x) (q i))) ∈ W'}) ∧
    (∀ (n k : ℕ) (A : Fin (n + 1) → Matrix (Fin k) (Fin k) ℝ), (∀ i, (A i).IsSymm) →
      IsSemialgebraic (posCone {x : Fin n → ℝ | (A 0 + ∑ i : Fin n, x i • A i.succ).PosSemidef})) ∧
    (∀ (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) ℝ),
      IsSemialgebraic (posCone (convexHull ℝ {x : Fin n → ℝ | ∀ j, MvPolynomial.eval x (f j) = 0}))) := by
  sorry

end OMA.S_mo_249414
